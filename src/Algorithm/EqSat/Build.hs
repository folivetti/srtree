{-# LANGUAGE TupleSections #-}
{-# LANGUAGE BangPatterns #-}

-----------------------------------------------------------------------------
-- |
-- Module      :  Algorithm.EqSat.Build
-- Copyright   :  (c) Fabricio Olivetti 2021 - 2024
-- License     :  BSD3
-- Maintainer  :  fabricio.olivetti@gmail.com
-- Stability   :  experimental
-- Portability :
--
-- Functions related to building and maintaining e-graphs
-- Heavily based on hegg (https://github.com/alt-romes/hegg by alt-romes)
--
-----------------------------------------------------------------------------

module Algorithm.EqSat.Build where

import System.Random (Random (randomR), StdGen)
import Control.Lens ( over )
import Control.Monad ( forM_, when, foldM, forM )
import Data.Maybe
import Data.SRTree
import Algorithm.EqSat.Egraph
import Algorithm.EqSat.DB
import qualified Data.IntMap.Strict as IntMap
import Data.IntMap.Strict (IntMap)
import Data.Map.Strict ( Map )
import qualified Data.Map.Strict as Map
import qualified Data.HashMap.Strict as HashMap
import qualified Data.HashSet as Set
import Control.Monad.State.Strict
import Control.Monad.Identity
import GHC.Stack (HasCallStack)

import Data.SRTree.Recursion (cataM)
import Data.List (sort, sortOn, foldl')
import Algorithm.EqSat.Info
import qualified Data.IntSet as IntSet

import qualified Data.Set as RangeSet


-- | adds a new or existing e-node (merging if necessary)
add :: (ClassStore m, HasCallStack) => CostFun -> ENode -> EGraphST m EClassId
add costFun enode = do
  enode''  <- canonize enode
  enode''' <- foldConsts costFun enode''

  maybeEid <- lookupNode enode'''
  case maybeEid of
       Just eid -> pure eid
       Nothing  -> do
         curId <- gets (_nextId . _eDB)                             -- get the next available e-class id
         insertCanonical curId curId                                 -- register the class as its own representative
         insertNode enode''' curId                                  -- associate new e-node with id (bounded on paged graphs)
         modify' $ over (eDB . nextId) (+1)                          -- update next id
                 . over (eDB . worklist) (Set.insert (curId, enode'''))      -- add e-node and id into worklist
         forM_ (eChildren enode''') (addParents curId enode''')        -- update the children's parent list
         info <- makeAnalysis costFun enode'''
         h    <- getChildrenMinHeight enode'''
         let newClass = createEClass curId enode''' info h              -- create e-class
         -- insert via 'insertClass' so a paged (DB-backed) class store also
         -- persists the new class's page; for a pure graph this is identical
         -- to inserting into @_eClass@ directly.
         insertClass newClass
         --modifyEClass costFun curId                                 -- simplify eclass if it evaluates to a number

         -- update database
         addToDB enode''' curId                                       -- add new node to db
         tracking <- gets (_trackDBs . _eDB)
         when tracking $
           modify' $ over (eDB . sizeDB)
                   $ IntMap.insertWith (IntSet.union) (_size info) (IntSet.singleton curId)
         modify' $ over (eDB . unevaluated) (IntSet.insert curId)
                 . over (eDB . changed) (const True)
         pure curId
  where
    addParents :: ClassStore m => EClassId -> ENode -> EClassId -> EGraphST m ()
    addParents cId node c =
      do ec <- getEClass c
         let ec' = ec{ _parents = Set.insert (cId, node) (_parents ec) }
         -- write through 'insertClass' so a paged store keeps the updated parents
         insertClass ec'

-- | Add a binary (SRTree-based) node, converting it to a flattened ENode.
-- Sub and Div are canonicalized away at insertion: `x - y` becomes
-- `x + (-1)*y` and `x / y` becomes `x * recip y`, so no Sub/Div e-node ever
-- enters the e-graph and the Sub/Div-aware rules become redundant.
addTree :: (ClassStore m, HasCallStack) => CostFun -> SRTree EClassId -> EGraphST m EClassId
addTree costFun (Bin Sub l r) = do
  neg <- addNegate costFun r
  add costFun =<< mkENary EAdd [l, neg]
addTree costFun (Bin Div l r) = do
  rec <- add costFun (EUni Recip r)
  add costFun =<< mkENary EMul [l, rec]
addTree costFun t = toENode t >>= add costFun
{-# INLINE addTree #-}

-- | builds the e-class for the negation of the e-class `t`, represented as
-- `(-1) * t` (matching the pattern-level `negate` encoding in Algorithm.EqSat.DB).
addNegate :: (ClassStore m, HasCallStack) => CostFun -> EClassId -> EGraphST m EClassId
addNegate costFun t = do
  negOne <- add costFun (EConst (-1))
  add costFun =<< mkENary EMul [negOne, t]

-- | Fused 'calculateConsts' + 'foldConstants': fetches each child's constant
-- info a single time, detects fully-constant nodes (replaced by EConst) and
-- folds together all-but-one constant children of an ENAry
-- (e.g. 2+3+x becomes 5+x). Constants that are already folded single subtrees
-- are handled by the same child-constant walk.
--
-- Only true numeric constants ('ConstVal') fold: an analysis result of
-- 'ParamIx' must NOT replace the node with @EParam@ -- that used to corrupt
-- any pure-parameter structure at insertion (e.g. @recip(t0)@ folded to @t0@,
-- @t0 * t1@ to @t0@, @t0 / t1@ to @t0 * t1@), breaking rules such as
-- @t0 * ... -> recip(t0) * ...@.
foldConsts :: (ClassStore m, HasCallStack) => CostFun -> ENode -> EGraphST m ENode
foldConsts _ en@(ENAry _ m) | IntMap.null m = pure en
foldConsts costFun en@(ENAry op m) = do
  let xs = expandedList m
  infos <- mapM (fmap (_consts . _info) . getEClass) xs
  case foldr1 (\a b -> combineConsts (Bin (toOp op) a b)) infos of
    ConstVal x -> pure (EConst x)
    _          -> foldENary costFun op m infos
foldConsts _ en = do
  infos <- mapM (fmap (_consts . _info) . getEClass) (eChildren en)
  case combineConsts (replaceChildren infos (fromENode en)) of
    ConstVal x -> pure (EConst x)
    _          -> pure en
{-# INLINE foldConsts #-}

-- | Fold together all-but-one constant children of an ENAry multiset.
foldENary :: (ClassStore m, HasCallStack) => CostFun -> NOp -> IntMap Int -> [Consts] -> EGraphST m ENode
foldENary costFun op m infos = do
  let xs = expandedList m
      (consts, rest) = foldr step ([], []) (zip xs infos)
      step (_, ConstVal v) (cs, rs) | not (isNaN v) && not (isInfinite v) = (v:cs, rs)
      step (x, _)          (cs, rs)              = (cs, x:rs)
  if length consts >= 2
    then do
      let folded = case op of
                     EAdd -> sum consts
                     EMul -> product consts
      if isNaN folded || isInfinite folded
        then pure (ENAry op m)
        else do
          cid <- add costFun (EConst folded)
          pure (ENAry op (imFromList (cid : rest)))
    else pure (ENAry op m)
{-# INLINE foldENary #-}

-- | Fold together all-but-one constant children of an ENAry at insertion
-- time (e.g. 2+3+x becomes 5+x). Constants that are already folded
-- single subtrees are handled by 'calculateConsts' above; this handles the
-- flattened case where several constant terms land in one multiset.
foldConstants :: (ClassStore m, HasCallStack) => CostFun -> ENode -> EGraphST m ENode
foldConstants _ en@(ENAry _ m) | IntMap.size m < 2 = pure en
foldConstants costFun en@(ENAry op m) = do
  let xs = expandedList m
  infos <- mapM (fmap (_consts . _info) . getEClass) xs
  let (consts, rest) = foldr step ([], []) (zip xs infos)
      step (_, ConstVal v) (cs, rs) | not (isNaN v) && not (isInfinite v) = (v:cs, rs)
      step (x, _)          (cs, rs)              = (cs, x:rs)
  if length consts >= 2
    then do
      let folded = case op of
                     EAdd -> sum consts
                     EMul -> product consts
      if isNaN folded || isInfinite folded
        then pure en
        else do
          cid <- add costFun (EConst folded)
          pure (ENAry op (imFromList (cid : rest)))
    else pure en
foldConstants _ en = pure en

-- | rebuilds the e-graph after inserting or merging
-- e-classes
rebuild :: (ClassStore m, HasCallStack) => CostFun -> EGraphST m ()
rebuild costFun =
  do wl <- gets (_worklist . _eDB)
     al <- gets (_analysis . _eDB)
     modify' $ over (eDB . worklist) (const Set.empty)
             . over (eDB . analysis) (const Set.empty)
     -- Batch-load all dirty class pages before processing
     -- This eliminates I/O cascades during repair/repairAnalysis
     let allIds = Set.foldl' (\s (eid, _) -> IntSet.insert eid s) IntSet.empty wl
                  `IntSet.union`
                  Set.foldl' (\s (eid, _) -> IntSet.insert eid s) IntSet.empty al
     bulkLoad (IntSet.toList allIds)
     forM_ wl (uncurry (repair costFun))
     forM_ al (uncurry (repairAnalysis costFun))
{-# INLINE rebuild #-}

-- | repairs e-node by canonizing its children
-- if the canonized e-node already exists in
-- e-graph, merge the e-classes
repair :: (ClassStore m, HasCallStack) => CostFun -> EClassId -> ENode -> EGraphST m ()
repair costFun ecId enode =
  do modify' $ over eNodeToEClass (HashMap.delete enode)
     enode'  <- canonize enode
     ecId'   <- canonical ecId
     doExist <- lookupNode enode'
     case doExist of
        Just ecIdCanon -> do mergedId <- merge costFun ecIdCanon ecId'
                             insertNode enode' mergedId
                             addToDB enode' mergedId
        Nothing        -> do insertNode enode' ecId'
                             addToDB enode' ecId'
{-# INLINE repair #-}

-- | repair the analysis of the e-class
-- considering the new added e-node
repairAnalysis :: (ClassStore m, HasCallStack) => CostFun -> EClassId -> ENode -> EGraphST m ()
repairAnalysis costFun ecId enode =
  do ecId'  <- canonical ecId
     enode' <- canonize enode
     eclass <- getEClass ecId'
     info   <- makeAnalysis costFun enode'
     let newData = joinData (_info eclass) info
         eclass' = eclass { _info = newData }
     when (_info eclass /= newData) $
       do let bestChanged = _best (_info eclass) /= _best newData
          modify' $ over (eDB . analysis) (_parents eclass <>)
                  . (if bestChanged && isJust (_fitness (_info eclass)) then over (eDB . refits) (IntSet.insert ecId') else id)
          -- write through 'insertClass' so a paged store keeps the updated body
          insertClass eclass'
          _ <- modifyEClass costFun ecId'
          pure ()
{-# INLINE repairAnalysis #-}

-- | merge to equivalent e-classes
merge :: (ClassStore m, HasCallStack) => CostFun -> EClassId -> EClassId -> EGraphST m EClassId
merge costFun c1 c2 =
  do c1' <- canonical c1
     c2' <- canonical c2
     if c1' == c2'                                     -- if they are already merged, return canonical
       then pure c1'
       else do (led, ledC, ledOrig, sub, subC, subOrig) <- getLeaderSub c1' c1 c2' c2  -- the leader will be the e-class with more parents
               mergeClasses led ledC ledOrig sub subC subOrig         -- merge sub into leader
  where
    mergeClasses :: (ClassStore m, HasCallStack) => EClassId -> EClass -> EClassId -> EClassId -> EClass -> EClassId -> EGraphST m EClassId
    mergeClasses led ledC ledO sub subC subO =
      do insertCanonical sub led       -- persist/register the canonical merges
         insertCanonical subO led
         let newC = EClass led
                         (_eNodes ledC `Set.union` _eNodes subC)
                         (_parents ledC <> _parents subC)
                         (min (_height ledC) (_height subC))
                         (joinData (_info ledC) (_info subC))
         forM_ (Set.toList (_eNodes subC)) $ \en -> insertNode en led
         -- write the merged body through the class store (a paged store keeps the
         -- authoritative page) and drop the absorbed class
         insertClass newC
         deleteClass sub
         modify' $ over (eDB . worklist) (_parents subC <>)
         when (_info newC /= _info ledC)
           $ do let bestChanged = _best (_info newC) /= _best (_info ledC)
                modify' $ over (eDB . analysis) (_parents ledC <>)
                           . (if bestChanged && isJust (_fitness (_info ledC)) then over (eDB . refits) (IntSet.insert led) else id)
         when (_info newC /= _info subC)
           $ modify' $ over (eDB . analysis) (_parents subC <>)
         tracking <- gets (_trackDBs . _eDB)
         when tracking $ updateDBs newC led ledC ledO sub subC subO
         modifyEClass costFun led
         modify' $ over (eDB . changed) (const True)
         pure led

    getLeaderSub c1 c1O c2 c2O =
      do ec1 <- getEClass c1
         ec2 <- getEClass c2
         let n1 = Set.size (_parents ec1)
             n2 = Set.size (_parents ec2)
         pure $ if n1 >= n2
                  then (c1, ec1, c1O, c2, ec2, c2O)
                  else (c2, ec2, c2O, c1, ec1, c1O)

    updateDBs :: (ClassStore m, HasCallStack) => EClass -> EClassId -> EClass -> EClassId -> EClassId -> EClass -> EClassId -> EGraphST m ()
    updateDBs newC led ledC ledO sub subC subO = do
      updateFitnessDB newC led ledC ledO sub subC subO
      updateSizeDB newC led ledC ledO sub subC subO

    updateSizeDB :: Monad m => EClass -> EClassId -> EClass -> EClassId -> EClassId -> EClass -> EClassId -> EGraphST m ()
    updateSizeDB newC led ledC ledO sub subC subO = do
      let sz  = (_size . _info) newC
          szL = (_size . _info) ledC
          szS = (_size . _info) subC
          fun = IntMap.adjust (IntSet.insert led) sz . IntMap.adjust (IntSet.delete led . IntSet.delete ledO) szL . IntMap.adjust (IntSet.delete sub . IntSet.delete subO) szS
      modify' $ over (eDB . sizeDB) fun

    updateFitnessDB :: Monad m => EClass -> EClassId -> EClass -> EClassId -> EClassId -> EClass -> EClassId -> EGraphST m ()
    updateFitnessDB newC led ledC ledO sub subC subO =
      case fitNew of
        Nothing -> modify' $ over (eDB . unevaluated) (IntSet.insert led . IntSet.delete ledO . IntSet.delete sub . IntSet.delete subO)
        Just fn -> do
          when (fitNew /= fitLed) $ do
            modify' $ case fitLed of
              Nothing -> over (eDB . unevaluated) (IntSet.delete led . IntSet.delete ledO)
              Just fl -> over (eDB . fitRangeDB) (removeRange led fl . removeRange ledO fl)
                       . over (eDB . sizeFitDB) (IntMap.adjust (removeRange ledO fl . removeRange led fl) szLed)
            modify' $ over (eDB . fitRangeDB) (insertRange led fn)
                    . over (eDB . sizeFitDB) (IntMap.adjust (insertRange led fn) szNew . IntMap.insertWith RangeSet.union szNew RangeSet.empty)
          modify' $ case fitSub of
            Nothing -> over (eDB . unevaluated) (IntSet.delete sub . IntSet.delete subO)
            Just fs -> over (eDB . fitRangeDB) (removeRange sub fs . removeRange subO fs)
                     . over (eDB . sizeFitDB) (IntMap.adjust (removeRange subO fs . removeRange sub fs) szSub)
      where
        fitNew = (_fitness . _info) newC
        fitLed = (_fitness . _info) ledC
        fitSub = (_fitness . _info) subC
        szNew  = (_size . _info) newC
        szLed  = (_size . _info) ledC
        szSub  = (_size . _info) subC

-- | modify an e-class, e.g., add constant e-node and prune non-leaves
modifyEClass :: (ClassStore m, HasCallStack) => CostFun -> EClassId -> EGraphST m EClassId
modifyEClass costFun ecId =
  do ec <- getEClass ecId
     case (_consts . _info) ec of
       ConstVal x ->
        do let en = EConst x
           c <- calculateCost costFun en
           let infoEc = (_info ec){ _cost = c, _best = en, _consts = toConst en }
           maybeEid <- lookupNode en
           -- write through 'insertClass' (a paged store keeps the authoritative page)
           insertClass ec{ _eNodes = Set.singleton en, _info = infoEc }
           when (isJust $ _fitness $ _info ec) $ modify' $ over (eDB . refits) (IntSet.insert ecId)
           case maybeEid of
             Nothing   -> pure ecId
             Just eid' -> merge costFun eid' ecId

       ParamIx x ->
         do let en = EParam x
            c <- calculateCost costFun en
            let infoEc = (_info ec){ _cost = c, _best = en, _consts = toConst en }
            maybeEid <- lookupNode en
            insertClass ec{ _eNodes = Set.insert en (_eNodes ec), _info = infoEc }
            when (isJust $ _fitness $ _info ec) $ modify' $ over (eDB . refits) (IntSet.insert ecId)
            case maybeEid of
              Nothing   -> pure ecId
              Just eid' -> merge costFun eid' ecId

       _ -> pure ecId

  where
    isTerm (EVar _)   = True
    isTerm (EConst _) = True
    isTerm (EParam _) = True
    isTerm _          = False

    toConst (EParam ix) = ParamIx ix
    toConst (EConst x)  = ConstVal x
    toConst _           = NotConst

-- * DB

-- | `addToDB` adds an e-node and e-class id to the database
addToDB :: (ClassStore m, HasCallStack) => ENode -> EClassId -> EGraphST m () -- State DB ()
addToDB enode' eid = do
  eid' <- canonical eid
  ec <- getEClass eid'
  let isConst = _consts . _info $ ec
  let enode = case isConst of
                ConstVal x -> EConst x
                ParamIx  x -> EParam x
                _          -> enode'
  let ids = eid : eChildren enode -- we will add the e-class id and the children ids
      op  = eOpKey enode    -- changes Bin op l r to Bin op () () so `op` as a single entry in the DB
  trie <- gets (Map.lookup op . _patDB . _eDB)
  case populate trie ids of      -- populates the trie
    Nothing -> pure ()
    Just t  -> modify' $ over (eDB . patDB) (Map.insert op t) -- if something was created, insert back into the DB
  recordNode enode eid            -- register the node for the streaming matcher's source
{-# INLINE addToDB #-}

-- | Populates an IntTrie with a sequence of e-class ids
populate :: Maybe IntTrie -> [EClassId] -> Maybe IntTrie
populate _ []         = Nothing
populate Nothing eids = foldr f Nothing eids
  where
    f :: EClassId -> Maybe IntTrie -> Maybe IntTrie
    f eid (Just t) = Just $ IntTrie (IntMap.singleton eid t)
    f eid Nothing  = Just $ IntTrie (IntMap.singleton eid (IntTrie IntMap.empty))
populate (Just tId) (eid:eids) = let nextTrie = IntMap.lookup eid (_trie tId)
                                     val      = fromMaybe (IntTrie IntMap.empty) $ populate nextTrie eids
                                  in Just $ IntTrie (IntMap.insert eid val (_trie tId))
{-# INLINE populate #-}

canonizeMap :: (ClassStore m, HasCallStack) => (Subst, ClassOrVar) -> EGraphST m (Subst, ClassOrVar)
canonizeMap (subst, cv) = (,cv) <$> traverse g subst
  where
    g :: ClassStore m => SubVal -> EGraphST m SubVal
    g (SVOne e2)  = SVOne <$> canonOne e2
    g (SVMap m)   = SVMap . IntMap.fromListWith (+) <$> mapM (\(e2, n) -> do
                       e2' <- canonOne (Left e2)
                       pure (getInt e2', n)) (IntMap.toList m)
    canonOne :: ClassStore m => ClassOrVar -> EGraphST m ClassOrVar
    canonOne (Left e2) = Left <$> canonical e2
    canonOne e2        = pure e2
{-# INLINE canonizeMap #-}

applyMatch :: (ClassStore m, HasCallStack) => CostFun -> Rule -> (Subst, ClassOrVar) -> EGraphST m ()
applyMatch costFun rule match' =
  do let conds = getConditions rule
     match       <- canonizeMap match'
     validHeight <- isValidHeight match
     validConds  <- mapM (`isValidConditions` match) conds
     when (validHeight && and validConds) $
       do new_eclass <- reprPrat costFun (fst match) (target rule)
          merge costFun (getInt (snd match)) new_eclass
          pure ()
{-# INLINE applyMatch #-}

-- | gets the e-node of the target of the rule
-- TODO: add consts and modify
classOfENode :: (ClassStore m, HasCallStack) => CostFun -> Subst -> Pattern -> EGraphST m (Maybe EClassId)
classOfENode costFun subst (VarPat c)     = do let maybeEid = case Map.lookup (Right (fromEnum c)) subst of
                                                                  Just (SVOne v) -> Just v
                                                                  _              -> Nothing
                                               case maybeEid of
                                                 Nothing  -> pure Nothing
                                                 Just eid -> Just <$> canonical (getInt eid)
classOfENode costFun subst (Fixed (Const x)) = Just <$> add costFun (EConst x)
classOfENode costFun subst (Fixed target) = do newChildren <- mapM (classOfENode costFun subst) (getElems target)
                                               case sequence newChildren of
                                                 Nothing -> pure Nothing
                                                 Just cs -> do let new_enode = replaceChildren cs target
                                                               cs' <- mapM canonical cs
                                                               areConsts <- mapM isConst cs'
                                                               if and areConsts
                                                                 then do eid <- addTree costFun new_enode
                                                                         rebuild costFun -- eid new_enode
                                                                         pure (Just eid)
                                                                 else do en <- toENode new_enode
                                                                         en' <- canonize en
                                                                         gets (HashMap.lookup en' . _eNodeToEClass)
classOfENode _ _ (NAry _ _) = error "classOfENode: n-ary pattern unsupported"
classOfENode _ _ Hole       = error "classOfENode: Hole is only valid in MapP targets"
{-# INLINE classOfENode #-}

-- | adds the target of the rule into the e-graph
reprPrat :: (ClassStore m, HasCallStack) => CostFun -> Subst -> Pattern -> EGraphST m EClassId
reprPrat costFun subst (VarPat c)     = do
    let k = Right (fromEnum c)
    v <- case Map.lookup k subst of
           Nothing -> error $ "REPRPRAT_MISSING var=" <> show (fromEnum c) <> " substSize=" <> show (Map.size subst)
           Just (SVOne x) -> pure x
           Just (SVMap _) -> error $ "REPRPRAT_REST_AS_SINGLE var=" <> show (fromEnum c)
    canonical $ getInt v
reprPrat costFun subst (Fixed target) = do newChildren <- mapM (reprPrat costFun subst) (getElems target)
                                           addTree costFun (replaceChildren newChildren target)
reprPrat costFun subst Hole = error "REPRPRAT_HOLE: Hole must be filled by MapP"
reprPrat costFun subst (NAry op ncs) = do
    m <- IntMap.unionsWith (+) <$> mapM (childEidM costFun subst) ncs
    case IntMap.toList m of
      []        -> reprPrat costFun subst (Fixed (Const (if op == EAdd then 0 else 1)))
      [(c, 1)]  -> canonical c
      _         -> do en <- mkENaryM op m
                      add costFun en
{-# INLINE reprPrat #-}

-- | Adds a single child of an n-ary target pattern to the e-graph, returning
-- its contribution as a canonical multiset (so 'Rest' children carry their
-- 'IntMap' straight through without expansion).
childEidM :: (ClassStore m, HasCallStack) => CostFun -> Subst -> NChild -> EGraphST m (IntMap Int)
childEidM costFun subst (Ch p)     = (`IntMap.singleton` 1) <$> reprPrat costFun subst p
childEidM costFun subst (Rest c)   = restEidsM subst c
childEidM costFun subst (MapP p c) = do
  es <- restEids subst c
  ms <- forM es $ \e -> reprMapP costFun subst e p
  pure (imFromList ms)
{-# INLINE childEidM #-}

-- | The e-class ids bound to a rest variable, as a canonical multiset.
restEidsM :: (Monad m, HasCallStack) => Subst -> Char -> EGraphST m (IntMap Int)
restEidsM subst c = do
  let k = Right (fromEnum c)
  case Map.lookup k subst of
    Just (SVMap m) -> pure m
    Just (SVOne _) -> error $ "REPRPRAT_SINGLE_AS_REST var=" <> show (fromEnum c)
    Nothing        -> error $ "REPRPRAT_MISSING_REST var=" <> show (fromEnum c)
{-# INLINE restEidsM #-}

-- | The e-class ids bound to a rest variable, expanded one entry per
-- occurrence (used by 'MapP', which needs to instantiate per child).
restEids :: (Monad m, HasCallStack) => Subst -> Char -> EGraphST m [EClassId]
restEids subst c = expandedList <$> restEidsM subst c
{-# INLINE restEids #-}

-- | Build the target of a pattern where every `Hole` is filled with the
-- e-class `e` (used by 'MapP').
reprMapP :: (ClassStore m, HasCallStack) => CostFun -> Subst -> EClassId -> Pattern -> EGraphST m EClassId
reprMapP costFun subst e Hole = canonical e
reprMapP costFun subst e (VarPat c) = reprPrat costFun subst (VarPat c)
reprMapP costFun subst e (Fixed target) = do
  newChildren <- mapM (reprMapP costFun subst e) (getElems target)
  addTree costFun (replaceChildren newChildren target)
reprMapP costFun subst e (NAry op ncs) = do
  m <- IntMap.unionsWith (+) <$> mapM (childMapP costFun subst e) ncs
  case IntMap.toList m of
    []   -> reprPrat costFun subst (Fixed (Const (if op == EAdd then 0 else 1)))
    [(c, 1)] -> canonical c
    _    -> do en <- mkENaryM op m
               add costFun en
{-# INLINE reprMapP #-}

-- | A single child of an n-ary pattern inside a 'MapP' function.
childMapP :: (ClassStore m, HasCallStack) => CostFun -> Subst -> EClassId -> NChild -> EGraphST m (IntMap Int)
childMapP costFun subst e (Ch p)     = (`IntMap.singleton` 1) <$> reprMapP costFun subst e p
childMapP costFun subst e (Rest c)   = restEidsM subst c
childMapP costFun subst e (MapP _ _) = error "nested MapP unsupported"
{-# INLINE childMapP #-}

isValidHeight :: (ClassStore m, HasCallStack) => (Subst, ClassOrVar) -> EGraphST m Bool
isValidHeight match = do
      h <- case snd match of
             Left ec -> _height <$> getEClass ec
             Right _ -> pure 0
      pure $ h < 15
{-# INLINE isValidHeight #-}

-- | returns `True` if the condition of a rule is valid for that match
isValidConditions :: ClassStore m => Condition -> (Subst, ClassOrVar) -> EGraphST m Bool
isValidConditions (Condition f) match = f (fst match)
{-# INLINE isValidConditions #-}

-- * Tree to e-graph conversion and utility functions

-- | Creates an e-graph from an expression tree
fromTree :: (ClassStore m, HasCallStack) => CostFun -> Fix SRTree -> EGraphST m EClassId
fromTree costFun = cataM sequence (addTree costFun)
{-# INLINE fromTree #-}

-- | Builds an e-graph from multiple independent trees
fromTrees :: ClassStore m => CostFun -> [Fix SRTree] -> EGraphST m [EClassId]
fromTrees costFun = foldM (\rs t -> do eid <- fromTree costFun t; pure (eid:rs)) []
{-# INLINE fromTrees #-}

countParamsEg :: EGraph -> EClassId -> Int
countParamsEg eg rt = countParams . runIdentity $ getBestExpr rt `evalStateT` eg
countParamsUniqEg :: EGraph -> EClassId -> Int
countParamsUniqEg eg rt = countParamsUniq . runIdentity $ getBestExpr rt `evalStateT` eg


getBestENode eid = (_best . _info) <$> getEClass eid
{-# INLINE getBestENode #-}

-- | Maximum number of times an extraction may expand the same e-class along
-- any root-to-leaf expansion path. Rules such as @v0 -> v0 * v0 / v0@ make an
-- e-class contain itself (a cyclic e-class); without a per-class visit budget
-- the extractions below re-enter the cycle until their depth cap and the work
-- explodes combinatorially (or never terminates). Sibling (non-nested)
-- occurrences of a class are not limited -- only re-entry along one path.
maxClassVisits :: Int
maxClassVisits = 2

-- | Expression size used by the @maxlen@ pruning: the number of symbols of
-- the expression as printed -- every variable, parameter and numeric
-- constant counts one, every operator counts one, and a division is a single
-- operator (@Recip@ inside a product is the division; a product starting with
-- a division also counts the printed @1@ of @(1 / z)@). E.g.
-- @x0 * (t0 / (x1 ^ 2.0))@ has size 7, @x0 + x0 - x0@ has size 7 and
-- @(t0 + t0 + t0) * (x0 / (1 + x1))@ has size 11.
exprSize :: Fix SRTree -> Int
exprSize (Fix (Var _))       = 1
exprSize (Fix (Param _))     = 1
exprSize (Fix (Const _))     = 1
exprSize (Fix (Y _))         = 1
exprSize (Fix (Uni _ t))     = 1 + exprSize t
exprSize (Fix (Bin Mul l r)) = chainSize (flattenMul l ++ flattenMul r)
exprSize (Fix (Bin _ l r))   = 1 + exprSize l + exprSize r

-- | Printed size of a product chain: the symbols of every factor (a @Recip@
-- factor is @/ arg@, i.e. one operator plus its argument), one @*@ per join
-- between rendered units, and the @1@ placeholder when the chain starts with
-- a division.
chainSize :: [Fix SRTree] -> Int
chainSize fs = sum (map exprSize fs) + length plains + 2 * lead - 1
  where
    plains = filter (not . isRecFactor) fs
    lead   = if not (null fs) && isRecFactor (head fs) then 1 else 0

isRecFactor :: Fix SRTree -> Bool
isRecFactor (Fix (Uni Recip _)) = True
isRecFactor _                   = False

-- | The factors of a left-nested @*@ chain.
flattenMul :: Fix SRTree -> [Fix SRTree]
flattenMul (Fix (Bin Mul l r)) = flattenMul l ++ flattenMul r
flattenMul t                   = [t]

-- | The size budget for the children of a node whose own overhead is
-- @overhead@ symbols (0 = no limit on the total).
sizeBudget :: Int -> Int -> Int
sizeBudget mlen overhead = if mlen <= 0 then maxBound else max 0 (mlen - overhead)

-- | Cartesian product picking one element per list, keeping only the
-- combinations whose annotated sizes sum to at most @budget@, at most @n@ of
-- them. The lists must be sorted by size ascending (see 'bySize'), so a
-- branch is cut as soon as one element exceeds the remaining budget.
-- The intermediate partial combinations are capped at @maxPartials@, so a
-- size-sparse cross product costs bounded work (k * cap * list length) and
-- never the full product of the input lists.
crossBySize :: Int -> Int -> [[(a, Int)]] -> [[a]]
crossBySize n budget lists =
  take n [ reverse p | (p, _) <- foldl' step [([], budget)] lists ]
  where
    maxPartials = max 100 (2 * n)
    -- raw pairs examined per list per step: bounds the work of a size-sparse
    -- cross product (dense ones stop early anyway)
    maxScan     = max 2000 (8 * n)
    step partials xs =
      take maxPartials
        (take maxScan
          [ (a : p, b - sa)
          | (p, b) <- partials
          , (a, sa) <- takeWhile ((<= b) . snd) xs ])

-- | Annotate trees with their 'exprSize' and sort ascending by size. This is
-- the exact per-child cost for any position (in a product chain a @Recip@
-- factor costs its printed @/ arg@, which equals its standalone 'exprSize');
-- the join/@1@ placeholder overhead of a chain is carried by the caller's
-- 'sizeBudget' and the exact 'exprSize' guard on the built tree.
bySize :: [Fix SRTree] -> [(Fix SRTree, Int)]
bySize = sortOn snd . map (\t -> (t, exprSize t))

-- | Annotate the children of a binary node (kept for call-site symmetry).
annotateBin :: Op -> [Fix SRTree] -> [(Fix SRTree, Int)]
annotateBin _ = bySize

-- | The same for the children of an n-ary node.
annotateNAry :: NOp -> [Fix SRTree] -> [(Fix SRTree, Int)]
annotateNAry _ = bySize

-- | returns one expression rooted at e-class `eId`
-- Cycle-safe: a class already expanded 'maxClassVisits' times on the current
-- path is replaced by a @Var 0@ placeholder (same convention as
-- 'getBestExprBounded'), so cyclic e-classes yield a finite tree instead of
-- looping.
getExpressionFrom :: ClassStore m => EClassId -> EGraphST m (Fix SRTree)
getExpressionFrom = go IntMap.empty
  where
    go visits eId' = do
      let visits' = IntMap.insertWith (+) eId' 1 visits
      if visits' IntMap.! eId' > maxClassVisits
        then pure (Fix (Var 0))
        else do
          nodes <- _eNodes <$> getEClass eId'
          case Set.toList nodes of
            (n:_) -> case n of
              EVar ix     -> pure $ Fix $ Var ix
              EParam ix   -> pure $ Fix $ Param ix
              EConst x    -> pure $ Fix $ Const x
              EUni f t    -> Fix . Uni f <$> go visits' t
              EBin op l r -> Fix <$> (Bin op <$> go visits' l <*> go visits' r)
              ENAry op xs -> naryTree op <$> mapM (go visits') (expandedList xs)
            [] -> error "getExpressionFrom: empty eclass"
{-# INLINE getExpressionFrom #-}

-- | returns all expressions rooted at e-class `eId`
-- Cycle-safe: expansion branches whose path has already visited an e-class
-- 'maxClassVisits' times are cut (returning no trees), so cyclic e-classes
-- contribute a finite family of expressions instead of an infinite list.
getAllExpressionsFrom :: ClassStore m => EClassId -> EGraphST m [Fix SRTree]
getAllExpressionsFrom = go IntMap.empty
  where
    go visits eId' = do
      let visits' = IntMap.insertWith (+) eId' 1 visits
      if visits' IntMap.! eId' > maxClassVisits
        then pure []
        else do
          nodes <- Set.toList . _eNodes <$> getEClass eId'
          goNodes visits' nodes
    goNodes _ []     = pure []
    goNodes visits (n:ns) = do
        t <- case n of
                EVar ix     -> pure [Fix $ Var ix]
                EParam ix   -> pure [Fix $ Param ix]
                EConst x    -> pure [Fix $ Const x]
                EUni f t    -> Prelude.map (Fix . Uni f) <$> go visits t
                EBin op l r -> do l' <- go visits l
                                  r' <- go visits r
                                  pure $ [Fix $ Bin op li ri | li <- l', ri <- r']
                ENAry op xs -> do ts <- mapM (go visits) (expandedList xs)
                                  pure [ naryTree op comb | comb <- sequence ts ]
        ts <- goNodes visits ns
        pure (t ++ ts)
{-# INLINE getAllExpressionsFrom #-}

-- | Up to @n@ expressions rooted at @eId'@; trees of size more than @mlen@
-- (@mlen <= 0@ = no limit, size as in 'exprSize') are pruned as they are
-- built.
-- | Cap on the total number of e-class expansions per top-level extraction
-- call. Together with the per-path visit budget ('maxClassVisits') this
-- bounds the search *work* on dense/cyclic graphs, where the per-path budget
-- alone still leaves a combinatorial number of distinct paths; results are
-- truncated rather than letting the search explode.
maxExtractNodes :: Int
maxExtractNodes = 20000

getNExpressionsFrom :: ClassStore m => Int -> Int -> EClassId -> EGraphST m [Fix SRTree]
getNExpressionsFrom n mlen eId' = getNExpressionsFrom' n mlen 15 IntMap.empty eId' 

-- | Like 'getNExpressionsFrom', with an explicit depth cap, a per-path
-- e-class visit count (see 'maxClassVisits') and a total expansion budget
-- ('maxExtractNodes'): a class whose path budget is exhausted contributes no
-- trees, cutting cyclic re-entry instead of expanding it to the depth cap.
getNExpressionsFrom' :: ClassStore m => Int -> Int -> Int -> IntMap Int -> EClassId -> EGraphST m [Fix SRTree]
getNExpressionsFrom' n mlen d visits eId' = fst <$> goClass n d maxExtractNodes visits eId'
  where
    small t = mlen <= 0 || exprSize t <= mlen

    -- returns the expressions of the class and the remaining global budget
    goClass n' d b v e
      | b <= 0 || d <= 0 = pure ([], b)
      | otherwise = do
          let v' = IntMap.insertWith (+) e 1 v
          if v' IntMap.! e > maxClassVisits
            then pure ([], b)
            else do
              ec <- getEClass e
              let best  = _best (_info ec)
                  -- the cost-best e-node (usually the natural/terminal one)
                  -- first, terminals before deep junk: cycle e-nodes must not
                  -- starve the enumeration of the natural trees
                  nodes = sortOn (\en -> (if en == best then 0 else 1, length (eChildren en)))
                                 (Set.toList (_eNodes ec))
              (tts, b') <- goNodes n' d (b - 1) v' nodes
              pure (concat tts, b')

    goNodes _ _ b _ []     = pure ([], b)
    goNodes _ 0 b _ _      = pure ([], b)
    goNodes n' d b v nodes@(node:ns) = do
        -- every e-node gets an equal slice of the expansion budget, so cycle
        -- e-nodes cannot starve the natural ones
        let bSlice = max 1 (b `div` length nodes)
        (tt, _) <- case node of
                EVar ix     -> pure ([Fix $ Var ix], bSlice)
                EParam ix   -> pure ([Fix $ Param ix], bSlice)
                EConst x    -> pure ([Fix $ Const x], bSlice)
                EUni f t    -> do (ts, _) <- goClass n' (d-1) bSlice v t
                                  pure (filter small (Prelude.map (Fix . Uni f) ts), bSlice)
                EBin op l r -> do (l', _)  <- goClass n' (d-1) (bSlice `div` 2) v l
                                  (r', _) <- goClass n' (d-1) (bSlice `div` 2) v r
                                  pure ( [ t | [li, ri] <- crossBySize n (sizeBudget mlen (if op == Mul then 0 else 1))
                                                        [annotateBin op l', annotateBin op r']
                                             , let t = Fix (Bin op li ri), small t ]
                                       , bSlice)
                ENAry op xs -> do let ys = expandedList xs
                                  (tss, _) <- goClasses n' (d-1) bSlice v ys
                                  let k = length ys
                                  pure ( [ t | comb <- crossBySize n (sizeBudget mlen (if op == EMul then 0 else k-1))
                                                        (map (annotateNAry op) tss)
                                             , let t = naryTree op comb, small t ]
                                       , bSlice)
        let n'' = n' - length tt
        if n'' <= 0
          then pure ([tt], max 0 (b - bSlice))
          else do (ts, b2) <- goNodes n'' d (max 0 (b - bSlice)) v ns   -- sibling e-nodes share the depth level
                  pure (tt:ts, b2)

    goClasses _ _ b _ [] = pure ([], b)
    goClasses n' d b v xs = goC xs
      where
        bEach = max 1 (b `div` length xs)   -- equal slice per child
        goC [] = pure ([], b)
        goC (x:rest) = do
          (ts, _)    <- goClass n' d bEach v x
          (tss, b'') <- goC rest
          pure (ts : tss, b'')

getNEclassFrom :: ClassStore m => Int -> EClassId -> EGraphST m [[EClassId]]
getNEclassFrom n eid = getNEclassFrom' n 15 IntMap.empty eid

getNEclassFrom' :: ClassStore m => Int -> Int -> IntMap Int -> EClassId -> EGraphST m [[EClassId]]
getNEclassFrom' _ 0 _ _ = pure []
getNEclassFrom' n d visits eId' = do
  let visits' = IntMap.insertWith (+) eId' 1 visits
  if visits' IntMap.! eId' > maxClassVisits
    then pure []
    else do
      eId <- canonical eId'
      nodes <- Set.toList . _eNodes <$> getEClass eId'
      (Prelude.map (eId:) <$> go n d visits' nodes)
  where
    --go :: Int -> Int -> [ENode] -> EGraphST m [[EClassId]]
    go n' _ _ []     = pure []
    go n' 0 _ ts     = pure []
    go n' d v (node:ns) = do
        tt <- case node of
                EBin op l r -> do l' <- getNEclassFrom' n' (d-1) v l
                                  r' <- getNEclassFrom' n' (d-1) v r
                                  pure $ Prelude.take n [li <> ri | li <- l', ri <- r']
                ENAry op xs -> do ts <- mapM (getNEclassFrom' n' (d-1) v) xs
                                  pure $ Prelude.take n [ concat comb | comb <- sequence ts ]
                EUni f t    -> getNEclassFrom' n' (d-1) v t -- [[eid2:eid1]]
                EVar ix     -> pure [[]]
                EConst x    -> pure [[]]
                EParam ix   -> pure [[]]
        pure tt
        --let n'' = n' - length tt
        --if n'' <= 0
        --  then pure [tt]
        --  else do ts <- go n'' (d-1) ns
        --          pure (tt:ts)

getAllChildEClasses :: ClassStore m => EClassId -> EGraphST m [EClassId]
getAllChildEClasses eId' = do
  eId <- canonical eId'
  IntSet.toList <$> go [eId] IntSet.empty

  where
    hasNoTerminal :: [ENode] -> Bool
    hasNoTerminal = all (not . null . eChildren) 
    getNodes :: ClassStore m => EClassId -> EGraphST m [ENode]
    getNodes n = Set.toList . _eNodes <$> getEClass n

    go :: ClassStore m => [Int] -> IntSet.IntSet -> EGraphST m IntSet.IntSet
    go [] visited = pure visited
    go queue visited = do 
        nodes <- concatMap eChildren . concat . filter hasNoTerminal <$> mapM getNodes queue
        eids <- filter (\e -> e `IntSet.notMember` visited) <$> (mapM canonical nodes)
        go eids (visited `IntSet.union` IntSet.fromList queue)
            {-
    go n = do nodes <- gets (map decodeEnode . Set.toList . _eNodes . (IntMap.! n) . _eClass)
              let hasTerminal = any (null . childrenOf) nodes
              eids <- mapM canonical $ concatMap childrenOf nodes
              if hasTerminal
                then pure [n]
                else do eids' <- mapM go eids
                        pure ((n : eids) <> concat eids')
                        -}
{-# INLINE getAllChildEClasses #-}

getAllChildBestEClasses :: ClassStore m => EClassId -> EGraphST m [EClassId]
getAllChildBestEClasses eId' = do
  IntSet.toList <$> go IntSet.empty eId'
  where
    go :: ClassStore m => IntSet.IntSet -> EClassId -> EGraphST m IntSet.IntSet
    go acc n
      | IntSet.member n acc = pure acc
      | otherwise = do
          let acc' = IntSet.insert n acc
          node <- (_best . _info) <$> getEClass n
          eids <- mapM canonical $ eChildren node
          foldM go acc' eids

getAllChildBestEClassesRep :: ClassStore m => EClassId -> EGraphST m [EClassId]
getAllChildBestEClassesRep eId' = do
  go eId'
  where
    go :: ClassStore m => EClassId -> EGraphST m [EClassId]
    go n = do node <- (_best . _info) <$> getEClass n
              let hasTerminal = (null . eChildren) node
              eids <- mapM canonical $ eChildren node
              if hasTerminal
                then pure [n]
                else do eids' <- mapM go eids
                        pure (n : concat eids')

-- | returns a random expression rooted at e-class `eId`
getRndExpressionFrom :: EClassId -> EGraphST (State StdGen) (Fix SRTree)
getRndExpressionFrom eId' = do
    nodes <- Set.toList . _eNodes <$> getEClass eId'
    n <- lift $ randomFrom nodes
    case n of
      EUni f t    -> Fix . Uni f <$> getRndExpressionFrom t
      EBin op l r -> Fix <$> (Bin op <$> getRndExpressionFrom l <*> getRndExpressionFrom r)
      ENAry op xs -> naryTree op <$> mapM getRndExpressionFrom (expandedList xs)
      EVar ix     -> pure $ Fix $ Var ix
      EConst x    -> pure $ Fix $ Const x
      EParam ix   -> pure $ Fix $ Param ix
  where
    randomRange rng = state (randomR rng)
    randomFrom xs   = do n <- randomRange (0, length xs - 1)
                         pure $ xs !! n
{-# INLINE getRndExpressionFrom #-}

cleanMaps :: ClassStore m => EGraphST m ()
cleanMaps = do
  hasStore <- gets (isJust . _classStore)
  if hasStore
    -- the paged store is authoritative for both node->class and canonical
    -- lookups, so the bounded resident caches are simply reset (an O(n) rebuild
    -- of an unbounded map would defeat the out-of-core goal).
    then modify' $ \eg -> eg { _eNodeToEClass = HashMap.empty
                             , _canonicalMap = IntMap.empty
                             , _eClass = IntMap.empty }
    else do
      enode2eclass <- gets _eNodeToEClass
      entries <- forM (HashMap.toList enode2eclass) $ \(k,v) -> do
        k' <- canonize k
        v' <- canonical v
        pure (k',v')
      let enode2eclass' = HashMap.fromList entries
      eclassMap <- gets _eClass
      entries' <- forM (IntMap.toList eclassMap) $ \(k,v) -> do
        k' <- canonical k
        pure $ if k==k' then (Just (k,v)) else Nothing
      let eclassMap' = IntMap.fromList (catMaybes entries')
      modify' $ \eg -> eg { _eNodeToEClass = enode2eclass'
                          , _eClass = eclassMap' }
{-# INLINE cleanMaps #-}

-- | Evict the oldest @pct@ percent of entries from the resident caches.
-- For paged graphs, this selectively drops entries instead of wiping all caches
-- (which would destroy warm state). For resident graphs, this is a no-op.
evictOldestPct :: ClassStore m => Int -> EGraphST m ()
evictOldestPct pct
  | pct <= 0 || pct >= 100 = pure ()
  | otherwise = do
      hasStore <- gets (isJust . _classStore)
      when hasStore $ modify' $ \eg ->
        let m = _eClass eg
            n = IntMap.size m
            keep = n * (100 - pct) `div` 100
        in if keep < n && keep > 0
              then over eClass (const (IntMap.fromList (Prelude.drop (n - keep) (IntMap.toAscList m)))) eg
              else eg
{-# INLINE evictOldestPct #-}
