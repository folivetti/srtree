# Changelog for srtree

## 3.1.0.0

- **Bare-wildcard rule sources** (`Algorithm.EqSat.DB`): a rule whose source is
  a bare pattern variable (e.g. `v0 -> v0*v0/v0`) now matches every e-class
  (`matchBareVar`); previously the operator-anchored matchers silently matched
  nothing. The rule seen-set is keyed by the whole rule, so two rules sharing a
  source (e.g. `v0 -> v0*v0/v0` and `v0 -> v0+v0-v0`) no longer shadow each
  other's matches.
- **Constant folding no longer corrupts parameter structure**
  (`Algorithm.EqSat.Build`, `foldConsts`): a node whose constant analysis
  collapsed to `ParamIx` was replaced by `EParam`, so `recip(t0)` folded to
  `t0`, `t0 * t1` to `t0`, `t0 / t1` to `t0 * t1`, and rewrite targets such as
  `recip(t0) * ...` silently disappeared at insertion. Only true numeric
  constants fold now.
- **Cycle-safe expression extraction** (`Algorithm.EqSat.Build`): rules that
  merge an e-class with its own descendants (e.g. `v0 -> v0*v0/v0`) create
  cyclic e-classes; `getExpressionFrom`, `getAllExpressionsFrom`,
  `getNExpressionsFrom` and `getNEclassFrom` now carry a per-path e-class
  visit budget (`maxClassVisits`, a class already visited twice on a path is
  cut / replaced by a `Var 0` placeholder) and a global expansion budget
  (`maxExtractNodes`) split into equal slices per e-node and per child, and
  visit cost-best e-nodes first. The depth cap is consumed per nesting level
  (sibling e-nodes share their level).
- **Maximum expression size for enumeration** (`exprSize`, `crossBySize`):
  `getNExpressionsFrom` takes a maximum size (0 = unlimited) counted as the
  printed symbols of the expression (variables, parameters, constants and
  operators each count one; a division is one operator, including the
  printed `1` of a leading `(1 / z)` factor). Size-pruned cross products are
  generated with bounded work instead of materialising the full product.
- **BREAKING**: `getNExpressionsFrom`/`getNExpressionsFrom'` take the maximum
  size argument and a visit map; `getNEclassFrom'` takes a visit map;
  `matchSaturated` takes the whole `Rule` instead of its source pattern.

## 3.0.2.0

- **Pattern parser: reject trailing input** (`Text.ParseRule`): a pattern with
  trailing garbage (e.g. an unknown function like `negate(v1)` before this
  release) was silently truncated — `v0 * recip(exp(nope(v1)))` parsed as just
  `v0`, so a user rule could quietly become something completely different
  (and unsound). The parser now fails with `unexpected trailing input in
  pattern`.
- **Rest patterns (`...`)** (`Text.ParseRule`): `...` in a pattern matches the
  remaining factors of a product (or summands of a sum) of any arity, e.g.
  `exp(v1) * ... -> recip(exp(negate(v1))) * ...` rewrites the `exp` factor
  inside any product. Needed because n-ary matching is exact-multiset: a
  two-factor pattern never matches a three-factor product node. At most one
  rest per side; a source rest must also appear in the target.
- **Pattern vocabulary: `negate`/`neg`** (and capitalized aliases) encoding
  negation as `-1 * x`, matching the rule DSL's `negate`.

## 3.0.1.0

- **User-supplied equivalence rules** (new exposed module `Text.ParseRule`):
  parsing and resolution of user-written eqsat rules and rule sets.
  - `parseRule` / `parseRules`: rule syntax `lhs -> rhs` (also `=>`),
    `lhs <=> rhs` (also `==`), optional conditions on the matched wildcards
    (`x / x -> 1 | isNotZero(x), isPositive(y)`). Patterns use the usual
    expression syntax; `v<i>` or a single letter `[a-zA-Z]` are wildcards.
    Validation rejects unbound target/condition variables and unknown
    predicates. `#` comments; one rule per line or `;`-separated.
  - `conditionRegistry`: the named condition predicates usable in rules
    (`isConst`, `isConstPos`, `isNotParam`, `isNotZero`, `isEven`,
    `isInteger`, `isPositive`, `isValid`).
  - `rulesetNames` / `rulesetByName` / `resolveRules`: builtin rule sets
    (`default`, `params`, `simple`, `constant`, `basic`, `fun`,
    `merge-only`), `@FILE` rule files, or inline `;`-separated rules.
- **`Algorithm.EqSat.Simplify`**: new `rewritesMergeOnly` rule set (rules that
  only merge e-classes or shrink expressions without introducing new
  sub-expressions: `x + 0 -> x`, `x * 1 -> x`, `x - x -> 0`, `x / x -> 1`,
  ...). Newly exported: `ConstrFun`, `isConstPt`, `isConstPos`, `isNotParam`,
  `isNotZero`, `isEven`, `isInteger`, `isPositive`, `isValid`,
  `rewritesWithParam`.

## 3.0.0.7

- **Bound profile-likelihood walk restarts** (`ConfidenceIntervals`): the
  per-parameter profile walk restarted from every marginally better optimum it
  found and `getAllProfiles`' restart limit was a no-op (both branches
  identical), so profiling weakly-identified parameters could run effectively
  forever. `getProfile` now caps internal restarts (5) and `getAllProfiles`
  gives up after its restart limit instead of re-profiling indefinitely.
- **`PowerAbs` static-base gradient fix** (`Algorithm.SRTree.AD.Unboxed`): in
  the multi-threaded `evalGradVec` backward pass, the static-left/dynamic-right
  case of opcode 5 (`PowerAbs`, i.e. `|l|^r`) passed the static left child's
  buffer offset to `bwdST` instead of the dynamic right child's. The computed
  exponent gradient was written to the static node's unused adjoint slot, so
  parameters in the exponent (e.g. `|x0|^(t0*x0)`) received no gradient. This
  silently degraded NLopt fits for such expressions (wrong eggp fitness and
  refits); the gradient is now accumulated on the correct right child.
  Added a finite-difference regression test for this case.

## 3.0.0.6

- **AD theta-length guards** (`Algorithm.SRTree.AD.CompiledAD` +
  `Algorithm.SRTree.AD.Unboxed`): `CompiledTree` gains `ctMaxParam` and
  `evalGrad`/`evalGradVec`/`evalLossVec` fail soft with NaN when the theta
  vector is shorter than the tree's largest `Param` index, instead of writing
  out of bounds (which corrupted the heap).
- **Param bounds guards** (`Data.SRTree.Eval`): `compile`, `compileLoss` and
  `evalTree` return NaN for a `Param` index beyond the theta length.
- **Confidence intervals** (`Algorithm.SRTree.ConfidenceIntervals`): added
  `maxParamOf` and `distExtraParams`; `getAllProfiles` now validates theta
  against the tree's max param plus the distribution's extra parameters, and
  supports 1-parameter models (previously required >= 2). Removed a leftover
  `Debug.Trace`.

## 3.0.0.5

- **Fix NLopt re-entered thousands of times per fit** (`NonlinearOpt` + `SearchSR`):
  - `minimizeNLLWith` no longer `{-# INLINE #-}` and forces the NLopt result
    once (`t_opt `seq` nEvs `seq` ...`), so the optimization is not re-run at
    every use site. Previously GHC duplicated the lazy `where` thunk, re-entering
    NLopt ~tens of thousands of times for a single fit of expressions with a
    parameter in a division/log denominator (e.g. `t1/(x0+t1)`).
  - `fitnessFun` now `DeepSeq.force`s the `minimizeNLL'` result, so the parallel
    fit's forcing of both the fitness and the theta does not re-trigger the
    unshared optimization.
  - Effect: previously-hanging eggp fits (e.g. `gen=6, nPop=30`) now complete in
    ~1-9 s.

## 3.0.0.4

- **Export `createLoss`**: expose compiled loss function for external use
- **Fix `paretoFront` type signature**: corrected return type in `SearchSR.hs`

## 3.0.0.3

- **Profile-likelihood CI overhaul** (`ConfidenceIntervals`):
  - Fixed `paramCI` to use F-distribution with 1 numerator df (was k df),
    matching per-parameter profiling semantics
  - `getAllProfiles`: added restart limit (5), defensive guard for short theta,
    auto-compute Laplace CIs when estCIs is empty, and `recomputeStdErr` helper
  - `getProfile`: fixed `tau_max` to use 1 df; added `LeastSquares` profile
    statistic `n * log(MSE(t)/MSE(opt))` (was raw `2*(MSE(t)-MSE(opt))` which
    differs by factor n/(2*MSE)); increased step limit 300→500; added fallback
    for small gradient in `inv_slope'`; guarded `nll_cond < nll_opt` with epsilon
  - `getProfileCnstr`/`getEndPoint`: replaced NELDERMEAD+AugLag with robust
    bisection on the profiled NLL; wider search bounds (50× se); NaN guards
  - `getStatsFromModel`: for `LeastSquares`, scale covariance by MSE (was
    unscaled); use `max 0` for sqrt of diagonal to avoid numerical NaN
  - `createSplines`: enforce monotonicity on (tau,θ) and (θ,tau) pairs to
    prevent spline extrapolation garbage; accepts `optTh` parameter
- **Test CI executable**: new `test-ci` app in `apps/TestCI` for investigating
  profile-likelihood backends on real datasets
- **CI tests**: new `CITests` module covering monotonicity, spline, and
  negative-tau regression tests

## 3.0.0.2

- Added parser for NeoGP.jl 

## 3.0.0.1

- Fixed some wrong bounds 

## 3.0.0.0

- **BREAKING**: Removed the Accelerate AD backend (`Algorithm.SRTree.AD.Accelerate`).
  The `ADBackEnd` type now only has `SingleThread` and `MultiThread` constructors.
  This removes the `accelerate` and `accelerate-llvm-native` dependencies.
- Out-of-core equality saturation with paged e-graph store (SQLite/PostgreSQL)
- Frontier re-saturation: mark changed classes and re-saturate only the frontier
- Streaming matcher for n-ary and cached genericJoin paths (O(1) memory on paged graphs)
- Cycle-safe and size-budgeted `getBestExpr` extraction
- Bounded cost/best fixpoints so recalc terminates on cyclic graphs
- Bounded node-to-class and canonical maps on paged graphs (LRU caches)
- Fast ByteString double parser for dataset loading
- Thread `Loss` (not `Distribution`) through fitness functions; add `readLoss`
- Multiset e-graph improvements

## 2.0.1.7 

- Added log10 MSE fitness function 

## 2.0.1.6

- Added Fractional Bayes model selection

## 2.0.1.5

- Fix `refit` to only replace the fitness if it improves the fitness 
- Fix `paretoFront` 

## 2.0.1.4

- Added `loadTrainingOnly`, `splitData`, and `loadX` to `Data.SRTree.Datasets`
- Added `getFitness`, `getTheta`, `getSize`, `isSizeOf`, `getBestFitness` to `Algorithm.EqSat.Egraph`
- Added `parseNonTerms` to `Text.ParseSR` 
- Added module `Algorithm.EqSat.SearchSR` with support functions for SR algorithms with EqSat

## 2.0.1.3

- Fix compatibility with stackage nightly 

## 2.0.1.2

- Fix bug where the parameters were printed as `t[:,ix]` instead of `t[ix]` in `showPython`

## 2.0.1.1

- MSE loss is now the default
- Renamed `--distribution` argument to `--loss` in eggp and easter.
- Fixed bug with Gaussian distribution and fixed number of parameters.
- Fixed bug in which `--number-params 0` would create parameters.
- Fixed bug in `rEGGression` that pattern matched equivalent expressions.
- Support to `--numpy` flag that prints the output as a numpy expression (experimental, eggp only).
- Support to `--simplify` flag that simplifies the expressions before displaying (experimental, eggp only).

## 2.0.1.0

- Support to Multiview Symbolic Regression in eggp and symregg.
- Support to `--number-params` argument that limits the maximum number of parameters and allow repated parameters in an expression.

## 2.0.0.4

- Cleaned up test cases (they were deprecated), will include new ones later 

## 2.0.0.3

- Fixed compatibility with random-1.3.0 and GHC-9.12.1 
- Fixed bug in Bernoulli distribution 
- Removed `log(sqrt(x))` rule in parametric rules due to generating longer expressions 
- Fixed DL calculation without the correct number of parameters 
- Fixed memory issue when querying pattern distribution 

## 2.0.0.0 

- Complete refactoring of the library
- Integration of other tools such as: srtree-opt, srtree-tools, srsimplify
- Implementation of Equality Saturation and support to e-graph 
- Using Massiv for performance 
- Using NLOpt as the optimization library 

## 1.1.0.0

- Reorganization of modules
- Renaming AD functions
- Inclusion of reverse mode that calculates the diagonal of and the full Hessian matrices

## 1.0.0.5

- Changed `base` and `mtl` versions

## 1.0.0.4

- Removed benchmarking code that demanded more dependencies

## 1.0.0.3

- Fixed issue with HUnit test

## 1.0.0.2

- Export `Fix` from `Data.SRTRee`
- `paramsToConst` function

## 1.0.0.1

- Fix `vector` version bounds
- Included benchmarking of `ad` package

## 1.0.0.0

- Complete refactoring of source
- We now work with the SRTree data type fixed point
- Symbolic derivative by Param or Var
- Forward mode autodiff
- Optimized gradient calculation of parameters if each parameter occurs only once in the expression

## 0.1.3.0

- `countParams` function

## 0.1.2.1

- Better bounds for base (compatible with stackage nightly)

## 0.1.2.0

- Implemented `deriveParamBy` to calculate the derivative by the parameters indexed by `ix`

## 0.1.1.0

- Fixed compilation bug

## 0.1.0.0

- Initial version
