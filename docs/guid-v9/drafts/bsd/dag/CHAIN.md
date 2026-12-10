# Dependency chain of the GUID v9 BSD project (theorem layer)

Nodes: 150 (theorems and hand-written definitions reachable from `V9BSD`, compiler-generated structure machinery contracted). Direct edges: 369. After transitive reduction: 218. Edges implied by a longer path: 151 (networkx agrees).

An edge `a -> b` means the statement or proof of `a` mentions `b` directly. A redundant edge is a direct mention also reached through a longer chain; it is a candidate shortcut to inspect, not proof that the mention can be deleted (the longer chain may pass through statements that do not supply what the direct mention supplies).

## Reduced chain (every edge not implied by a longer path)

```
Arsenal.BSD.BSDStatement -> Arsenal.BSD.IsContinuation
Arsenal.BSD.BSDStatement -> Arsenal.BSD.algRank
Arsenal.BSD.EulerProductBound -> Arsenal.BSD.Hasse
Arsenal.BSD.FunctionalEquation -> Arsenal.BSD.gammaFactor
Arsenal.BSD.Hasse -> Arsenal.BSD.LocalHasse
Arsenal.BSD.IsContinuation.analyticAt_one -> Arsenal.BSD.IsContinuation
Arsenal.BSD.IsContinuation.of_entire -> Arsenal.BSD.IsContinuation
Arsenal.BSD.LFunction_one -> Arsenal.BSD.eulerProduct_apply_one
Arsenal.BSD.LFunction_one -> Arsenal.BSD.localPowerSeries_coeff_zero
Arsenal.BSD.LSeriesSummable_of_hasse -> Arsenal.BSD.EulerProductBound
Arsenal.BSD.LSeriesSummable_of_hasse -> Arsenal.BSD.lcoeff
Arsenal.BSD.LSeriesSummable_of_hasse -> Arsenal.BSD.localPowerSeries_coeff_bound
Arsenal.BSD.LSeriesSummable_of_hasse -> Arsenal.BSD.localPowerSeries_coeff_zero
Arsenal.BSD.LSeriesSummable_of_hasse -> Arsenal.R136a1.out
Arsenal.BSD.abs_eulerProduct_le -> Arsenal.BSD.CoeffBound
Arsenal.BSD.abs_eulerProduct_le -> Arsenal.BSD.eulerProduct_factorization
Arsenal.BSD.abs_eulerProduct_le -> Arsenal.BSD.eulerProduct_prime_pow
Arsenal.BSD.abs_eulerProduct_le -> Arsenal.BSD.sqrt_eq_prod_primeFactors
Arsenal.BSD.algRank -> Arsenal.BSD.Pts
Arsenal.BSD.algRank_eq_finrank -> Arsenal.BSD.algRank
Arsenal.BSD.algRank_eq_zero_iff -> Arsenal.BSD.algRank_eq_zero_iff_torsion
Arsenal.BSD.algRank_eq_zero_iff -> Arsenal.BSD.torsion_finite
Arsenal.BSD.algRank_eq_zero_iff_torsion -> Arsenal.BSD.algRank
Arsenal.BSD.algRank_ne_top -> Arsenal.BSD.algRank_eq_finrank
Arsenal.BSD.analytic_parity -> Arsenal.BSD.FunctionalEquation
Arsenal.BSD.analytic_parity -> Arsenal.BSD.gammaFactor_analyticAt
Arsenal.BSD.analytic_parity -> Arsenal.BSD.gammaFactor_one_ne_zero
Arsenal.BSD.analytic_parity -> Arsenal.BSD.order_parity_of_factor
Arsenal.BSD.bsdStatement_iff -> Arsenal.BSD.BSDStatement
Arsenal.BSD.bsdStatement_iff -> Arsenal.BSD.order_welldefined
Arsenal.BSD.card_residueField_rat -> Arsenal.BSD.instFactPrimeValNat_arsenal
Arsenal.BSD.continuation_unique -> Arsenal.BSD.IsContinuation
Arsenal.BSD.eulerProductBound_rat -> Arsenal.BSD.EulerProductBound
Arsenal.BSD.eulerProductBound_rat -> Arsenal.BSD.card_residueField_rat
Arsenal.BSD.eulerProductBound_rat -> Arsenal.BSD.lseriesSummable_eulerProduct_primes
Arsenal.BSD.eulerProduct_factorization -> Arsenal.BSD.isMultiplicative_eulerProduct_primes
Arsenal.BSD.eulerProduct_prime_pow -> Arsenal.BSD.northcott_primes
Arsenal.BSD.eulerProduct_prime_pow -> Arsenal.BSD.prod_trivialAt
Arsenal.BSD.existence_line -> Arsenal.BSD.IsContinuation.analyticAt_one
Arsenal.BSD.existence_line -> Arsenal.BSD.bsdStatement_iff
Arsenal.BSD.existence_line -> Arsenal.BSD.infinite_iff_algRank_pos
Arsenal.BSD.existence_line -> Arsenal.BSD.zero_iff_order_ne_zero
Arsenal.BSD.frobTrace -> Arsenal.BSD.count
Arsenal.BSD.gammaFactor_analyticAt -> Arsenal.BSD.gammaFactor
Arsenal.BSD.gammaFactor_one_ne_zero -> Arsenal.BSD.gammaFactor
Arsenal.BSD.infinite_iff_algRank_pos -> Arsenal.BSD.algRank_eq_zero_iff
Arsenal.BSD.invQuad_bound -> Arsenal.BSD.invQuad_coeff
Arsenal.BSD.invQuad_bound -> Arsenal.BSD.quad_bound
Arsenal.BSD.invQuad_bound_lin -> Arsenal.BSD.invQuad_coeff
Arsenal.BSD.invQuad_bound_lin -> Arsenal.BSD.lin_bound
Arsenal.BSD.invQuad_coeff -> Arsenal.BSD.invQuad
Arsenal.BSD.isMultiplicative_eulerProduct_primes -> Arsenal.BSD.factors
Arsenal.BSD.localPowerSeries_coeff_bound -> Arsenal.BSD.LocalHasse
Arsenal.BSD.localPowerSeries_coeff_bound -> Arsenal.BSD.invQuad_bound
Arsenal.BSD.localPowerSeries_coeff_bound -> Arsenal.BSD.invQuad_bound_lin
Arsenal.BSD.lseriesSummable_eulerProduct_primes -> Arsenal.BSD.abs_eulerProduct_le
Arsenal.BSD.lseriesSummable_eulerProduct_primes -> Arsenal.BSD.lseriesSummable_card_divisors
Arsenal.BSD.ofPowerSeries_trivialAt -> Arsenal.BSD.TrivialAt
Arsenal.BSD.order_ne_top -> Arsenal.BSD.LSeriesSummable_of_hasse
Arsenal.BSD.order_ne_top -> Arsenal.BSD.order_ne_top_of_summable
Arsenal.BSD.order_ne_top_of_LSeries -> Arsenal.BSD.LSeries_not_eventually_zero
Arsenal.BSD.order_ne_top_of_summable -> Arsenal.BSD.IsContinuation
Arsenal.BSD.order_ne_top_of_summable -> Arsenal.BSD.LFunction_one
Arsenal.BSD.order_ne_top_of_summable -> Arsenal.BSD.lcoeff
Arsenal.BSD.order_ne_top_of_summable -> Arsenal.BSD.order_ne_top_of_LSeries
Arsenal.BSD.order_ne_top_rat -> Arsenal.BSD.eulerProductBound_rat
Arsenal.BSD.order_ne_top_rat -> Arsenal.BSD.order_ne_top
Arsenal.BSD.order_parity_of_factor -> Arsenal.BSD.order_parity
Arsenal.BSD.order_welldefined -> Arsenal.BSD.continuation_unique
Arsenal.BSD.prime_pow_mul_apply -> Arsenal.BSD.TrivialAt
Arsenal.BSD.prod_trivialAt -> Arsenal.BSD.factors
Arsenal.BSD.prod_trivialAt -> Arsenal.BSD.ofPowerSeries_trivialAt
Arsenal.BSD.prod_trivialAt -> Arsenal.BSD.trivialAt_mul
Arsenal.BSD.prod_trivialAt -> Arsenal.BSD.trivialAt_one
Arsenal.BSD.torsion_finite -> Arsenal.BSD.Pts
Arsenal.BSD.trivialAt_mul -> Arsenal.BSD.prime_pow_mul_apply
Arsenal.BSD.trivialAt_one -> Arsenal.BSD.TrivialAt
Arsenal.R136a1.out -> Arsenal.R136a1
ProofPhase.API.BSD.LedgerInput.cont -> Arsenal.BSD.IsContinuation
ProofPhase.API.BSD.LedgerInput.cont -> ProofPhase.API.BSD.LedgerInput
ProofPhase.API.BSD.LedgerInput.cont -> ProofPhase.API.External
ProofPhase.API.BSD.LedgerInput.goldfeld -> ProofPhase.API.BSD.EulerData
ProofPhase.API.BSD.LedgerInput.goldfeld -> ProofPhase.API.BSD.LedgerInput
ProofPhase.API.BSD.LedgerInput.goldfeld -> ProofPhase.API.External
ProofPhase.API.BSD.ledgerCard -> Arsenal.BSD.bsdStatement_iff
ProofPhase.API.BSD.ledgerCard -> ProofPhase.API.BSD.LedgerInput.cont
ProofPhase.API.BSD.ledgerCard -> ProofPhase.API.BSD.LedgerInput.goldfeld
ProofPhase.API.BSD.ledgerCard -> ProofPhase.API.OpenStep
ProofPhase.API.BSD.ledgerCard -> ProofPhase.API.Problem
ProofPhase.API.Problem.holds -> ProofPhase.API.Problem.proved
ProofPhase.API.Problem.proved -> ProofPhase.API.Problem
ProofPhase.Closures.EulerCurve.curveCount -> Arsenal.BSD.Pts
ProofPhase.Closures.EulerCurve.curveCount -> Arsenal.BSD.reduceMod
ProofPhase.Closures.EulerCurve.curveCount -> ProofPhase.Closures.EulerCurve.instFactPrimePr
ProofPhase.Closures.EulerCurve.instFactPrimePr -> ProofPhase.Closures.EulerCurve.pr
ProofPhase.Closures.EulerCurve.ofCurve -> ProofPhase.API.BSD.EulerData
ProofPhase.Closures.EulerCurve.ofCurve -> ProofPhase.API.External
ProofPhase.Closures.EulerCurve.ofCurve -> ProofPhase.Closures.EulerCurve.curveCount
V9BSD.Card.GrossZagierKolyvagin -> Arsenal.BSD.algRank
V9BSD.Card.HighOrderBSD -> Arsenal.BSD.algRank
V9BSD.Card.Input.cont -> Arsenal.BSD.IsContinuation
V9BSD.Card.Input.cont -> ProofPhase.API.External
V9BSD.Card.Input.cont -> V9BSD.Card.Input
V9BSD.Card.Input.ell -> V9BSD.Card.Input
V9BSD.Card.Input.gzk -> ProofPhase.API.External
V9BSD.Card.Input.gzk -> V9BSD.Card.GrossZagierKolyvagin
V9BSD.Card.Input.gzk -> V9BSD.Card.Input
V9BSD.Card.Input.hasse -> Arsenal.BSD.Hasse
V9BSD.Card.Input.hasse -> Arsenal.R136a1
V9BSD.Card.Input.hasse -> ProofPhase.API.External
V9BSD.Card.Input.hasse -> V9BSD.Card.Input
V9BSD.Card.PointsFromZero -> Arsenal.BSD.algRank
V9BSD.Card.RankLeOrderHigh -> Arsenal.BSD.algRank
V9BSD.Card.bsd_iff_bounds -> Arsenal.BSD.bsdStatement_iff
V9BSD.Card.bsd_of_card -> Arsenal.BSD.bsdStatement_iff
V9BSD.Card.bsd_of_card -> Arsenal.BSD.order_ne_top_rat
V9BSD.Card.bsd_of_card -> V9BSD.Card.GrossZagierKolyvagin
V9BSD.Card.bsd_of_card -> V9BSD.Card.HighOrderBSD
V9BSD.Card.card_iff -> V9BSD.Card.bsd_of_card
V9BSD.Card.card_iff -> V9BSD.Card.highOrder_of_bsd
V9BSD.Card.card_weakBSD -> ProofPhase.API.Problem.holds
V9BSD.Card.card_weakBSD -> V9BSD.Card.problem
V9BSD.Card.card_weakBSD -> V9BSD.bsdStatement_iff_weakBSD
V9BSD.Card.counterexample_shape -> V9BSD.Card.bsd_of_card
V9BSD.Card.existence_line_of_card -> Arsenal.BSD.existence_line
V9BSD.Card.existence_line_of_card -> V9BSD.Card.bsd_of_card
V9BSD.Card.highOrder_iff -> V9BSD.Card.HighOrderBSD
V9BSD.Card.highOrder_iff -> V9BSD.Card.PointsFromZero
V9BSD.Card.highOrder_iff -> V9BSD.Card.RankLeOrderHigh
V9BSD.Card.highOrder_of_bsd -> Arsenal.BSD.bsdStatement_iff
V9BSD.Card.highOrder_of_bsd -> V9BSD.Card.HighOrderBSD
V9BSD.Card.problem -> ProofPhase.API.OpenStep
V9BSD.Card.problem -> ProofPhase.API.Problem
V9BSD.Card.problem -> V9BSD.Card.Input.cont
V9BSD.Card.problem -> V9BSD.Card.Input.ell
V9BSD.Card.problem -> V9BSD.Card.Input.gzk
V9BSD.Card.problem -> V9BSD.Card.Input.hasse
V9BSD.Card.problem -> V9BSD.Card.existence_line_of_card
V9BSD.Card.problem_open_iff -> V9BSD.Card.card_iff
V9BSD.Card.problem_open_iff -> V9BSD.Card.problem
V9BSD.Curves.E11 -> V9BSD.Curves.E11Z
V9BSD.Curves.E11Z_Δ -> V9BSD.Curves.E11Z
V9BSD.Curves.E11_Δ -> V9BSD.Curves.E11
V9BSD.Curves.E11_Δ -> V9BSD.Curves.E11Z_Δ
V9BSD.Curves.E37 -> V9BSD.Curves.E37Z
V9BSD.Curves.E37Z_Δ -> V9BSD.Curves.E37Z
V9BSD.Curves.E37_traces -> Arsenal.BSD.frobTrace
V9BSD.Curves.E37_traces -> Arsenal.BSD.reduceMod
V9BSD.Curves.E37_traces -> V9BSD.Curves.E37Z
V9BSD.Curves.E37_Δ -> V9BSD.Curves.E37
V9BSD.Curves.E37_Δ -> V9BSD.Curves.E37Z_Δ
V9BSD.Curves.E389 -> V9BSD.Curves.E389Z
V9BSD.Curves.E389Z_Δ -> V9BSD.Curves.E389Z
V9BSD.Curves.E389_Δ -> V9BSD.Curves.E389
V9BSD.Curves.E389_Δ -> V9BSD.Curves.E389Z_Δ
V9BSD.Curves.E5077 -> V9BSD.Curves.E5077Z
V9BSD.Curves.E5077Z_Δ -> V9BSD.Curves.E5077Z
V9BSD.Curves.E5077_open -> V9BSD.Card.highOrder_of_bsd
V9BSD.Curves.E5077_open -> V9BSD.Curves.E5077
V9BSD.Curves.E5077_open -> V9BSD.Curves.bsd_of_known
V9BSD.Curves.E5077_Δ -> V9BSD.Curves.E5077
V9BSD.Curves.E5077_Δ -> V9BSD.Curves.E5077Z_Δ
V9BSD.Curves.bsd_of_known -> Arsenal.BSD.bsdStatement_iff
V9BSD.Curves.bsd_of_known -> ProofPhase.API.External
V9BSD.Curves.generators_on_curves -> V9BSD.Curves.E37
V9BSD.Curves.generators_on_curves -> V9BSD.Curves.E389
V9BSD.Curves.generators_on_curves -> V9BSD.Curves.E5077
V9BSD.Curves.instIsEllipticRatE11 -> V9BSD.Curves.E11_Δ
V9BSD.Curves.instIsEllipticRatE37 -> V9BSD.Curves.E37_Δ
V9BSD.Curves.instIsEllipticRatE389 -> V9BSD.Curves.E389_Δ
V9BSD.Curves.instIsEllipticRatE5077 -> V9BSD.Curves.E5077_Δ
V9BSD.EntireContinuation.hasMeromorphicContinuation -> V9BSD.FC.HasMeromorphicContinuation
V9BSD.EntireContinuation.isContinuation -> Arsenal.BSD.IsContinuation.of_entire
V9BSD.EntireContinuation.isContinuation -> V9BSD.EntireContinuation
V9BSD.FC.HasMeromorphicContinuation -> V9BSD.EntireContinuation
V9BSD.FC.HasMeromorphicContinuation.unique -> V9BSD.FC.HasMeromorphicContinuation
V9BSD.FC.WeakBSD -> Arsenal.BSD.Pts
V9BSD.FC.WeakBSD -> V9BSD.FC.HasMeromorphicContinuation
V9BSD.Ledger.TiedLedgerInput.cont -> Arsenal.BSD.IsContinuation
V9BSD.Ledger.TiedLedgerInput.cont -> ProofPhase.API.External
V9BSD.Ledger.TiedLedgerInput.cont -> V9BSD.Ledger.TiedLedgerInput
V9BSD.Ledger.TiedLedgerInput.goldfeld -> ProofPhase.Closures.EulerCurve.ofCurve
V9BSD.Ledger.TiedLedgerInput.goldfeld -> V9BSD.Ledger.TiedLedgerInput.hH
V9BSD.Ledger.TiedLedgerInput.hH -> ProofPhase.API.External
V9BSD.Ledger.TiedLedgerInput.hH -> ProofPhase.Closures.EulerCurve.curveCount
V9BSD.Ledger.TiedLedgerInput.hH -> V9BSD.Ledger.TiedLedgerInput
V9BSD.Ledger.TiedLedgerInput.model -> V9BSD.Ledger.TiedLedgerInput
V9BSD.Ledger.slot_false_of_rootNumber_neg -> Arsenal.BSD.IsContinuation.analyticAt_one
V9BSD.Ledger.slot_false_of_rootNumber_neg -> Arsenal.BSD.analytic_parity
V9BSD.Ledger.slot_false_of_rootNumber_neg -> V9BSD.Ledger.unitLedger_balance_zero
V9BSD.Ledger.slot_forces_nonvanishing -> Arsenal.BSD.IsContinuation.analyticAt_one
V9BSD.Ledger.slot_forces_nonvanishing -> ProofPhase.API.BSD.LedgerInput.cont
V9BSD.Ledger.slot_forces_nonvanishing -> V9BSD.Ledger.slot_forces_order_zero
V9BSD.Ledger.slot_forces_order_zero -> ProofPhase.API.BSD.LedgerInput.goldfeld
V9BSD.Ledger.slot_forces_order_zero -> V9BSD.Ledger.unitLedger_balance_zero
V9BSD.Ledger.tied_ledger_bsd -> ProofPhase.API.BSD.ledgerCard
V9BSD.Ledger.tied_ledger_bsd -> ProofPhase.API.Problem.proved
V9BSD.Ledger.tied_ledger_bsd -> V9BSD.Ledger.TiedLedgerInput.cont
V9BSD.Ledger.tied_ledger_bsd -> V9BSD.Ledger.TiedLedgerInput.goldfeld
V9BSD.Ledger.unitLedger -> ProofPhase.API.BSD.EulerData
V9BSD.Ledger.unitLedger -> ProofPhase.API.External
V9BSD.Ledger.unitLedger_P -> V9BSD.Ledger.unitLedger_fac
V9BSD.Ledger.unitLedger_balance_zero -> V9BSD.Ledger.unitLedger_P
V9BSD.Ledger.unitLedger_fac -> ProofPhase.API.BSD.EulerData.p_gt_one
V9BSD.Ledger.unitLedger_fac -> V9BSD.Ledger.unitLedger
V9BSD.MordellWeil -> Arsenal.BSD.Pts
V9BSD.bsdStatement_iff_weakBSD -> Arsenal.BSD.algRank_eq_finrank
V9BSD.bsdStatement_iff_weakBSD -> Arsenal.BSD.bsdStatement_iff
V9BSD.bsdStatement_iff_weakBSD -> V9BSD.EntireContinuation.hasMeromorphicContinuation
V9BSD.bsdStatement_iff_weakBSD -> V9BSD.EntireContinuation.isContinuation
V9BSD.bsdStatement_iff_weakBSD -> V9BSD.FC.HasMeromorphicContinuation.unique
V9BSD.bsdStatement_iff_weakBSD -> V9BSD.FC.WeakBSD
V9BSD.bsdStatement_iff_weakBSD -> V9BSD.MordellWeil
V9BSD.bsdStatement_iff_weakBSD -> V9BSD.map_cast_eq_iff
V9BSD.bsd_order_ne_top_of_fg -> Arsenal.BSD.algRank_ne_top
V9BSD.bsd_order_ne_top_of_fg -> Arsenal.BSD.bsdStatement_iff
V9BSD.bsd_order_ne_top_of_fg -> V9BSD.MordellWeil
V9BSD.order_ne_top_of_hasse_rat -> Arsenal.BSD.order_ne_top_rat
```

## Redundant direct edges starting in V9BSD

| from | to | implied via |
|---|---|---|
| `V9BSD.Card.bsd_iff_bounds` | `Arsenal.BSD.BSDStatement` | `Arsenal.BSD.bsdStatement_iff` |
| `V9BSD.Card.bsd_iff_bounds` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.bsd_iff_bounds` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.bsd_of_card` | `Arsenal.BSD.BSDStatement` | `Arsenal.BSD.bsdStatement_iff` |
| `V9BSD.Card.bsd_of_card` | `Arsenal.BSD.Hasse` | `Arsenal.BSD.order_ne_top_rat` |
| `V9BSD.Card.bsd_of_card` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.bsd_of_card` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.bsd_of_card` | `Arsenal.R136a1` | `Arsenal.BSD.order_ne_top_rat` |
| `V9BSD.Card.card_iff` | `Arsenal.BSD.BSDStatement` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.card_iff` | `Arsenal.BSD.Hasse` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.card_iff` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.card_iff` | `Arsenal.R136a1` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.card_iff` | `V9BSD.Card.GrossZagierKolyvagin` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.card_iff` | `V9BSD.Card.HighOrderBSD` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.card_weakBSD` | `Arsenal.BSD.BSDStatement` | `V9BSD.Card.problem` |
| `V9BSD.Card.card_weakBSD` | `Arsenal.BSD.Pts` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.card_weakBSD` | `ProofPhase.API.Problem` | `ProofPhase.API.Problem.holds` |
| `V9BSD.Card.card_weakBSD` | `V9BSD.Card.Input` | `V9BSD.Card.problem` |
| `V9BSD.Card.card_weakBSD` | `V9BSD.EntireContinuation` | `V9BSD.FC.WeakBSD` |
| `V9BSD.Card.card_weakBSD` | `V9BSD.FC.WeakBSD` | `V9BSD.bsdStatement_iff_weakBSD` |
| `V9BSD.Card.card_weakBSD` | `V9BSD.MordellWeil` | `V9BSD.bsdStatement_iff_weakBSD` |
| `V9BSD.Card.counterexample_shape` | `Arsenal.BSD.BSDStatement` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.counterexample_shape` | `Arsenal.BSD.Hasse` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.counterexample_shape` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.counterexample_shape` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.counterexample_shape` | `Arsenal.R136a1` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.counterexample_shape` | `V9BSD.Card.GrossZagierKolyvagin` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.existence_line_of_card` | `Arsenal.BSD.Hasse` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.existence_line_of_card` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.existence_line` |
| `V9BSD.Card.existence_line_of_card` | `Arsenal.BSD.Pts` | `Arsenal.BSD.existence_line` |
| `V9BSD.Card.existence_line_of_card` | `Arsenal.R136a1` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.existence_line_of_card` | `V9BSD.Card.GrossZagierKolyvagin` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.existence_line_of_card` | `V9BSD.Card.HighOrderBSD` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.highOrder_iff` | `Arsenal.BSD.algRank` | `V9BSD.Card.HighOrderBSD` |
| `V9BSD.Card.highOrder_of_bsd` | `Arsenal.BSD.BSDStatement` | `Arsenal.BSD.bsdStatement_iff` |
| `V9BSD.Card.highOrder_of_bsd` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.highOrder_of_bsd` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.problem` | `Arsenal.BSD.BSDStatement` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.problem` | `Arsenal.BSD.Pts` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Card.problem` | `V9BSD.Card.HighOrderBSD` | `V9BSD.Card.bsd_of_card` |
| `V9BSD.Card.problem` | `V9BSD.Card.Input` | `V9BSD.Card.Input.cont` |
| `V9BSD.Card.problem` | `V9BSD.Card.bsd_of_card` | `V9BSD.Card.existence_line_of_card` |
| `V9BSD.Card.problem_open_iff` | `Arsenal.BSD.BSDStatement` | `V9BSD.Card.card_iff` |
| `V9BSD.Card.problem_open_iff` | `ProofPhase.API.Problem` | `V9BSD.Card.problem` |
| `V9BSD.Card.problem_open_iff` | `V9BSD.Card.HighOrderBSD` | `V9BSD.Card.card_iff` |
| `V9BSD.Card.problem_open_iff` | `V9BSD.Card.Input` | `V9BSD.Card.Input.cont` |
| `V9BSD.Card.problem_open_iff` | `V9BSD.Card.Input.cont` | `V9BSD.Card.problem` |
| `V9BSD.Card.problem_open_iff` | `V9BSD.Card.Input.gzk` | `V9BSD.Card.problem` |
| `V9BSD.Card.problem_open_iff` | `V9BSD.Card.Input.hasse` | `V9BSD.Card.problem` |
| `V9BSD.Curves.E11_Δ` | `V9BSD.Curves.E11Z` | `V9BSD.Curves.E11` |
| `V9BSD.Curves.E37_Δ` | `V9BSD.Curves.E37Z` | `V9BSD.Curves.E37` |
| `V9BSD.Curves.E389_Δ` | `V9BSD.Curves.E389Z` | `V9BSD.Curves.E389` |
| `V9BSD.Curves.E5077_open` | `Arsenal.BSD.IsContinuation` | `V9BSD.Card.highOrder_of_bsd` |
| `V9BSD.Curves.E5077_open` | `Arsenal.BSD.algRank` | `V9BSD.Card.HighOrderBSD` |
| `V9BSD.Curves.E5077_open` | `ProofPhase.API.External` | `V9BSD.Curves.bsd_of_known` |
| `V9BSD.Curves.E5077_open` | `V9BSD.Card.HighOrderBSD` | `V9BSD.Card.highOrder_of_bsd` |
| `V9BSD.Curves.E5077_Δ` | `V9BSD.Curves.E5077Z` | `V9BSD.Curves.E5077` |
| `V9BSD.Curves.bsd_of_known` | `Arsenal.BSD.BSDStatement` | `Arsenal.BSD.bsdStatement_iff` |
| `V9BSD.Curves.bsd_of_known` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Curves.bsd_of_known` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Curves.instIsEllipticRatE11` | `V9BSD.Curves.E11` | `V9BSD.Curves.E11_Δ` |
| `V9BSD.Curves.instIsEllipticRatE37` | `V9BSD.Curves.E37` | `V9BSD.Curves.E37_Δ` |
| `V9BSD.Curves.instIsEllipticRatE389` | `V9BSD.Curves.E389` | `V9BSD.Curves.E389_Δ` |
| `V9BSD.Curves.instIsEllipticRatE5077` | `V9BSD.Curves.E5077` | `V9BSD.Curves.E5077_Δ` |
| `V9BSD.EntireContinuation.hasMeromorphicContinuation` | `V9BSD.EntireContinuation` | `V9BSD.FC.HasMeromorphicContinuation` |
| `V9BSD.EntireContinuation.isContinuation` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.IsContinuation.of_entire` |
| `V9BSD.FC.HasMeromorphicContinuation.unique` | `V9BSD.EntireContinuation` | `V9BSD.FC.HasMeromorphicContinuation` |
| `V9BSD.Ledger.TiedLedgerInput.goldfeld` | `ProofPhase.API.BSD.EulerData` | `ProofPhase.Closures.EulerCurve.ofCurve` |
| `V9BSD.Ledger.TiedLedgerInput.goldfeld` | `ProofPhase.API.External` | `ProofPhase.Closures.EulerCurve.ofCurve` |
| `V9BSD.Ledger.TiedLedgerInput.goldfeld` | `V9BSD.Ledger.TiedLedgerInput` | `V9BSD.Ledger.TiedLedgerInput.hH` |
| `V9BSD.Ledger.TiedLedgerInput.hH` | `ProofPhase.Closures.EulerCurve.pr` | `ProofPhase.Closures.EulerCurve.curveCount` |
| `V9BSD.Ledger.slot_false_of_rootNumber_neg` | `Arsenal.BSD.FunctionalEquation` | `Arsenal.BSD.analytic_parity` |
| `V9BSD.Ledger.slot_false_of_rootNumber_neg` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.IsContinuation.analyticAt_one` |
| `V9BSD.Ledger.slot_false_of_rootNumber_neg` | `ProofPhase.API.BSD.EulerData` | `V9BSD.Ledger.unitLedger` |
| `V9BSD.Ledger.slot_false_of_rootNumber_neg` | `V9BSD.Ledger.unitLedger` | `V9BSD.Ledger.unitLedger_balance_zero` |
| `V9BSD.Ledger.slot_forces_nonvanishing` | `ProofPhase.API.BSD.EulerData` | `V9BSD.Ledger.slot_forces_order_zero` |
| `V9BSD.Ledger.slot_forces_nonvanishing` | `ProofPhase.API.BSD.LedgerInput` | `ProofPhase.API.BSD.LedgerInput.cont` |
| `V9BSD.Ledger.slot_forces_nonvanishing` | `V9BSD.Ledger.unitLedger` | `V9BSD.Ledger.slot_forces_order_zero` |
| `V9BSD.Ledger.slot_forces_order_zero` | `ProofPhase.API.BSD.EulerData` | `ProofPhase.API.BSD.LedgerInput.goldfeld` |
| `V9BSD.Ledger.slot_forces_order_zero` | `ProofPhase.API.BSD.LedgerInput` | `ProofPhase.API.BSD.LedgerInput.goldfeld` |
| `V9BSD.Ledger.slot_forces_order_zero` | `V9BSD.Ledger.unitLedger` | `V9BSD.Ledger.unitLedger_balance_zero` |
| `V9BSD.Ledger.tied_ledger_bsd` | `Arsenal.BSD.BSDStatement` | `ProofPhase.API.BSD.ledgerCard` |
| `V9BSD.Ledger.tied_ledger_bsd` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Ledger.tied_ledger_bsd` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.Ledger.tied_ledger_bsd` | `ProofPhase.API.BSD.EulerData` | `ProofPhase.API.BSD.ledgerCard` |
| `V9BSD.Ledger.tied_ledger_bsd` | `ProofPhase.API.BSD.LedgerInput` | `ProofPhase.API.BSD.ledgerCard` |
| `V9BSD.Ledger.tied_ledger_bsd` | `ProofPhase.API.External` | `ProofPhase.API.BSD.ledgerCard` |
| `V9BSD.Ledger.tied_ledger_bsd` | `ProofPhase.Closures.EulerCurve.ofCurve` | `V9BSD.Ledger.TiedLedgerInput.goldfeld` |
| `V9BSD.Ledger.tied_ledger_bsd` | `V9BSD.Ledger.TiedLedgerInput` | `V9BSD.Ledger.TiedLedgerInput.cont` |
| `V9BSD.Ledger.tied_ledger_bsd` | `V9BSD.Ledger.TiedLedgerInput.hH` | `V9BSD.Ledger.TiedLedgerInput.goldfeld` |
| `V9BSD.Ledger.unitLedger_P` | `ProofPhase.API.BSD.EulerData` | `V9BSD.Ledger.unitLedger` |
| `V9BSD.Ledger.unitLedger_P` | `V9BSD.Ledger.unitLedger` | `V9BSD.Ledger.unitLedger_fac` |
| `V9BSD.Ledger.unitLedger_balance_zero` | `ProofPhase.API.BSD.EulerData` | `V9BSD.Ledger.unitLedger` |
| `V9BSD.Ledger.unitLedger_balance_zero` | `V9BSD.Ledger.unitLedger` | `V9BSD.Ledger.unitLedger_P` |
| `V9BSD.Ledger.unitLedger_fac` | `ProofPhase.API.BSD.EulerData` | `V9BSD.Ledger.unitLedger` |
| `V9BSD.bsdStatement_iff_weakBSD` | `Arsenal.BSD.BSDStatement` | `Arsenal.BSD.bsdStatement_iff` |
| `V9BSD.bsdStatement_iff_weakBSD` | `Arsenal.BSD.Pts` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.bsdStatement_iff_weakBSD` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.bsdStatement_iff_weakBSD` | `V9BSD.EntireContinuation` | `V9BSD.EntireContinuation.hasMeromorphicContinuation` |
| `V9BSD.bsdStatement_iff_weakBSD` | `V9BSD.FC.HasMeromorphicContinuation` | `V9BSD.EntireContinuation.hasMeromorphicContinuation` |
| `V9BSD.bsd_order_ne_top_of_fg` | `Arsenal.BSD.BSDStatement` | `Arsenal.BSD.bsdStatement_iff` |
| `V9BSD.bsd_order_ne_top_of_fg` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.bsd_order_ne_top_of_fg` | `Arsenal.BSD.algRank` | `Arsenal.BSD.BSDStatement` |
| `V9BSD.order_ne_top_of_hasse_rat` | `Arsenal.BSD.Hasse` | `Arsenal.BSD.order_ne_top_rat` |
| `V9BSD.order_ne_top_of_hasse_rat` | `Arsenal.BSD.IsContinuation` | `Arsenal.BSD.order_ne_top_rat` |
| `V9BSD.order_ne_top_of_hasse_rat` | `Arsenal.R136a1` | `Arsenal.BSD.order_ne_top_rat` |

All 151 redundant edges (including the copied D6 modules): `dag/layer-redundant.tsv`.
