# Dependency chain of the GUID v9 Hodge project (theorem layer)

Nodes: 83 (theorems and hand-written definitions reachable from `V9Hodge`, compiler-generated structure machinery contracted). Direct edges: 217. After transitive reduction: 128. Edges implied by a longer path: 89 (networkx agrees).

An edge `a -> b` means the statement or proof of `a` mentions `b` directly. A redundant edge is a direct mention also reached through a longer chain; it is a candidate shortcut to inspect, not proof that the mention can be deleted (the longer chain may pass through statements that do not supply what the direct mention supplies).

## Reduced chain (every edge not implied by a longer path)

```
ProofPhase.API.Hodge.CurveClassInput.alg_le -> ProofPhase.API.External
ProofPhase.API.Hodge.CurveClassInput.alg_le -> ProofPhase.API.Hodge.CurveClassInput
ProofPhase.API.Hodge.CurveClassInput.hl_alg -> ProofPhase.API.Hodge.CurveClassInput
ProofPhase.API.Hodge.CurveClassInput.hl_alg -> ProofPhase.API.Hodge.DivisorInput.div_hodge
ProofPhase.API.Hodge.CurveClassInput.hl_alg -> ProofPhase.API.Hodge.Input
ProofPhase.API.Hodge.CurveClassInput.hl_hodge -> ProofPhase.API.External
ProofPhase.API.Hodge.CurveClassInput.hl_hodge -> ProofPhase.API.Hodge.CurveClassInput
ProofPhase.API.Hodge.CurveClassInput.hl_hodge -> ProofPhase.API.Hodge.DivisorInput
ProofPhase.API.Hodge.CurveClassInput.holds -> ProofPhase.API.Hodge.CurveClassInput.alg_le
ProofPhase.API.Hodge.CurveClassInput.holds -> ProofPhase.API.Hodge.CurveClassInput.hl_alg
ProofPhase.API.Hodge.CurveClassInput.holds -> ProofPhase.API.Hodge.CurveClassInput.hl_hodge
ProofPhase.API.Hodge.CurveClassInput.holds -> ProofPhase.API.Hodge.DivisorInput.holds
ProofPhase.API.Hodge.CurveClassInput.holds -> ProofPhase.Hodge.transfer
ProofPhase.API.Hodge.CurveInput.fd -> ProofPhase.API.Hodge.CurveInput
ProofPhase.API.Hodge.CurveInput.geometry -> ProofPhase.API.External
ProofPhase.API.Hodge.CurveInput.geometry -> ProofPhase.API.Hodge.CurveInput
ProofPhase.API.Hodge.CurveInput.hg -> ProofPhase.API.Hodge.CurveInput
ProofPhase.API.Hodge.CurveInput.hq -> ProofPhase.API.Hodge.CurveInput
ProofPhase.API.Hodge.DivisorInput.div_hodge -> ProofPhase.API.External
ProofPhase.API.Hodge.DivisorInput.div_hodge -> ProofPhase.API.Hodge.DivisorInput
ProofPhase.API.Hodge.DivisorInput.exact -> ProofPhase.API.External
ProofPhase.API.Hodge.DivisorInput.exact -> ProofPhase.API.Hodge.DivisorInput
ProofPhase.API.Hodge.DivisorInput.hodge_int -> ProofPhase.API.External
ProofPhase.API.Hodge.DivisorInput.hodge_int -> ProofPhase.API.Hodge.DivisorInput
ProofPhase.API.Hodge.DivisorInput.holds -> ProofPhase.API.Hodge.DivisorInput.div_hodge
ProofPhase.API.Hodge.DivisorInput.holds -> ProofPhase.API.Hodge.DivisorInput.exact
ProofPhase.API.Hodge.DivisorInput.holds -> ProofPhase.API.Hodge.DivisorInput.hodge_int
ProofPhase.API.Hodge.DivisorInput.holds -> ProofPhase.API.Hodge.problem
ProofPhase.API.Hodge.DivisorInput.holds -> ProofPhase.Hodge.lefschetz11
ProofPhase.API.Hodge.DivisorInput.holds -> ProofPhase.Hodge.rational_descent
ProofPhase.API.Hodge.HodgeConjecture -> ProofPhase.API.Hodge.Input
ProofPhase.API.Hodge.HodgeConjecture -> ProofPhase.API.OpenStep
ProofPhase.API.Hodge.Input.alg_le -> ProofPhase.API.External
ProofPhase.API.Hodge.Input.alg_le -> ProofPhase.API.Hodge.Input
ProofPhase.API.Hodge.IntegralHodge -> ProofPhase.API.Hodge.IntegralInput
ProofPhase.API.Hodge.PosInput.alg_cs -> ProofPhase.API.Hodge.PosInput.alg_nonneg
ProofPhase.API.Hodge.PosInput.alg_cs -> ProofPhase.API.Hodge.PosInput.symm
ProofPhase.API.Hodge.PosInput.alg_cs -> ProofPhase.Hodge.cs_of_nonneg
ProofPhase.API.Hodge.PosInput.alg_nonneg -> ProofPhase.API.Hodge.PosInput.alg_pos
ProofPhase.API.Hodge.PosInput.alg_pos -> ProofPhase.API.Hodge.Input.alg_le
ProofPhase.API.Hodge.PosInput.alg_pos -> ProofPhase.API.Hodge.PosInput.hr
ProofPhase.API.Hodge.PosInput.hr -> ProofPhase.API.External
ProofPhase.API.Hodge.PosInput.hr -> ProofPhase.API.Hodge.Input
ProofPhase.API.Hodge.PosInput.hr -> ProofPhase.API.Hodge.PosInput
ProofPhase.API.Hodge.PosInput.symm -> ProofPhase.API.Hodge.Input
ProofPhase.API.Hodge.PosInput.symm -> ProofPhase.API.Hodge.PosInput
ProofPhase.API.Hodge.StandardHodge -> ProofPhase.API.Hodge.WeilInput
ProofPhase.API.Hodge.StandardHodge -> ProofPhase.API.OpenStep
ProofPhase.API.Hodge.curveCard -> ProofPhase.API.Hodge.CurveInput.geometry
ProofPhase.API.Hodge.curveCard -> ProofPhase.API.Hodge.CurveInput.hg
ProofPhase.API.Hodge.curveCard -> ProofPhase.API.Hodge.CurveInput.hq
ProofPhase.API.Hodge.curveCard -> ProofPhase.API.OpenStep
ProofPhase.API.Hodge.curveCard -> ProofPhase.API.Problem
ProofPhase.API.Hodge.curveCard -> ProofPhase.Hodge.weil_bound_abs
ProofPhase.API.Hodge.curve_open -> ProofPhase.API.Hodge.CurveInput.fd
ProofPhase.API.Hodge.curve_open -> ProofPhase.API.Hodge.curveCard
ProofPhase.API.Hodge.curve_open -> ProofPhase.API.Problem.holds
ProofPhase.API.Hodge.curve_open -> ProofPhase.Hodge.hodgeIndex_of_sigPos
ProofPhase.API.Hodge.hr_of_polHS -> ProofPhase.API.Hodge.Input
ProofPhase.API.Hodge.hr_of_polHS -> ProofPhase.Hodge.PolHS.hodge_pos
ProofPhase.API.Hodge.integral_fails -> ProofPhase.API.External
ProofPhase.API.Hodge.integral_fails -> ProofPhase.API.Hodge.IntegralHodge
ProofPhase.API.Hodge.integral_fails -> ProofPhase.Hodge.integral_needs_torsion
ProofPhase.API.Hodge.problem -> ProofPhase.API.Hodge.HodgeConjecture
ProofPhase.API.Hodge.problem -> ProofPhase.API.Hodge.Input.alg_le
ProofPhase.API.Hodge.problem -> ProofPhase.API.Problem
ProofPhase.API.Hodge.weilCard -> ProofPhase.API.Hodge.StandardHodge
ProofPhase.API.Hodge.weilCard -> ProofPhase.API.Problem
ProofPhase.API.Hodge.weilCard -> ProofPhase.Hodge.eigen_on_circle_form
ProofPhase.API.Problem.holds -> ProofPhase.API.Problem.proved
ProofPhase.API.Problem.proved -> ProofPhase.API.Problem
ProofPhase.Hodge.PolHS.hodge_pos -> ProofPhase.Hodge.PolHS.mem_hodge
ProofPhase.Hodge.PolHS.hodge_pos -> ProofPhase.Hodge.PolHS.pos
ProofPhase.Hodge.PolHS.mem_hodge -> ProofPhase.Hodge.PolHS
ProofPhase.Hodge.PolHS.pos -> ProofPhase.Hodge.PolHS
ProofPhase.Hodge.castelnuovo_severi -> ProofPhase.Hodge.HodgeIndex
ProofPhase.Hodge.cs_of_nonneg -> ProofPhase.Hodge.sq_add_smul
ProofPhase.Hodge.hodgeIndex_of_sigPos -> ProofPhase.Hodge.HodgeIndex
ProofPhase.Hodge.weil_bound -> ProofPhase.Hodge.weil_form
ProofPhase.Hodge.weil_bound_abs -> ProofPhase.Hodge.weil_bound
ProofPhase.Hodge.weil_form -> ProofPhase.Hodge.castelnuovo_severi
V9Hodge.Card.HodgeOpen -> ProofPhase.API.Hodge.HodgeConjecture
V9Hodge.Card.StandardHodgeOpen -> V9Hodge.Card.weilCard
V9Hodge.Card.card -> ProofPhase.API.Hodge.problem
V9Hodge.Card.card_curve -> ProofPhase.API.Hodge.CurveClassInput.holds
V9Hodge.Card.card_curve -> ProofPhase.API.Problem.holds
V9Hodge.Card.card_curve -> V9Hodge.Card.card
V9Hodge.Card.card_divisor -> ProofPhase.API.Hodge.DivisorInput.holds
V9Hodge.Card.card_divisor -> ProofPhase.API.Problem.holds
V9Hodge.Card.card_divisor -> V9Hodge.Card.card
V9Hodge.Card.concl_of_open -> ProofPhase.API.Problem.holds
V9Hodge.Card.concl_of_open -> V9Hodge.Card.card
V9Hodge.Card.curve_weil_bound -> ProofPhase.API.Hodge.curve_open
V9Hodge.Card.weilCard -> ProofPhase.API.Hodge.weilCard
V9Hodge.Card.weil_concl_of_open -> ProofPhase.API.Problem.holds
V9Hodge.Card.weil_concl_of_open -> V9Hodge.Card.weilCard
V9Hodge.FaithfulPos.hH -> ProofPhase.API.Hodge.Input
V9Hodge.FaithfulPos.hH -> ProofPhase.Hodge.PolHS
V9Hodge.FaithfulPos.hH -> V9Hodge.FaithfulPos
V9Hodge.FaithfulPos.hQ -> ProofPhase.API.Hodge.Input
V9Hodge.FaithfulPos.hQ -> ProofPhase.Hodge.PolHS
V9Hodge.FaithfulPos.hQ -> V9Hodge.FaithfulPos
V9Hodge.FaithfulPos.hι -> ProofPhase.API.Hodge.Input
V9Hodge.FaithfulPos.hι -> V9Hodge.FaithfulPos
V9Hodge.FaithfulPos.symm -> ProofPhase.API.Hodge.Input
V9Hodge.FaithfulPos.symm -> V9Hodge.FaithfulPos
V9Hodge.HodgeInclusion -> ProofPhase.API.Hodge.Input
V9Hodge.alg_cs -> ProofPhase.API.Hodge.PosInput.alg_cs
V9Hodge.alg_pos -> ProofPhase.API.Hodge.PosInput.alg_pos
V9Hodge.concl_iff_open -> ProofPhase.API.Hodge.Input.alg_le
V9Hodge.concl_iff_open -> V9Hodge.HodgeInclusion
V9Hodge.curve_case -> ProofPhase.API.Hodge.CurveClassInput.holds
V9Hodge.divisor_case -> ProofPhase.API.Hodge.DivisorInput.holds
V9Hodge.faithful_alg_pos -> ProofPhase.API.Hodge.PosInput.alg_pos
V9Hodge.faithful_alg_pos -> ProofPhase.API.Hodge.hr_of_polHS
V9Hodge.faithful_alg_pos -> V9Hodge.FaithfulPos.hH
V9Hodge.faithful_alg_pos -> V9Hodge.FaithfulPos.hQ
V9Hodge.faithful_alg_pos -> V9Hodge.FaithfulPos.hι
V9Hodge.faithful_alg_pos -> V9Hodge.FaithfulPos.symm
V9Hodge.hodgeInclusion_eq_conjecture -> ProofPhase.API.Hodge.HodgeConjecture
V9Hodge.hodgeInclusion_eq_conjecture -> V9Hodge.HodgeInclusion
V9Hodge.integral_false -> ProofPhase.API.Hodge.integral_fails
V9Hodge.vacuousInput -> ProofPhase.API.External
V9Hodge.vacuousInput -> ProofPhase.API.Hodge.Input
V9Hodge.vacuous_concl -> ProofPhase.API.Problem.holds
V9Hodge.vacuous_concl -> V9Hodge.vacuous_open
V9Hodge.vacuous_open -> ProofPhase.API.Hodge.problem
V9Hodge.vacuous_open -> V9Hodge.vacuousInput
```

## Redundant direct edges starting in V9Hodge

| from | to | implied via |
|---|---|---|
| `V9Hodge.Card.HodgeOpen` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.HodgeConjecture` |
| `V9Hodge.Card.StandardHodgeOpen` | `ProofPhase.API.Problem` | `V9Hodge.Card.weilCard` |
| `V9Hodge.Card.card` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.problem` |
| `V9Hodge.Card.card_curve` | `ProofPhase.API.External` | `ProofPhase.API.Hodge.CurveClassInput.alg_le` |
| `V9Hodge.Card.card_curve` | `ProofPhase.API.Hodge.CurveClassInput` | `ProofPhase.API.Hodge.CurveClassInput.alg_le` |
| `V9Hodge.Card.card_curve` | `ProofPhase.API.Hodge.CurveClassInput.alg_le` | `ProofPhase.API.Hodge.CurveClassInput.holds` |
| `V9Hodge.Card.card_curve` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.CurveClassInput.holds` |
| `V9Hodge.Card.card_curve` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.CurveClassInput.holds` |
| `V9Hodge.Card.card_divisor` | `ProofPhase.API.External` | `ProofPhase.API.Hodge.DivisorInput.div_hodge` |
| `V9Hodge.Card.card_divisor` | `ProofPhase.API.Hodge.DivisorInput` | `ProofPhase.API.Hodge.DivisorInput.div_hodge` |
| `V9Hodge.Card.card_divisor` | `ProofPhase.API.Hodge.DivisorInput.div_hodge` | `ProofPhase.API.Hodge.DivisorInput.holds` |
| `V9Hodge.Card.card_divisor` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.DivisorInput.holds` |
| `V9Hodge.Card.card_divisor` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.DivisorInput.holds` |
| `V9Hodge.Card.concl_of_open` | `ProofPhase.API.Hodge.HodgeConjecture` | `V9Hodge.Card.card` |
| `V9Hodge.Card.concl_of_open` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.HodgeConjecture` |
| `V9Hodge.Card.concl_of_open` | `ProofPhase.API.Problem` | `ProofPhase.API.Problem.holds` |
| `V9Hodge.Card.curve_weil_bound` | `ProofPhase.API.External` | `ProofPhase.API.Hodge.curveCard` |
| `V9Hodge.Card.curve_weil_bound` | `ProofPhase.API.Hodge.CurveInput` | `ProofPhase.API.Hodge.curveCard` |
| `V9Hodge.Card.curve_weil_bound` | `ProofPhase.API.Hodge.curveCard` | `ProofPhase.API.Hodge.curve_open` |
| `V9Hodge.Card.curve_weil_bound` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.curveCard` |
| `V9Hodge.Card.weilCard` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.weilCard` |
| `V9Hodge.Card.weil_concl_of_open` | `ProofPhase.API.Hodge.StandardHodge` | `V9Hodge.Card.weilCard` |
| `V9Hodge.Card.weil_concl_of_open` | `ProofPhase.API.Problem` | `ProofPhase.API.Problem.holds` |
| `V9Hodge.alg_cs` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.PosInput.alg_cs` |
| `V9Hodge.alg_cs` | `ProofPhase.API.Hodge.PosInput` | `ProofPhase.API.Hodge.PosInput.alg_cs` |
| `V9Hodge.alg_pos` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.PosInput.alg_pos` |
| `V9Hodge.alg_pos` | `ProofPhase.API.Hodge.PosInput` | `ProofPhase.API.Hodge.PosInput.alg_pos` |
| `V9Hodge.concl_iff_open` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.Input.alg_le` |
| `V9Hodge.curve_case` | `ProofPhase.API.External` | `ProofPhase.API.Hodge.CurveClassInput.alg_le` |
| `V9Hodge.curve_case` | `ProofPhase.API.Hodge.CurveClassInput` | `ProofPhase.API.Hodge.CurveClassInput.alg_le` |
| `V9Hodge.curve_case` | `ProofPhase.API.Hodge.CurveClassInput.alg_le` | `ProofPhase.API.Hodge.CurveClassInput.holds` |
| `V9Hodge.curve_case` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.CurveClassInput.holds` |
| `V9Hodge.curve_case` | `ProofPhase.API.Hodge.problem` | `ProofPhase.API.Hodge.CurveClassInput.holds` |
| `V9Hodge.curve_case` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.CurveClassInput.holds` |
| `V9Hodge.divisor_case` | `ProofPhase.API.External` | `ProofPhase.API.Hodge.DivisorInput.div_hodge` |
| `V9Hodge.divisor_case` | `ProofPhase.API.Hodge.DivisorInput` | `ProofPhase.API.Hodge.DivisorInput.div_hodge` |
| `V9Hodge.divisor_case` | `ProofPhase.API.Hodge.DivisorInput.div_hodge` | `ProofPhase.API.Hodge.DivisorInput.holds` |
| `V9Hodge.divisor_case` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.DivisorInput.holds` |
| `V9Hodge.divisor_case` | `ProofPhase.API.Hodge.problem` | `ProofPhase.API.Hodge.DivisorInput.holds` |
| `V9Hodge.divisor_case` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.DivisorInput.holds` |
| `V9Hodge.faithful_alg_pos` | `ProofPhase.API.External` | `ProofPhase.API.Hodge.PosInput.alg_pos` |
| `V9Hodge.faithful_alg_pos` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.PosInput.alg_pos` |
| `V9Hodge.faithful_alg_pos` | `ProofPhase.API.Hodge.PosInput` | `ProofPhase.API.Hodge.PosInput.alg_pos` |
| `V9Hodge.faithful_alg_pos` | `ProofPhase.Hodge.PolHS` | `ProofPhase.API.Hodge.hr_of_polHS` |
| `V9Hodge.faithful_alg_pos` | `V9Hodge.FaithfulPos` | `V9Hodge.FaithfulPos.hH` |
| `V9Hodge.hodgeInclusion_eq_conjecture` | `ProofPhase.API.Hodge.Input` | `ProofPhase.API.Hodge.HodgeConjecture` |
| `V9Hodge.integral_false` | `ProofPhase.API.External` | `ProofPhase.API.Hodge.integral_fails` |
| `V9Hodge.integral_false` | `ProofPhase.API.Hodge.IntegralHodge` | `ProofPhase.API.Hodge.integral_fails` |
| `V9Hodge.integral_false` | `ProofPhase.API.Hodge.IntegralInput` | `ProofPhase.API.Hodge.IntegralHodge` |
| `V9Hodge.vacuous_concl` | `ProofPhase.API.Hodge.problem` | `V9Hodge.vacuous_open` |
| `V9Hodge.vacuous_concl` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.problem` |
| `V9Hodge.vacuous_concl` | `V9Hodge.vacuousInput` | `V9Hodge.vacuous_open` |
| `V9Hodge.vacuous_open` | `ProofPhase.API.Problem` | `ProofPhase.API.Hodge.problem` |

All 89 redundant edges (including the copied D6 modules): `dag/layer-redundant.tsv`.
