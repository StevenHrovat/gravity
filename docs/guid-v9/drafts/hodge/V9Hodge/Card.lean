/-
GUID v9 / Hodge, step 3: the v9 card, with the open step named exactly, the known cases filled,
and the shared-positivity (GRH) column.
Released under Apache 2.0.
-/
import V9Hodge.Relations

noncomputable section

namespace V9Hodge.Card

open ProofPhase.API ProofPhase.API.Hodge ProofPhase.Hodge V9Hodge

/-- **The v9 Hodge card** is D6's `problem` (copied, unchanged): input = a (free) rational
cohomology space with its Hodge and algebraic classes; open step = `HodgeConjecture` (`hodge ≤ alg`);
conclusion = `hodge = alg`. The card is honest as a *shape*; its input is not tied to geometry
(`Relations.vacuousInput`). -/
abbrev card : Problem := problem

/-- **The open step, named exactly**: the Hodge conjecture `i.hodge ≤ i.alg`. Genuinely **open** for
codimension `p ≥ 2`; a theorem for `p = 1` (divisors) and `p = n - 1` (curves), and so for every
variety of dimension `≤ 3`. -/
abbrev HodgeOpen (i : Input) : Prop := HodgeConjecture i

/-- The card read for a divisor input: the open step is filled, so the conclusion holds (`p = 1`). -/
theorem card_divisor (D : DivisorInput) : card.Concl D.toInput := card.holds _ D.holds

/-- The card read for a curve input: the open step is filled by transfer from divisors. -/
theorem card_curve (C : CurveClassInput) : card.Concl C.toInput := card.holds _ C.holds

/-- **The card from the open step as an explicit hypothesis.** This is the only way the Hodge
conjecture enters the development: as a hypothesis, never an axiom (see `depmap.log`, where
`HodgeConjecture` shows up under `hypsOn` and never in `restsOn`). -/
theorem concl_of_open (i : Input) (h : HodgeConjecture i) : card.Concl i := card.holds i h

/-! ## The shared positivity: the GRH column (same shape, open step located)

Over a finite field the *same* positivity (Grothendieck's Hodge standard conjecture) would put the
Frobenius eigenvalues on the circle `|μ|^2 = q^w`; for a curve the open step is the Hodge index
theorem on `C × C`, which is classical, so there the bound (Weil) is unconditional. These belong to
the GRH column; they sit here because they reuse `hodge`'s positivity. -/

/-- **The Weil / Riemann-hypothesis-over-`F_q` card**: the Hodge standard conjecture over `F_q`
(`StandardHodge`, open) gives `|μ|^2 = q^w` for every Frobenius eigenvalue. -/
abbrev weilCard : Problem := ProofPhase.API.Hodge.weilCard

/-- The open step of the Weil card, named: the Hodge standard conjecture over `F_q`. **Open** in
general (Grothendieck 1969); a theorem for surfaces. -/
abbrev StandardHodgeOpen (i : weilCard.Input) : Prop := weilCard.Open i

/-- The Weil conclusion (`|μ|^2 = q^w`) from its open step `StandardHodge` as an explicit hypothesis. -/
theorem weil_concl_of_open (i : weilCard.Input) (h : StandardHodge i) : weilCard.Concl i :=
  weilCard.holds i h

/-- **Curves over `F_q` are unconditional**: the Hodge index theorem on `C × C` (classical,
`External`) fills the open step, and Weil's bound `|N - (q+1)| ≤ 2 g √q` follows. -/
theorem curve_weil_bound (i : CurveInput)
    (hit : External "Hodge index theorem on a surface: the intersection form has one positive direction"
      (sigPos (LinearMap.BilinMap.toQuadraticMap i.B) ≤ 1)) :
    curveCard.Concl i := (curve_open i hit).2

end V9Hodge.Card
