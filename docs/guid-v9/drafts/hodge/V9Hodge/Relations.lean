/-
GUID v9 / Hodge, step 2: the card is a tautology; the free input certifies non-geometry (the
vacuity); what is genuinely provable; and the partial tie back to Deligne's definition.
Released under Apache 2.0.
-/
import V9Hodge.Statements

noncomputable section

namespace V9Hodge

open ProofPhase.API ProofPhase.API.Hodge ProofPhase.Hodge

/-! ## 1. The card is a tautology -/

/-- Given the `External` `alg ≤ hodge` (the cycle class is a Hodge class), the card's conclusion
`hodge = alg` is *equivalent* to its open step `hodge ≤ alg`. The card adds no mathematics: all the
content is in the slot. (This is the Hodge analogue of the GRH/BSD observation that the card restates
its conclusion.) -/
theorem concl_iff_open (i : Input) : i.hodge = i.alg ↔ HodgeInclusion i :=
  ⟨fun h => le_of_eq h, fun h => le_antisymm h i.alg_le⟩

/-! ## 2. Vacuity: the input is free, so the card certifies non-geometry

The `Input` structure takes a free `ℚ`-module `V` and two free submodules `hodge`, `alg`. Nothing
ties them to a variety's cohomology, its `(p,p)` classes, or its algebraic cycles (Mathlib has none
of that machinery). So the card accepts inputs with no geometric meaning and "confirms Hodge" for
them. This is the same failure mode as YM's free cost function (`YMOneBox`) and BSD's untied prime
counts (which "proved" a nonzero `L`-value for curve `37a1`). -/

/-- A fully non-geometric input: `V = ℚ`, `hodge = alg = ⊤`. It is a perfectly valid `Input`, yet it
is the cohomology of no variety. -/
def vacuousInput : Input where
  V := ℚ
  hodge := ⊤
  alg := ⊤
  alg_le := le_refl (⊤ : Submodule ℚ ℚ)

/-- The open step is trivially provable for it. -/
theorem vacuous_open : problem.Open vacuousInput := le_refl (⊤ : Submodule ℚ ℚ)

/-- **The vacuity**: the card "proves the Hodge conjecture" (`hodge = alg`) for an input with no
geometric content whatsoever. `problem.holds` is happy; the statement says nothing about any variety.
A reader who takes this as "Hodge verified" has been misled, exactly as with BSD's invented counts. -/
theorem vacuous_concl : problem.Concl vacuousInput := problem.holds vacuousInput vacuous_open

/-- A second witness: with `alg = ⊥` the open step would be `⊤ ≤ ⊥`, which is *false*, so the card
cannot be driven to a false conclusion — the open step is a real constraint. The vacuity is not that
the card is unsound; it is that **a true conclusion here carries no geometric information**, because
nothing forces the input to be a variety. -/
theorem open_step_is_a_real_constraint :
    ¬ ((⊤ : Submodule ℚ ℚ) ≤ (⊥ : Submodule ℚ ℚ)) := by
  intro h
  have : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := h (Submodule.mem_top)
  simp at this

/-! ## 3. What is genuinely provable (each rests on named `External` slots, never axioms) -/

/-- **Lefschetz (1,1)**: the open step holds for divisors (`p = 1`), from the exponential sequence and
the Hodge decomposition as `External` slots, the diagram chase proved in Lean. This is real content:
it reduces `p = 1` to two named classical facts. -/
theorem divisor_case (D : DivisorInput) : problem.Open D.toInput := D.holds

/-- **Hard Lefschetz** carries it to curves (degree `2n - 2`). -/
theorem curve_case (C : CurveClassInput) : problem.Open C.toInput := C.holds

/-- **The integral Hodge conjecture is false**: once there is a torsion class that is not algebraic
(Atiyah–Hirzebruch 1962, as an `External`), "every integral class whose rational image is Hodge is
algebraic" fails. So "describable" must mean *rational*. -/
theorem integral_false (i : IntegralInput)
    (ah : External "Atiyah-Hirzebruch 1962: a torsion class in H^4(X,Z) that is not algebraic"
      (∃ x : i.A, ∃ n : ℕ, 0 < n ∧ n • x = 0 ∧ x ∉ i.alg)) : ¬ IntegralHodge i :=
  integral_fails i ah

/-- **Positivity (Hodge standard conjecture in characteristic 0)**: the polarisation is positive
definite on algebraic classes. -/
theorem alg_pos (P : PosInput) {x : P.i.V} (hx : x ∈ P.i.alg) (h0 : x ≠ 0) : 0 < P.Q x x :=
  P.alg_pos hx h0

/-- **The encoder bound on algebraic classes** (Cauchy–Schwarz): `Q(x,y)^2 ≤ Q(x,x) Q(y,y)`. -/
theorem alg_cs (P : PosInput) {x y : P.i.V} (hx : x ∈ P.i.alg) (hy : y ∈ P.i.alg) :
    P.Q x y ^ 2 ≤ P.Q x x * P.Q y y := P.alg_cs hx hy

/-! ## 4. A partial fix for the vacuity: tie the describable side to Deligne's definition

The vacuity cannot be fixed in general (Mathlib has no cycle class map, so `alg` cannot be tied to
real subvarieties, nor `V` to a variety's cohomology). But the *describable* side can be pinned to
Deligne's circle definition of a Hodge class (a vector of charge `0` under the circle action of a
polarised Hodge structure). Doing so turns the Hodge–Riemann positivity from an `External` slot into
a **proved** fact. This is the Hodge analogue of BSD's fix (require the data to come from the actual
object); it is only partial here, and the paper says so. -/

/-- A describable-side-faithful positive input: the rational classes `i.hodge` are pinned, via an
injection `ι`, to the charge-`0` vectors of an actual polarised Hodge structure `P` (Deligne's
definition). The existence side `i.alg` and the space `i.V` stay free — that part Mathlib cannot
anchor. -/
structure FaithfulPos where
  i : Input
  Q : LinearMap.BilinForm ℚ i.V
  symm : ∀ x y, Q x y = Q y x
  VR : Type
  [acg : AddCommGroup VR]
  [mod : Module ℝ VR]
  P : PolHS VR
  ι : i.V →+ VR
  hι : Function.Injective ι
  hQ : ∀ x y, (Q x y : ℝ) = P.Q (ι x) (ι y)
  hH : ∀ x ∈ i.hodge, ι x ∈ P.hodge

attribute [instance] FaithfulPos.acg FaithfulPos.mod

/-- **The fix discharges the Hodge–Riemann `External`**: with the describable side tied to the circle
model, the positivity slot `hr` of `PosInput` is *proved* (via `PolHS.hodge_pos`, i.e. `hr_of_polHS`),
not assumed. -/
def FaithfulPos.toPosInput (F : FaithfulPos) : PosInput where
  i := F.i
  Q := F.Q
  symm := F.symm
  hr := hr_of_polHS F.i F.Q F.P F.ι F.hι F.hQ F.hH

/-- Under the fix, positivity on algebraic classes holds with **no** Hodge–Riemann `External` slot:
one classical input has been replaced by a Lean proof from the circle model. The open step
(`hodge ≤ alg`) stays open — the fix pins the *describable* side, not the conjecture. -/
theorem faithful_alg_pos (F : FaithfulPos) {x : F.i.V} (hx : x ∈ F.i.alg) (h0 : x ≠ 0) :
    0 < F.Q x x := F.toPosInput.alg_pos hx h0

end V9Hodge
