/-
GUID v9 / Poincare-SU(N), step 1: the rigidity one-box machinery, adapted from IM
(`arsenal/Arsenal/Rotation.lean`, `arsenal/Arsenal/Rigidity.lean`, commit 6b37eb2, 2026-11-26)
and D6's `ProofPhase/ETM/G2Rigidity.lean` (gravity d0593d0). Not imported: re-proved here in one
namespace, so the whole paper rests on Mathlib and the three standard axioms only. Released under Apache 2.0.

Nothing in this file is about the 3-manifold Poincare conjecture: that is Perelman's theorem, stated
(not reproved) as the external anchor in `Statements.lean`. This file is topological *rigidity*
(surgery theory): the structure set of a closed simply connected manifold, and whether its
self-equivalences act transitively on it (the Kreck-Lueck criterion, arXiv math/0509238, Thm 1.1).
-/
import Mathlib
import ProofPhase.API

/-!
# Rigidity as a one-box test (adapted from IM `Arsenal.Rotation.Rigidity`)

A closed simply connected manifold has finitely many *presentations* (its topological structure set
`S^top`, the manifold itself among them), and its self-homotopy-equivalences act on them. It is **rigid**
(Kreck-Lueck "Borel") when the action is transitive: every presentation is the manifold itself seen
through a self-equivalence. "Strongly rigid" ("strongly Borel") is the stronger `|S^top| = 1`.

**The rigidity box** (`RigidityData.box`). One tick per presentation, cycled. The gate factor is `0`
when the presentation is reached from the manifold by a self-equivalence and `1` otherwise; the marker
is the system's own claim, `inside` ("rigid"). The marker is never read off the gate, so the test has
content (`selfMarked_complete` is the vacuous case it avoids).

**What is proved (Mathlib only, standard axioms):**
* `box_complete_iff`: the box is DMP-complete exactly when the manifold is rigid.
* `twoPoint_rigid_iff`: with two presentations and a normal invariant `η : E → ZMod 2`, rigid exactly
  when `η` is onto.
* `exists_not_rigid`: a datum that is not rigid exists, so the box is not vacuously complete.
* `rigid_of_shared` / `not_shared_of_not_rigid`: the one-assumption ("the gate is shared with a
  certified box") gives rigidity, and is falsified by a non-rigid manifold.

**The circularity** (stated, not hidden): see `sharing_implies_rigid` and `sharing_iff_rigid_selfBox`.
The sharing hypothesis is at least as strong as the rigidity it concludes; against the rigidity box
itself the two are equivalent. So the one assumption does not *decide* rigidity (D6 0.24).
-/

noncomputable section
open Classical

namespace V9POINCARE

universe u v w

open ProofPhase.API (OpenStep External)

/-! ## The box (adapted from `Arsenal.Rotation`) -/

/-- The marker a step produces: `inside`, or `outside`. -/
inductive Marker
  | inside
  | outside
  deriving DecidableEq

/-- A box: states, one step (the tick), a gate factor, a margin, and the marker produced at each state. -/
structure Box where
  /-- The states. -/
  X : Type u
  /-- The one step (the universal tick). -/
  step : X → X
  /-- The gate factor of the boundary the next step crosses. -/
  fac : X → ℝ
  /-- The gate margin. -/
  θ : ℝ
  /-- The marker the box produces at each state. -/
  mark : X → Marker

namespace Box

/-- The gate's own verdict: `inside` when the factor is within the margin, `outside` otherwise. -/
def gate (B : Box.{u}) (x : B.X) : Marker := if B.fac x ≤ B.θ then .inside else .outside

/-- The marker is correct at `x`: it agrees with the gate's verdict. -/
def Correct (B : Box.{u}) (x : B.X) : Prop := B.mark x = B.gate x

/-- DMP-complete from `x`: every tick from `x` gives the correct marker. -/
def DMPComplete (B : Box.{u}) (x : B.X) : Prop := ∀ n, B.Correct (B.step^[n] x)

/-- The one-box certificate: correct at the start, and one step keeps it correct, give completeness. -/
theorem onebox_certificate (B : Box.{u}) {x₀ : B.X} (h0 : B.Correct x₀)
    (hstep : ∀ x, B.Correct x → B.Correct (B.step x)) : B.DMPComplete x₀ := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih

/-! ### The scale certificate (the "shared gate" machinery) -/

/-- A reconstruction through the gate: a map of states keeping the step and the gate factor. -/
structure Hom (C : Box.{v}) (B : Box.{u}) where
  /-- The map of states. -/
  toFun : C.X → B.X
  step_comm : ∀ y, toFun (C.step y) = B.step (toFun y)
  fac_eq : ∀ y, B.fac (toFun y) = C.fac y

/-- The identity reconstruction. -/
def Hom.id (B : Box.{u}) : Hom B B := ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩

theorem Hom.iterate_comm {C : Box.{v}} {B : Box.{u}} (φ : Hom C B) (n : ℕ) (y : C.X) :
    φ.toFun (C.step^[n] y) = B.step^[n] (φ.toFun y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, φ.step_comm]

/-- The gate is shared across scales: every scale's box has the same margin and is rebuilt from the
one box through its gate, start to start, carrying the marker. -/
def SharedGate (B : Box.{u}) (x₀ : B.X) {ι : Type w} (C : ι → Box.{v}) (x : ∀ j, (C j).X) : Prop :=
  ∀ j, (C j).θ = B.θ ∧ ∃ φ : Hom (C j) B, φ.toFun (x j) = x₀ ∧ ∀ y, B.mark (φ.toFun y) = (C j).mark y

theorem correct_hom {B : Box.{u}} {C : Box.{v}} (φ : Hom C B) (hθ : C.θ = B.θ)
    (hmk : ∀ y, B.mark (φ.toFun y) = C.mark y) (y : C.X) : C.Correct y ↔ B.Correct (φ.toFun y) := by
  unfold Correct gate
  rw [hmk, φ.fac_eq, hθ]

theorem dmpComplete_hom {B : Box.{u}} {C : Box.{v}} (φ : Hom C B) (hθ : C.θ = B.θ)
    (hmk : ∀ y, B.mark (φ.toFun y) = C.mark y) {y : C.X} (h : B.DMPComplete (φ.toFun y)) :
    C.DMPComplete y :=
  fun n => (correct_hom φ hθ hmk _).2 (by rw [φ.iterate_comm]; exact h n)

/-- The scale certificate: a box certified at one scale is correct at every scale, *provided* the gate
is shared across scales. The sharing enters as a named `OpenStep` hypothesis, never an axiom. -/
theorem scale_certificate (B : Box.{u}) {x₀ : B.X} {ι : Type w} (C : ι → Box.{v}) (x : ∀ j, (C j).X)
    (hB : B.DMPComplete x₀)
    (hshared : OpenStep "the gate is shared across scales" (SharedGate B x₀ C x)) :
    ∀ j, (C j).DMPComplete (x j) := fun j => by
  obtain ⟨hθ, φ, hx, hmk⟩ := hshared j
  exact dmpComplete_hom φ hθ hmk (by rw [hx]; exact hB)

/-- The sharing is satisfiable: the one box shares its gate with itself. -/
theorem sharedGate_self (B : Box.{u}) (x₀ : B.X) (ι : Type w) :
    SharedGate B x₀ (fun _ : ι => B) (fun _ => x₀) :=
  fun _ => ⟨rfl, Hom.id B, rfl, fun _ => rfl⟩

/-! ### Vacuity check -/

/-- The self-marked box: marked by its own gate verdict (the marker read off the gate). -/
def selfMarked (X : Type u) (step : X → X) (fac : X → ℝ) (θ : ℝ) : Box.{u} :=
  ⟨X, step, fac, θ, fun x => if fac x ≤ θ then .inside else .outside⟩

/-- A marker read off the gate afterwards always passes: the test has content *only* when the marker is
the system's own claim, not a reading of the gate. This is the vacuity trap other v9 cards also check. -/
theorem selfMarked_complete (X : Type u) (step : X → X) (fac : X → ℝ) (θ : ℝ) (x : X) :
    (selfMarked X step fac θ).DMPComplete x := fun _ => rfl

end Box

/-! ## The rigidity datum (adapted from `Arsenal.Rotation.RigidityData`) -/

/-- A rigidity datum: the presentations (its structure set, finitely many), the manifold itself among
them, and the self-equivalences acting on them. -/
structure RigidityData where
  /-- The presentations (the topological structure set). -/
  P : Type u
  /-- There are finitely many. -/
  fin : Fintype P
  /-- The manifold itself. -/
  base : P
  /-- The self-equivalences. -/
  E : Type v
  /-- Their action on the presentations. -/
  act : E → P → P

namespace RigidityData

variable (R : RigidityData.{u, v})

instance : Fintype R.P := R.fin

/-- Rigid: every presentation is the manifold itself seen through a self-equivalence (the action is
transitive on the structure set; Kreck-Lueck "Borel"). -/
def Rigid : Prop := ∀ p : R.P, ∃ g : R.E, R.act g R.base = p

/-- The presentations in a fixed order, cycled. -/
def enum (n : ℕ) : R.P :=
  (Fintype.equivFin R.P).symm ⟨n % Fintype.card R.P, Nat.mod_lt _ (Fintype.card_pos_iff.2 ⟨R.base⟩)⟩

theorem enum_surjective : Function.Surjective R.enum := by
  intro p
  refine ⟨(Fintype.equivFin R.P p : ℕ), ?_⟩
  unfold enum
  have h : ((Fintype.equivFin R.P p : ℕ) % Fintype.card R.P) = (Fintype.equivFin R.P p : ℕ) :=
    Nat.mod_eq_of_lt (Fintype.equivFin R.P p).isLt
  simp only [h, Fin.eta, Equiv.symm_apply_apply]

/-- The rigidity box: one tick per presentation; gate factor `0` when the presentation is reached from
the manifold by a self-equivalence, `1` otherwise; marker the claim "rigid" (`inside`). -/
def box : Box.{0} where
  X := ℕ
  step := Nat.succ
  fac := fun n => if ∃ g : R.E, R.act g R.base = R.enum n then 0 else 1
  θ := 1 / 2
  mark := fun _ => .inside

theorem box_correct_iff (n : ℕ) : R.box.Correct n ↔ ∃ g : R.E, R.act g R.base = R.enum n := by
  unfold Box.Correct Box.gate
  by_cases h : ∃ g : R.E, R.act g R.base = R.enum n
  · have h0 : R.box.fac n ≤ R.box.θ := by
      show (if ∃ g : R.E, R.act g R.base = R.enum n then (0 : ℝ) else 1) ≤ 1 / 2
      rw [ite_eq_left h]; norm_num
    rw [ite_eq_left h0]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · have h1 : ¬ R.box.fac n ≤ R.box.θ := by
      show ¬ (if ∃ g : R.E, R.act g R.base = R.enum n then (0 : ℝ) else 1) ≤ 1 / 2
      rw [ite_eq_right h]; norm_num
    rw [ite_eq_right h1]
    exact ⟨fun e => absurd e (fun e' => Marker.noConfusion e'), fun e => absurd e h⟩

theorem box_iterate (n : ℕ) : R.box.step^[n] (0 : ℕ) = n := by
  show Nat.succ^[n] 0 = n
  rw [Nat.succ_iterate, zero_add]

/-- The box carries exactly the rigidity question: DMP-complete from the start exactly when the manifold
is rigid. By construction, both directions; the restatement proves nothing by itself. -/
theorem box_complete_iff : R.box.DMPComplete (0 : ℕ) ↔ R.Rigid := by
  unfold Box.DMPComplete
  constructor
  · intro h p
    obtain ⟨n, rfl⟩ := R.enum_surjective p
    have := h n
    rw [R.box_iterate] at this
    exact (R.box_correct_iff n).1 this
  · intro h n
    rw [R.box_iterate]
    exact (R.box_correct_iff n).2 (h _)

/-- Rigid from the shared gate. If the rigidity box shares the gate with a certified box, the manifold
is rigid. The sharing enters as a named `OpenStep` (X.64, "the one assumption"), never an axiom. -/
theorem rigid_of_shared (B : Box.{w}) {x₀ : B.X} (hB : B.DMPComplete x₀)
    (hshared : OpenStep "X.64: the one assumption; the gate is shared across scales"
      (Box.SharedGate B x₀ (fun _ : Unit => R.box) (fun _ => (0 : ℕ)))) : R.Rigid :=
  R.box_complete_iff.1 (Box.scale_certificate B (fun _ : Unit => R.box) (fun _ => (0 : ℕ)) hB hshared ())

/-- Falsifiable: a manifold that is not rigid refutes the sharing. -/
theorem not_shared_of_not_rigid (B : Box.{w}) {x₀ : B.X} (hB : B.DMPComplete x₀) (h : ¬ R.Rigid) :
    ¬ Box.SharedGate B x₀ (fun _ : Unit => R.box) (fun _ => (0 : ℕ)) :=
  fun hs => h (R.rigid_of_shared B hB hs)

/-! ### The circularity, stated plainly (D6 0.24)

The one assumption (the shared gate against a certified box) is **at least as strong as** the rigidity
it concludes, so it does not *decide* rigidity. -/

/-- **Circularity, one direction.** Given any certified box `B`, the sharing assumption already implies
rigidity (it is `rigid_of_shared`, restated as the claim that the assumption carries the conclusion). -/
theorem sharing_implies_rigid (B : Box.{w}) {x₀ : B.X} (hB : B.DMPComplete x₀)
    (hshared : Box.SharedGate B x₀ (fun _ : Unit => R.box) (fun _ => (0 : ℕ))) : R.Rigid :=
  R.rigid_of_shared B hB hshared

/-- **Circularity, made exact against the box itself.** Take the certified box to be the rigidity box.
Then the sharing assumption holds **iff** the manifold is rigid: the assumption is logically equivalent
to the conclusion, so assuming it is assuming the result. (`←`: `sharedGate_self`; `→`: the box is
certified exactly when rigid, `box_complete_iff`, and then the sharing gives rigidity.) -/
theorem sharing_iff_rigid_selfBox (hB : R.box.DMPComplete (0 : ℕ)) :
    Box.SharedGate R.box (0 : ℕ) (fun _ : Unit => R.box) (fun _ => (0 : ℕ)) ↔ R.Rigid :=
  ⟨fun hs => R.sharing_implies_rigid R.box hB hs,
   fun _ => Box.sharedGate_self R.box (0 : ℕ) Unit⟩

end RigidityData

/-! ## Two presentations and a normal invariant (the G2 shape, A.5p) -/

/-- Two presentations: the manifold (`0`) and one other (`1`), with the self-equivalences acting through
a map `η` to `ZMod 2` by translation: the shape of a normal invariant in `Z/2`. -/
def twoPoint (E : Type v) (η : E → ZMod 2) : RigidityData.{0, v} :=
  ⟨ZMod 2, inferInstance, 0, E, fun g p => η g + p⟩

/-- Two presentations: rigid exactly when the normal invariant is onto. -/
theorem twoPoint_rigid_iff (E : Type v) (η : E → ZMod 2) :
    (twoPoint E η).Rigid ↔ Function.Surjective η := by
  constructor
  · intro h p
    obtain ⟨g, hg⟩ := h p
    exact ⟨g, by simpa [twoPoint] using hg⟩
  · intro h p
    obtain ⟨g, hg⟩ := h p
    exact ⟨g, by simpa [twoPoint] using hg⟩

/-- The test has content: a datum that is not rigid exists (two presentations, one self-equivalence
acting trivially). -/
theorem exists_not_rigid : ∃ R : RigidityData.{0, 0}, ¬ R.Rigid := by
  refine ⟨twoPoint Unit (fun _ => 0), fun h => ?_⟩
  obtain ⟨_, hg⟩ := (twoPoint_rigid_iff Unit (fun _ => (0 : ZMod 2))).1 h 1
  exact (show (0 : ZMod 2) ≠ 1 by decide) hg

end V9POINCARE
