/-
GUID v9 / Poincare-SU(N), step 3: the rigidity one-box card in D6's form-layer shape, the G2 instance,
the SU(N) dichotomy, and the circularity of the one-box restatement, stated plainly. Released under Apache 2.0.
-/
import V9POINCARE.Rigidity
import V9POINCARE.Statements

/-!
# The rigidity one-box card, and why it decides nothing

**The card** (`problem`, in `ProofPhase.API.Problem` shape). Input: a rigidity datum `R` (a structure
set, the manifold among it, its self-equivalences). Open step: `R.Rigid`. Conclusion: the rigidity box is
DMP-complete. The proof is `box_complete_iff`. By the same `iff`, the open step and the conclusion are
**equivalent** (`card_open_iff_concl`): the restatement carries the whole claim and settles nothing —
exactly D6's own finding (0.24; II.4d).

**The circularity** (A.5t, A.5u, 0.24), stated as a result, not hidden:
* `sharing_implies_rigid` (in `Rigidity.lean`): the "one assumption" (the box shares the gate with a
  certified box) already *implies* rigidity.
* `card_sharing_iff_rigid`: taken against the rigidity box itself, the sharing assumption holds **iff**
  the manifold is rigid. So the assumption is at least as strong as the rigidity it concludes, and does
  not decide it.

**The G2 instance** (A.5p, A.5r, A.5u, A.5v). G2's topological structure set has two elements (A.5p,
paper), so G2 is the two-point datum with its normal invariant `η : E → ZMod 2`. The surgery input
(Kreck-Lueck Thm 1.1 with `|S^top(G2)| = 2`) is a named `External`: "G2 rigid iff `η` onto". G2's
*unconditional* rigidity (A.5r) is the genuine `OpenStep`.

**The SU(N) dichotomy** (A.3j, A.3k, A.5i). From the external structure-set computations, SU(N) is rigid
for `N ≤ 3` and not rigid for even `N ≥ 4`; odd `N ≥ 5` is the remaining `OpenStep` (the surgery
obstruction in `L = ℤ`). Sp(2) = Spin(5) is strongly rigid (A.5j, external).

**Vacuity / free-parameter checks.** (a) The rigidity box is *not* self-marked: its marker is the claim
"rigid", not a reading of the gate, so `box_complete_iff` has content (`selfMarked_complete` is the
vacuous case avoided; `exists_not_rigid` shows a non-complete datum exists). (b) The surgery `External`'s
conclusion `Rigid` is an abstract `Prop` parameter: it is tied to the actual topology of G2 / SU(N) only
through the `External` source string, not by a Mathlib definition of a structure set (Mathlib has none).
This is the honest real-vs-stated gap, the analogue of the "untied data" found in the other v9 cards; it
is reported, not papered over. The two-point content `twoPoint_rigid_iff` is free of this gap: it is a
plain Mathlib theorem about `ZMod 2`.
-/

noncomputable section

namespace V9POINCARE.Card

open ProofPhase.API
open V9POINCARE

/-! ## The card -/

/-- **The rigidity problem card.** Open step = the manifold is rigid; conclusion = its box is
DMP-complete; the proof is the one-box restatement `box_complete_iff`. -/
def problem : Problem where
  name := "Topological rigidity of a closed simply connected manifold, as a one-box test"
  Input := RigidityData.{0, 0}
  Open R := R.Rigid
  Concl R := R.box.DMPComplete (0 : ℕ)
  sources := ["Kreck-Lueck arXiv:math/0509238 Thm 1.1 (surgery criterion for Borel/rigid manifolds)",
    "IM arsenal/Arsenal/Rigidity.lean (commit 6b37eb2); D6 0.24, II.4d"]
  proved R h := R.box_complete_iff.2 h

/-- **The restatement decides nothing**: the card's open step is *equivalent* to its conclusion, so it
moves the whole claim into one step and settles none of it (D6 0.24). -/
theorem card_open_iff_concl (R : RigidityData.{0, 0}) : problem.Open R ↔ problem.Concl R :=
  R.box_complete_iff.symm

/-- **The circularity, exact (D6 A.5u, 0.24).** Against the rigidity box itself, the "one assumption"
(the shared gate) holds **iff** the manifold is rigid. Assuming it is assuming the conclusion. -/
theorem card_sharing_iff_rigid (R : RigidityData.{0, 0}) (hB : R.box.DMPComplete (0 : ℕ)) :
    Box.SharedGate R.box (0 : ℕ) (fun _ : Unit => R.box) (fun _ => (0 : ℕ)) ↔ R.Rigid :=
  R.sharing_iff_rigid_selfBox hB

/-! ## The G2 instance (A.5p, A.5r, A.5u, A.5v) -/

/-- The G2 rigidity datum: two presentations (A.5p: `|S^top(G2)| = 2`), the self-equivalences acting
through their normal invariant `η : E → ZMod 2`. -/
abbrev g2Data (E : Type) (η : E → ZMod 2) : RigidityData.{0, 0} := twoPoint E η

/-- The surgery input, named: G2 is rigid exactly when the normal invariant of its self-equivalences is
onto `ZMod 2` (Kreck-Lueck Thm 1.1 with the two-element structure set of A.5p). Surgery theory is not in
Mathlib, so this is an `External` slot; `G2Rigid` is an abstract `Prop` (see the vacuity note above). -/
abbrev G2Surgery (E : Type) (η : E → ZMod 2) (G2Rigid : Prop) : Prop :=
  External "Kreck-Lueck Thm 1.1 with |S^top(G2)| = 2 (A.5p): G2 rigid iff the normal invariant of its self-equivalences is onto Z/2"
    (G2Rigid ↔ Function.Surjective η)

/-- **G2 is rigid exactly when its box is DMP-complete** (from the surgery input). -/
theorem g2_rigid_iff_complete {E : Type} (η : E → ZMod 2) {G2Rigid : Prop} (hsurg : G2Surgery E η G2Rigid) :
    G2Rigid ↔ (g2Data E η).box.DMPComplete (0 : ℕ) := by
  rw [RigidityData.box_complete_iff, twoPoint_rigid_iff]
  exact hsurg

/-- **G2 rigid from the one assumption.** If the G2 box shares the gate with a certified box, G2 is
rigid. The DMP corollary is the next layer's named `OpenStep`, never an axiom. -/
theorem g2_rigid_of_one_assumption {E : Type} (η : E → ZMod 2) {G2Rigid : Prop} (hsurg : G2Surgery E η G2Rigid)
    (B : Box.{0}) {x₀ : B.X} (hB : B.DMPComplete x₀)
    (hX64 : OpenStep "X.64: the one assumption; the G2 box shares the gate across scales"
      (Box.SharedGate B x₀ (fun _ : Unit => (g2Data E η).box) (fun _ => (0 : ℕ)))) :
    G2Rigid :=
  hsurg.2 ((twoPoint_rigid_iff E η).1 ((g2Data E η).rigid_of_shared B hB hX64))

/-- **Falsifiable at G2**: if G2 is not rigid, its box shares the gate with no certified box. -/
theorem g2_not_shared_of_not_rigid {E : Type} (η : E → ZMod 2) {G2Rigid : Prop} (hsurg : G2Surgery E η G2Rigid)
    (B : Box.{0}) {x₀ : B.X} (hB : B.DMPComplete x₀) (h : ¬ G2Rigid) :
    ¬ Box.SharedGate B x₀ (fun _ : Unit => (g2Data E η).box) (fun _ => (0 : ℕ)) :=
  fun hs => h (g2_rigid_of_one_assumption η hsurg B hB hs)

/-- **G2's unconditional rigidity (A.5r) is the genuine open step.** It is `OpenStep`-labelled and never
discharged here: the surgery `External` only *identifies* it with `η` being onto; whether `η` is onto is
the open topological computation. -/
abbrev G2Rigidity (E : Type) (η : E → ZMod 2) : Prop :=
  OpenStep "A.5r: G2 is rigid (whether the normal invariant of its self-equivalences is onto Z/2) -- open"
    (Function.Surjective η)

theorem g2_rigid_of_openStep {E : Type} (η : E → ZMod 2) {G2Rigid : Prop} (hsurg : G2Surgery E η G2Rigid)
    (h : G2Rigidity E η) : G2Rigid :=
  hsurg.2 h

/-! ## The SU(N) dichotomy (A.3j, A.3k, A.5i) -/

/-- The external structure-set input for `N ≤ 3`: SU(N) is rigid (Wang 1810.08478 Cor 1.2 for N = 3;
S³ = SU(2) and TOP = DIFF in dim 3 for N = 2; the point for N = 1). -/
abbrev SUNRigidLe3 (suN : ℕ → RigidityData.{0, 0}) : Prop :=
  External "Wang 1810.08478 Cor 1.2 (N=3); Perelman + TOP=DIFF dim 3 (N=2) (A.3j)"
    (∀ N, N ≤ 3 → (suN N).Rigid)

/-- The external surgery input for even `N ≥ 4`: SU(N) is not rigid (H^8(SU(N);ℚ) ≠ 0 below the top
degree gives homotopy-equivalent manifolds with `p₂ ≠ 0`, A.3j). -/
abbrev SUNNotRigidEvenGe4 (suN : ℕ → RigidityData.{0, 0}) : Prop :=
  External "surgery computation from H^8(SU(N);Q) != 0, p_2 != 0 (A.3j); even N >= 4"
    (∀ N, 4 ≤ N → Even N → ¬ (suN N).Rigid)

/-- The remaining open step: the surgery obstruction in `L = ℤ` for **odd** `N ≥ 5` (A.3j, A.3k). Whether
SU(N) is rigid there is genuinely open. -/
abbrev SUNOddGe5Open (suN : ℕ → RigidityData.{0, 0}) : Prop :=
  OpenStep "A.3j/A.3k: the surgery obstruction in L = Z for odd N >= 5 -- open"
    (∀ N, 5 ≤ N → Odd N → (suN N).Rigid)

/-- **The dichotomy, assembled.** From the two external inputs: SU(N) is rigid for `N ≤ 3`, and for
even `N ≥ 4` it is not. (Odd `N ≥ 5` is the `OpenStep` above; nothing here decides it.) -/
theorem suN_dichotomy (suN : ℕ → RigidityData.{0, 0})
    (hle3 : SUNRigidLe3 suN) (heven : SUNNotRigidEvenGe4 suN) :
    (∀ N, N ≤ 3 → (suN N).Rigid) ∧ (∀ N, 4 ≤ N → Even N → ¬ (suN N).Rigid) :=
  ⟨hle3, heven⟩

/-! ## Sp(2) = Spin(5): strongly rigid (A.5j, external) -/

/-- Sp(2) = Spin(5) is strongly rigid: its topological structure set is a point, so every self-equivalence
is (trivially) onto it. Stated as an `External` (a paper-level surgery computation; `Θ_10 = Z/6` for the
smooth refinement, Kervaire-Milnor). Here the datum has a one-element structure set. -/
abbrev Sp2StronglyRigid (R : RigidityData.{0, 0}) : Prop :=
  External "A.5j: Sp(2) = Spin(5), |S^top| = 1 (surgery; Kervaire invariant onto L_10, L_11 = 0)"
    (Subsingleton R.P)

/-- A one-element structure set is rigid for free (strongly rigid implies rigid). -/
theorem rigid_of_subsingleton {R : RigidityData.{0, 0}} [Nonempty R.E] (h : Subsingleton R.P) :
    R.Rigid :=
  fun _p => ⟨Classical.arbitrary R.E, Subsingleton.elim _ _⟩

theorem sp2_rigid (R : RigidityData.{0, 0}) [Nonempty R.E] (h : Sp2StronglyRigid R) : R.Rigid :=
  rigid_of_subsingleton h

end V9POINCARE.Card
