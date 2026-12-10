/-
GUID v9 / Yang-Mills, part 1: the two named hypotheses and how they relate.
Released under Apache 2.0 (as the D6 sources it builds on).
-/
import ProofPhase.Unified.ElectricSUNRunning

/-!
# `HandoverSide` and `HandoverSideRunning`: every relation that holds without a model

D6 (claim X.57) proves one direction: the all-outsides side implies the running side
(`handoverSideRunning_of_handoverSide`). Here the picture is completed, still with no model of the measure:

* `handoverSideRunning_univ_iff`: on the full running set the two are the same statement.
* `handoverSide_iff_forall_running`: `HandoverSide` is exactly "`HandoverSideRunning` for every running set".
* `handoverSideRunning_anti`: the running side is antitone in the running set (fewer outsides, weaker statement).
* `handoverSideRunning_empty`: on the empty running set it holds for every kernel (so the running form says nothing until
  the running set is fixed by the measure; the remnant bound is where that choice pays).
* `handoverSide_mono_factor`, `handoverSide_cutoff_restrict`: monotone in the factor and closed under passing to a
  sub-family of cutoffs.

The converse "running implies all" fails in general; the explicit counter-instance is in `V9YM/Toy.lean`
(`frozen_separates`).
-/

open ProofPhase.Unified

noncomputable section

namespace V9YM

variable {N : ℕ} [NeZero N] {ι : Type*} {Xf : ι → Type*} [∀ i, AddAction (ZMod N) (Xf i)]

/-- On the full running set, the running side is the all-outsides side. -/
theorem handoverSideRunning_univ_iff (Kh : ∀ i, Xf i → Xf i → ℝ) :
    HandoverSideRunning N Kh (fun _ => Set.univ) ↔ HandoverSide N Kh := by
  constructor
  · intro h i e he x y
    exact h i e he x y (Set.mem_univ _)
  · intro h i e he x y _
    exact h i e he x y

/-- `HandoverSide` is exactly the running side for every choice of running sets. -/
theorem handoverSide_iff_forall_running (Kh : ∀ i, Xf i → Xf i → ℝ) :
    HandoverSide N Kh ↔ ∀ R : ∀ i, Set (Xf i × Xf i), HandoverSideRunning N Kh R := by
  constructor
  · intro h R i e he x y _
    exact h i e he x y
  · intro h
    exact (handoverSideRunning_univ_iff Kh).1 (h _)

/-- The running side is antitone in the running set. -/
theorem handoverSideRunning_anti {Kh : ∀ i, Xf i → Xf i → ℝ} {R R' : ∀ i, Set (Xf i × Xf i)}
    (hRR : ∀ i, R' i ⊆ R i) (h : HandoverSideRunning N Kh R) : HandoverSideRunning N Kh R' :=
  fun i e he x y hxy => h i e he x y (hRR i hxy)

/-- On the empty running set the running side holds for every kernel. -/
theorem handoverSideRunning_empty (Kh : ∀ i, Xf i → Xf i → ℝ) :
    HandoverSideRunning N Kh (fun _ => ∅) :=
  fun _ _ _ _ _ hxy => absurd hxy (Set.notMem_empty _)

/-- The side at a smaller factor implies the side at `√2 − 1`. -/
theorem handoverSide_mono_factor {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y) {u : ℝ}
    (hu : u ≤ √2 - 1) (h : ∀ i (e : ZMod N), e ≠ 0 → twistCertN N (Kh i) e u) : HandoverSide N Kh :=
  fun i e he => twistCertN_mono (hK i) (h i e he) hu

/-- Passing to a sub-family of cutoffs keeps the side (e.g. the cutoffs below a given lattice spacing). -/
theorem handoverSide_cutoff_restrict {κ : Type*} (f : κ → ι) {Kh : ∀ i, Xf i → Xf i → ℝ}
    (h : HandoverSide N Kh) : HandoverSide N (Xf := fun j => Xf (f j)) (fun j => Kh (f j)) :=
  fun j e he => h (f j) e he

end V9YM
