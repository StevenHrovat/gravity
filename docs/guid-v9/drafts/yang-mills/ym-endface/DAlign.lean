import Pipeline
import Running

open ProofPhase.Unified V9YM.EndFace V9YM.Pipeline V9YM.Running
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.DAlign

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)]

attribute [local instance] hAct

/-- **D6's `HandoverSideRunning` (ElectricSUNRunning.lean:388) at the running sets `runSet (2 m_i − 4 k_i)` is exactly
the window `4 γ_i (m_i − 2 k_i) ≤ log(1 + √2)`.** -/
theorem handoverSideRunning_runSet_iff (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) (k : ℕ → ℕ) (hk : ∀ i, 2 * k i ≤ m i) :
    @HandoverSideRunning 2 _ ℕ (fun i => HFace H (m i)) (fun i => hAct H (m i)) (KhFam H m γ E)
        (fun i => runSet H (2 * m i - 4 * k i)) ↔
      ∀ i, 4 * γ i * (m i - 2 * k i) ≤ Real.log (1 + √2) := by
  have hu0 : 0 ≤ √2 - 1 := by have := Real.one_lt_sqrt_two; linarith
  have hone : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
  unfold HandoverSideRunning
  constructor
  · intro h i
    have := (running_window_iff_k H (hγ i) (E i) (hE i) (hk i) hu0 sqrt_sub_one_lt).1 (h i 1 one_ne_zero)
    rwa [theta_sqrt] at this
  · intro h i e he
    rw [hone e he]
    refine (running_window_iff_k H (hγ i) (E i) (hE i) (hk i) hu0 sqrt_sub_one_lt).2 ?_
    rw [theta_sqrt]; exact h i

end V9YM.DAlign

#print axioms V9YM.DAlign.handoverSideRunning_runSet_iff
