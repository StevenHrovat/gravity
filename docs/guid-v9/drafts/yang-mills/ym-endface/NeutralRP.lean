import Mathlib

/-!
# NeutralDobrushin, round 10: what it would buy, and what reflection positivity (positive spectrum) gives

Everything here is finite and abstract (no repo import).  Nothing about the Wilson measure is proved.

* `osc_iter`: **the implication direction.**  If the (normalised) neutral slab kernel `P` is a Markov kernel with
  Dobrushin coefficient `≤ c`, then the oscillation of every neutral observable contracts by `c` per application,
  hence `c^k` after `k` slabs.  So `NeutralDobrushin` (c ≤ 1-ε) *would* give geometric neutral cluster decay.
* `logconvex`, `ratio_mono`: **what a positive spectrum (reflection positivity / PSD transfer matrix) gives.**
  Any correlator `C n = Σ w_i μ_i^n` with `w_i, μ_i ≥ 0` is log-convex, so `C(n+1)/C(n)` is nondecreasing: the
  effective decay rate is nonincreasing in `n`.  This bounds the gap from ABOVE (effective mass ≥ gap); it contains
  no lower bound.  A single mode `μ = 1` (zero gap) is allowed, and `C ≡ w` is log-convex.
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.NeutralRP

section Dob

variable {X : Type*} [Fintype X]

structure IsMarkov (P : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1

def applyP (P : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := ∑ z, P x z * f z

/-- Dobrushin coefficient of `P` is at most `c`:  `½ Σ_z |P x z − P y z| ≤ c` for all rows `x y`. -/
def DobLE (P : X → X → ℝ) (c : ℝ) : Prop := ∀ x y, (1 / 2) * ∑ z, |P x z - P y z| ≤ c

/-- Oscillation of `f` is at most `a`. -/
def Osc (f : X → ℝ) (a : ℝ) : Prop := ∀ x y, f x - f y ≤ a

theorem osc_step [Nonempty X] {P : X → X → ℝ} (hP : IsMarkov P) {c a : ℝ} (hc : DobLE P c) {f : X → ℝ}
    (hf : Osc f a) : Osc (applyP P f) (c * a) := by
  intro x y
  obtain ⟨zM, -, hM⟩ := exists_max_image (univ : Finset X) f univ_nonempty
  obtain ⟨zm, -, hm⟩ := exists_min_image (univ : Finset X) f univ_nonempty
  have ha : f zM - f zm ≤ a := hf zM zm
  have ha0 : 0 ≤ a := by linarith [hM zm (mem_univ _), hm zM (mem_univ _), hm zm (mem_univ _)]
  set t := (f zM + f zm) / 2 with ht
  have hdev : ∀ z, |f z - t| ≤ a / 2 := by
    intro z
    have h1 := hM z (mem_univ z)
    have h2 := hm z (mem_univ z)
    rw [abs_le]; constructor <;> linarith
  have hsum : ∑ z, (P x z - P y z) = 0 := by
    rw [sum_sub_distrib, hP.row x, hP.row y]; ring
  have e1 : ∑ z, (P x z - P y z) * (f z - t) = ∑ z, (P x z - P y z) * f z - (∑ z, (P x z - P y z)) * t := by
    rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl (fun z _ => by ring)
  have e2 : ∑ z, (P x z - P y z) * f z = applyP P f x - applyP P f y := by
    simp only [applyP, sub_mul, sum_sub_distrib]
  have e3 : applyP P f x - applyP P f y = ∑ z, (P x z - P y z) * (f z - t) := by
    rw [e1, hsum, e2]; ring
  have hb : ∑ z, (P x z - P y z) * (f z - t) ≤ ∑ z, |P x z - P y z| * (a / 2) := by
    refine sum_le_sum fun z _ => ?_
    calc (P x z - P y z) * (f z - t) ≤ |(P x z - P y z) * (f z - t)| := le_abs_self _
      _ = |P x z - P y z| * |f z - t| := abs_mul _ _
      _ ≤ |P x z - P y z| * (a / 2) := mul_le_mul_of_nonneg_left (hdev z) (abs_nonneg _)
  have hc' := hc x y
  rw [e3]
  calc _ ≤ ∑ z, |P x z - P y z| * (a / 2) := hb
    _ = ((1 / 2) * ∑ z, |P x z - P y z|) * a := by rw [← sum_mul]; ring
    _ ≤ c * a := mul_le_mul_of_nonneg_right hc' ha0

theorem osc_iter [Nonempty X] {P : X → X → ℝ} (hP : IsMarkov P) {c a : ℝ} (hc : DobLE P c) {f : X → ℝ}
    (hf : Osc f a) (k : ℕ) : Osc ((applyP P)^[k] f) (c ^ k * a) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := osc_step hP hc ih
    rwa [← mul_assoc, ← pow_succ'] at this

/-- `NeutralDobrushin (c ≤ 1 − ε)` would give geometric decay of every neutral oscillation. -/
theorem neutral_decay [Nonempty X] {P : X → X → ℝ} (hP : IsMarkov P) {ε a : ℝ} (hc : DobLE P (1 - ε))
    {f : X → ℝ} (hf : Osc f a) (k : ℕ) : Osc ((applyP P)^[k] f) ((1 - ε) ^ k * a) :=
  osc_iter hP hc hf k

end Dob

section LogConvex

variable {ι : Type*} (s : Finset ι)

/-- **A positive spectrum gives log-convexity** of every correlator `Σ w_i μ_i^n` (`w_i, μ_i ≥ 0`). -/
theorem logconvex (w μ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i) (n : ℕ) :
    (∑ i ∈ s, w i * μ i ^ (n + 1)) ^ 2 ≤ (∑ i ∈ s, w i * μ i ^ n) * (∑ i ∈ s, w i * μ i ^ (n + 2)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i * μ i ^ n))
    (fun i => Real.sqrt (w i * μ i ^ (n + 2)))
  have a0 : ∀ i, 0 ≤ w i * μ i ^ n := fun i => mul_nonneg (hw i) (pow_nonneg (hμ i) _)
  have a2 : ∀ i, 0 ≤ w i * μ i ^ (n + 2) := fun i => mul_nonneg (hw i) (pow_nonneg (hμ i) _)
  have a1 : ∀ i, 0 ≤ w i * μ i ^ (n + 1) := fun i => mul_nonneg (hw i) (pow_nonneg (hμ i) _)
  have e1 : ∀ i, Real.sqrt (w i * μ i ^ n) * Real.sqrt (w i * μ i ^ (n + 2)) = w i * μ i ^ (n + 1) := by
    intro i
    rw [← Real.sqrt_mul (a0 i)]
    have : w i * μ i ^ n * (w i * μ i ^ (n + 2)) = (w i * μ i ^ (n + 1)) ^ 2 := by ring
    rw [this, Real.sqrt_sq (a1 i)]
  simp only [e1, Real.sq_sqrt (a0 _), Real.sq_sqrt (a2 _)] at h
  exact h

/-- The ratio `C(n+1)/C(n)` is nondecreasing, so the effective decay rate `−log C(n+1)/C(n)` is nonincreasing in
`n`: it bounds the gap from above.  Nothing here is a lower bound. -/
theorem ratio_mono (w μ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i) (n : ℕ)
    (h0 : 0 < ∑ i ∈ s, w i * μ i ^ n) (h1 : 0 < ∑ i ∈ s, w i * μ i ^ (n + 1)) :
    (∑ i ∈ s, w i * μ i ^ (n + 1)) / (∑ i ∈ s, w i * μ i ^ n)
      ≤ (∑ i ∈ s, w i * μ i ^ (n + 2)) / (∑ i ∈ s, w i * μ i ^ (n + 1)) := by
  rw [div_le_div_iff₀ h0 h1]
  nlinarith [logconvex s w μ hw hμ n]

/-- A zero-gap spectrum (single mode `μ = 1`) is allowed: the constant correlator. -/
theorem const_corr (w : ι → ℝ) (n : ℕ) : ∑ i ∈ s, w i * (1 : ℝ) ^ n = ∑ i ∈ s, w i := by simp

end LogConvex

end V9YM.NeutralRP

#print axioms V9YM.NeutralRP.osc_iter
#print axioms V9YM.NeutralRP.logconvex
#print axioms V9YM.NeutralRP.ratio_mono
