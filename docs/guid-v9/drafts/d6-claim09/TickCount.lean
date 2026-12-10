/-
D6 claim 0.9, draft rows 0.9a / 0.9b: count transport and uncertainty decay as two sides of one tick (2026-12-10).
Released under Apache 2.0.

Standalone (imports only Mathlib).  Compile from `docs/guid-v9/drafts/p-vs-np`:
  `lake env lean ../d6-claim09/TickCount.lean`

Author clarifications (Steven Hrovat, 2026-12-10), quoted in `ROTATION.md` section 5:
* what GRH transports is the dimensionless integer content, the count; in gravitational GRH it is `s` (seconds), since the tick is `1/c`;
* decay is a step forward in causality: the uncertainty of this moment decays into certainty and thus a tick happens.
Reading (confirmed by the author): the modulus factor `r = (1 - |c|)/(1 + |c|)` is the formal stand-in for the remaining uncertainty.

Model: a sequence of ticks with modulus factors `r n`, `0 ≤ r n ≤ ρ`.
* `tickCount N = N`: the count after `N` ticks (a natural number; `tickCount_succ`: each tick adds one).
* `remainingUncertainty r N = ∏ r n`: the product of the modulus factors over the first `N` ticks.
* `certainty ρ N = 1 - ρ^N`: the part of the bound that has resolved (bounded form).

What is proved (all Lean, standard axioms only):
* `tick_count_and_uncertainty`, `tick_count_and_uncertainty_step`: after `N` ticks the count is `N`, while the remaining uncertainty is
  `≤ ρ^N` (and `≤ ρ^N → 0` for `ρ < 1`).
* `certainty_nonneg`, `certainty_le_one`, `certainty_mono`, `certainty_tendsto_one`: for `0 ≤ ρ < 1` the certainty bound lies in `[0, 1]`,
  is monotone in `N` and tends to `1`.
* `tick_joint`: count and remaining-uncertainty bound for the complex step `r n * exp (φ n * I)` itself: its product has modulus
  `∏ r n ≤ ρ^N`, whatever the phases `φ n`.
* `elecFactor_bounds`: for `|c| ≤ 1`, `0 ≤ (1 - |c|)/(1 + |c|) ≤ 1`.

What is NOT proved: anything about GRH zeros, about what a "tick" is physically, or that the modulus factor IS the uncertainty.
The units remark (route length in metres times `1/c` in s/m gives seconds) is prose in `ROTATION.md`, not formalised.
-/
import Mathlib

open Finset Complex Filter Topology

noncomputable section

namespace D6TickCount

/-- The step with modulus `r n` and phase `φ n` (as in `ComplexRotation.lean`). -/
def step (r φ : ℕ → ℝ) (n : ℕ) : ℂ := (r n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)

/-- The integer count after `N` ticks: one tick, one count. -/
def tickCount (N : ℕ) : ℕ := N

/-- The remaining uncertainty after `N` ticks: the product of the modulus factors `r n` (reading: `r` stands in for the remaining uncertainty). -/
def remainingUncertainty (r : ℕ → ℝ) (N : ℕ) : ℝ := ∏ n ∈ range N, r n

/-- The certainty bound `1 - ρ^N`: the part of the bound `ρ^N` on the remaining uncertainty that has resolved. -/
def certainty (ρ : ℝ) (N : ℕ) : ℝ := 1 - ρ ^ N

/-- The electric factor `r = (1 - |c|)/(1 + |c|)`. -/
def elecFactor (c : ℝ) : ℝ := (1 - |c|) / (1 + |c|)

theorem tickCount_eq (N : ℕ) : tickCount N = N := rfl

/-- Each tick adds one to the count. -/
theorem tickCount_succ (N : ℕ) : tickCount (N + 1) = tickCount N + 1 := rfl

theorem remainingUncertainty_nonneg {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (N : ℕ) :
    0 ≤ remainingUncertainty r N :=
  prod_nonneg fun n _ => hr n

/-- The remaining uncertainty is at most `ρ^N`. -/
theorem remainingUncertainty_le {r : ℕ → ℝ} {ρ : ℝ} (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) (N : ℕ) :
    remainingUncertainty r N ≤ ρ ^ N := by
  unfold remainingUncertainty
  calc ∏ n ∈ range N, r n ≤ ∏ _n ∈ range N, ρ := prod_le_prod₀ (fun n _ => (hr n).1) (fun n _ => (hr n).2)
    _ = ρ ^ N := by simp

/-- For `ρ < 1` the remaining uncertainty tends to `0`. -/
theorem remainingUncertainty_tendsto_zero {r : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 1) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) :
    Tendsto (fun N => remainingUncertainty r N) atTop (𝓝 0) := by
  have h0 : 0 ≤ ρ := (hr 0).1.trans (hr 0).2
  exact squeeze_zero (fun N => remainingUncertainty_nonneg (fun n => (hr n).1) N)
    (fun N => remainingUncertainty_le hr N) (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hρ)

/-- **Count and uncertainty, one tick sequence.** After `N` ticks the count is `N`, and the remaining uncertainty is `≤ ρ^N`;
for `ρ < 1` that bound tends to `0`. -/
theorem tick_count_and_uncertainty {r : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 1) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) :
    (∀ N, tickCount N = N ∧ remainingUncertainty r N ≤ ρ ^ N) ∧
      Tendsto (fun N => remainingUncertainty r N) atTop (𝓝 0) :=
  ⟨fun N => ⟨rfl, remainingUncertainty_le hr N⟩, remainingUncertainty_tendsto_zero hρ hr⟩

/-- One tick: the count grows by one while the remaining uncertainty is multiplied by `r N ≤ ρ`. -/
theorem tick_count_and_uncertainty_step {r : ℕ → ℝ} {ρ : ℝ} (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) (N : ℕ) :
    tickCount (N + 1) = tickCount N + 1 ∧
      remainingUncertainty r (N + 1) = remainingUncertainty r N * r N ∧ r N ≤ ρ := by
  refine ⟨rfl, ?_, (hr N).2⟩
  unfold remainingUncertainty
  rw [prod_range_succ]

theorem certainty_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (N : ℕ) : 0 ≤ certainty ρ N := by
  unfold certainty
  have : ρ ^ N ≤ 1 := pow_le_one₀ hρ0 hρ1
  linarith

theorem certainty_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (N : ℕ) : certainty ρ N ≤ 1 := by
  unfold certainty
  have : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  linarith

/-- The certainty bound is monotone in the number of ticks (`0 ≤ ρ ≤ 1`). -/
theorem certainty_mono {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Monotone (certainty ρ) := by
  intro N M hNM
  unfold certainty
  have : ρ ^ M ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ1 hNM
  linarith

/-- The certainty bound tends to `1` (`0 ≤ ρ < 1`). -/
theorem certainty_tendsto_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (certainty ρ) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_sub (1 : ℝ)
  unfold certainty
  simpa using h

theorem prod_step (r φ : ℕ → ℝ) (N : ℕ) :
    ∏ n ∈ range N, step r φ n = ((∏ n ∈ range N, r n : ℝ) : ℂ) * Complex.exp (((∑ n ∈ range N, φ n : ℝ) : ℂ) * Complex.I) := by
  unfold step
  rw [prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  rw [← Finset.sum_mul]

/-- **The complex step.** After `N` ticks the count is `N`, and the product of the complex steps `r n * exp (φ n * I)` has modulus
equal to the remaining uncertainty `∏ r n ≤ ρ^N`, whatever the phases. -/
theorem tick_joint {r φ : ℕ → ℝ} {ρ : ℝ} (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) (N : ℕ) :
    tickCount N = N ∧
      ‖∏ n ∈ range N, step r φ n‖ = remainingUncertainty r N ∧
      remainingUncertainty r N ≤ ρ ^ N := by
  refine ⟨rfl, ?_, remainingUncertainty_le hr N⟩
  rw [prod_step, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    remainingUncertainty, abs_of_nonneg (prod_nonneg fun n _ => (hr n).1)]

theorem elecFactor_bounds {c : ℝ} (hc : |c| ≤ 1) : 0 ≤ elecFactor c ∧ elecFactor c ≤ 1 := by
  unfold elecFactor
  have h1 : 0 < 1 + |c| := by positivity
  constructor
  · exact div_nonneg (by linarith) h1.le
  · rw [div_le_one h1]
    linarith [abs_nonneg c]

end D6TickCount

#print axioms D6TickCount.tickCount_succ
#print axioms D6TickCount.remainingUncertainty_le
#print axioms D6TickCount.remainingUncertainty_tendsto_zero
#print axioms D6TickCount.tick_count_and_uncertainty
#print axioms D6TickCount.tick_count_and_uncertainty_step
#print axioms D6TickCount.certainty_nonneg
#print axioms D6TickCount.certainty_le_one
#print axioms D6TickCount.certainty_mono
#print axioms D6TickCount.certainty_tendsto_one
#print axioms D6TickCount.tick_joint
#print axioms D6TickCount.elecFactor_bounds
