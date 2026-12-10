/-
D6 claim 0.9, the complex version (round 9, 2026-12-10).  Released under Apache 2.0.

Standalone (imports only Mathlib).  Compile from `docs/guid-v9/drafts/yang-mills` or `docs/guid-v9/drafts/p-vs-np`:
  `lake env lean ../d6-claim09/ComplexRotation.lean`

A step is a complex number `z n = r n * exp (φ n * I)`.  The paper's own picture (D6 II.0, claim 0.25, `ProofPhase/ETM/Complex.lean`):
the modulus is the gate factor (decay, cost `-log r`), the phase the rotation (lossless).  Here both are predicates on ONE sequence of steps.

What is proved (all Lean, standard axioms only):
* `norm_rot`, `step_norm`: the rotation has modulus 1; the step has modulus `|r n|`.
* `joint`, `joint_mu`: phase transport and modulus decay hold together at every step (`DecayStepC` is the paper's `DecayStep`, `ρ μ < 1`).
* `prod_step`, `prod_norm`, `prod_norm_le`, `prod_tendsto_zero`: the product of the steps is `(∏ r) * exp ((Σ φ) I)`; its modulus is `∏ r ≤ ρ^N → 0`.
* `arg_prod`, `unit_part_prod`: for `r n > 0` the argument of the product is `Σ φ` (mod `2π`, exactly), and the unit part `P / ‖P‖` is `exp ((Σ φ) I)`.
* `magnitude_no_joint`: a unit-modulus step cannot also decay (any field): the clash comes from putting both on one magnitude.
* `real_sign_joint`: the reals have the sign as phase; sign carried exactly and modulus decaying, jointly (so the clash was not about missing complex numbers).
* `szego_phase_invariant`, `no_margin_of_lower_modulus`: the old exclusion (a uniform product margin `∏ (1 - ‖z n‖²) ≥ m` against `θ ≤ ‖z n‖`) is a statement
  about the modulus only; it holds for every phase sequence.
* `margin_collapse_of_elec_decay` (paper's X.2 coordinate: the modulus is the electric factor `r = e^{-d}`, the Szego factor is `4r/(1+r)^2`):
  modulus decay `r ≤ ρ < 1` alone excludes a uniform margin, for every phase sequence. This is X.11 restated in the modulus.
* `margin_with_decay` (coordinate `c` as gate factor, II.0/`encMach`: the modulus is the gate factor `‖c‖`, the Szego factor `1 - ‖c‖^2`): with `‖z n‖ = 1/2^(n+1)` the product of moduli
  tends to 0 AND the Szego margin stays at least `2/3`, for any phases. The two coordinates of one tick (`|c|` and `r = (1 - |c|)/(1 + |c|)`) give opposite answers, so which one is the step's modulus must be fixed.

What is NOT proved: anything about the zeros of zeta or about Yang-Mills ratios.  The limit `N → ∞` of the product is 0, which has no phase;
the phase is carried exactly at every finite `N` (in the unit part), not in the limit.
-/
import Mathlib

open Finset Complex

noncomputable section

namespace D6Rotation

/-- The step with modulus `r n` and phase `φ n`. -/
def step (r φ : ℕ → ℝ) (n : ℕ) : ℂ := (r n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)

/-- **Phase transport** on a sequence of steps `z`: every nonzero step is a modulus times the pure rotation `exp (φ n * I)`. -/
def PhaseTransport (z : ℕ → ℂ) (φ : ℕ → ℝ) : Prop :=
  ∀ n, z n ≠ 0 → z n = (‖z n‖ : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)

/-- **Modulus decay**: one bound `ρ < 1` on the moduli. -/
def ModDecay (z : ℕ → ℂ) (ρ : ℝ) : Prop := ρ < 1 ∧ ∀ n, ‖z n‖ ≤ ρ

/-- **The paper's `DecayStep` form** on the moduli: some `ρ` with `ρ μ < 1` bounds every modulus (`μ` is the connective constant). -/
def DecayStepC (z : ℕ → ℂ) (μ : ℝ) : Prop := ∃ ρ : ℝ, ρ * μ < 1 ∧ ∀ n, ‖z n‖ ≤ ρ

theorem norm_rot (φ : ℝ) : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ

theorem step_norm (r φ : ℕ → ℝ) (n : ℕ) : ‖step r φ n‖ = |r n| := by
  unfold step
  rw [norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! ### 1. Both hold together, at every step -/

theorem phaseTransport_step {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (φ : ℕ → ℝ) : PhaseTransport (step r φ) φ := by
  intro n _
  rw [step_norm, abs_of_nonneg (hr n)]
  rfl

theorem joint {r φ : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 1) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) :
    PhaseTransport (step r φ) φ ∧ ModDecay (step r φ) ρ := by
  refine ⟨phaseTransport_step (fun n => (hr n).1) φ, hρ, fun n => ?_⟩
  rw [step_norm, abs_of_nonneg (hr n).1]
  exact (hr n).2

/-- For every `μ > 0` the constant modulus `1/(2μ)` with ANY phases carries both predicates. -/
theorem joint_mu {μ : ℝ} (hμ : 0 < μ) (φ : ℕ → ℝ) :
    PhaseTransport (step (fun _ => 1 / (2 * μ)) φ) φ ∧ DecayStepC (step (fun _ => 1 / (2 * μ)) φ) μ := by
  have h2 : 0 < 2 * μ := by positivity
  refine ⟨phaseTransport_step (fun _ => by positivity) φ, 1 / (2 * μ), ?_, fun n => ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_lt_one h2]; linarith
  · rw [step_norm, abs_of_nonneg (by positivity)]

/-- `DecayStep` with `μ ≥ 1` forces `ρ < 1`, so the moduli decay in the strict sense. -/
theorem modDecay_of_decayStepC {z : ℕ → ℂ} {μ : ℝ} (hμ : 1 ≤ μ) (h : DecayStepC z μ) : ∃ ρ, ModDecay z ρ := by
  obtain ⟨ρ, hρ, hz⟩ := h
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hz 0)
  refine ⟨ρ, ?_, hz⟩
  nlinarith

/-! ### 2. The product: modulus decays, phase is carried exactly -/

theorem prod_step (r φ : ℕ → ℝ) (N : ℕ) :
    ∏ n ∈ range N, step r φ n = ((∏ n ∈ range N, r n : ℝ) : ℂ) * Complex.exp (((∑ n ∈ range N, φ n : ℝ) : ℂ) * Complex.I) := by
  unfold step
  rw [prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  rw [← Finset.sum_mul]

theorem prod_norm (r φ : ℕ → ℝ) (N : ℕ) : ‖∏ n ∈ range N, step r φ n‖ = |∏ n ∈ range N, r n| := by
  rw [prod_step, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem prod_norm_le {r φ : ℕ → ℝ} {ρ : ℝ} (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) (N : ℕ) :
    ‖∏ n ∈ range N, step r φ n‖ ≤ ρ ^ N := by
  rw [prod_norm, abs_of_nonneg (prod_nonneg fun n _ => (hr n).1)]
  calc ∏ n ∈ range N, r n ≤ ∏ _n ∈ range N, ρ := prod_le_prod₀ (fun n _ => (hr n).1) (fun n _ => (hr n).2)
    _ = ρ ^ N := by simp

theorem prod_tendsto_zero {r φ : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 1) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) :
    Filter.Tendsto (fun N => ‖∏ n ∈ range N, step r φ n‖) Filter.atTop (nhds 0) := by
  have h0 : 0 ≤ ρ := (hr 0).1.trans (hr 0).2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun N => prod_norm_le hr N)
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hρ)

/-- The argument of the product is the sum of the phases (mod `2π`, as a `Real.Angle`), exactly, whatever the positive moduli are. -/
theorem arg_prod {r φ : ℕ → ℝ} (hr : ∀ n, 0 < r n) (N : ℕ) :
    ((∏ n ∈ range N, step r φ n).arg : Real.Angle) = ((∑ n ∈ range N, φ n : ℝ) : Real.Angle) := by
  rw [prod_step]
  have hp : 0 < ∏ n ∈ range N, r n := prod_pos fun n _ => hr n
  have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hp ((∑ n ∈ range N, φ n : ℝ) : Real.Angle)
  rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact this

/-- The unit part of the product is the pure rotation by the summed phase. -/
theorem unit_part_prod {r φ : ℕ → ℝ} (hr : ∀ n, 0 < r n) (N : ℕ) :
    (∏ n ∈ range N, step r φ n) / (‖∏ n ∈ range N, step r φ n‖ : ℂ) =
      Complex.exp (((∑ n ∈ range N, φ n : ℝ) : ℂ) * Complex.I) := by
  have hp : 0 < ∏ n ∈ range N, r n := prod_pos fun n _ => hr n
  rw [prod_norm, abs_of_pos hp, prod_step]
  have : ((∏ n ∈ range N, r n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-! ### 3. The old clash: on one real magnitude, versus modulus and phase -/

/-- A unit-modulus step cannot also have modulus at most `ρ < 1`: the clash arises when transport and decay are BOTH put on the one magnitude.
(True in `ℝ` and in `ℂ` alike; it is not a feature of the reals.) -/
theorem magnitude_no_joint {ρ : ℝ} (hρ : ρ < 1) : ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z‖ ≤ ρ := by
  rintro ⟨z, h1, h2⟩
  linarith

/-- The reals carry a phase too, the sign `±1` (II.0g): real steps `s n * r n`, `s n = ±1`, `0 ≤ r n ≤ ρ`, have product `(∏ s) * (∏ r)`,
the sign is carried exactly (`|∏ s| = 1`) and the modulus decays. So the old clash was about putting transport on the magnitude, not about
missing complex numbers. -/
theorem real_sign_joint {s r : ℕ → ℝ} {ρ : ℝ} (hs : ∀ n, s n = 1 ∨ s n = -1) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ ρ) (N : ℕ) :
    ∏ n ∈ range N, (s n * r n) = (∏ n ∈ range N, s n) * ∏ n ∈ range N, r n ∧ |∏ n ∈ range N, s n| = 1 ∧
      |∏ n ∈ range N, (s n * r n)| ≤ ρ ^ N := by
  have h1 : ∏ n ∈ range N, (s n * r n) = (∏ n ∈ range N, s n) * ∏ n ∈ range N, r n := prod_mul_distrib
  have h2 : |∏ n ∈ range N, s n| = 1 := by
    rw [abs_prod]
    exact prod_eq_one fun n _ => by rcases hs n with h | h <;> simp [h]
  refine ⟨h1, h2, ?_⟩
  rw [h1, abs_mul, h2, one_mul, abs_of_nonneg (prod_nonneg fun n _ => (hr n).1)]
  calc ∏ n ∈ range N, r n ≤ ∏ _n ∈ range N, ρ := prod_le_prod₀ (fun n _ => (hr n).1) (fun n _ => (hr n).2)
    _ = ρ ^ N := by simp

/-- The Szego margin factor `1 - ‖z‖²` does not see the phase. -/
theorem szego_phase_invariant (z : ℂ) (α : ℝ) :
    1 - ‖Complex.exp ((α : ℂ) * Complex.I) * z‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
  rw [norm_mul, norm_rot, one_mul]

/-- **The old exclusion (X.11), for complex steps, in the Verblunsky coordinate `|c|`**: if every modulus is at least `θ > 0` (and at most 1), no uniform product margin `m > 0`
exists.  The statement involves only `‖z n‖`: it holds for every phase sequence. -/
theorem no_margin_of_lower_modulus {z : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ) (hlo : ∀ n, θ ≤ ‖z n‖) (hhi : ∀ n, ‖z n‖ ≤ 1) :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ N, m ≤ ∏ n ∈ range N, (1 - ‖z n‖ ^ 2) := by
  rintro ⟨m, hm, hmar⟩
  have hq0 : 0 ≤ 1 - θ ^ 2 := by nlinarith [hlo 0, hhi 0]
  have hq1 : 1 - θ ^ 2 < 1 := by nlinarith
  have hbd : ∀ N, ∏ n ∈ range N, (1 - ‖z n‖ ^ 2) ≤ (1 - θ ^ 2) ^ N := by
    intro N
    calc ∏ n ∈ range N, (1 - ‖z n‖ ^ 2) ≤ ∏ _n ∈ range N, (1 - θ ^ 2) := by
          refine prod_le_prod₀ (fun n _ => ?_) (fun n _ => ?_)
          · nlinarith [hhi n, norm_nonneg (z n)]
          · nlinarith [hlo n, norm_nonneg (z n)]
      _ = (1 - θ ^ 2) ^ N := by simp
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hm)).exists
  exact absurd ((hmar N).trans (hbd N)) (not_le.2 hN)

/-! ### 4. The paper's X.2 coordinates: decay is the electric factor `r = e^{-d}`, the Szego factor is a function of it -/

/-- `4 r / (1 + r)^2`: the Szego factor `1 - c^2` when the electric factor is `r = (1 - c)/(1 + c)` (D6 X.8, `szego_of_elec`). -/
def szegoOfElec (r : ℝ) : ℝ := 4 * r / (1 + r) ^ 2

theorem szegoOfElec_eq {r : ℝ} (hr : 0 ≤ r) : 1 - ((1 - r) / (1 + r)) ^ 2 = szegoOfElec r := by
  have : (1 + r) ≠ 0 := by positivity
  unfold szegoOfElec
  field_simp
  ring

theorem szegoOfElec_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ szegoOfElec r := by unfold szegoOfElec; positivity

theorem szegoOfElec_mono {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : ρ ≤ 1) : szegoOfElec r ≤ szegoOfElec ρ := by
  unfold szegoOfElec
  have h1 : 0 < (1 + r) ^ 2 := by positivity
  have h2 : 0 < (1 + ρ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (sub_nonneg.2 hrρ) (sub_nonneg.2 (show r * ρ ≤ 1 by nlinarith))]

theorem szegoOfElec_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) : szegoOfElec ρ < 1 := by
  unfold szegoOfElec
  have h : 0 < (1 + ρ) ^ 2 := by positivity
  rw [div_lt_one h]
  nlinarith

/-- **The old clash, in the paper's own coordinates, is about the modulus alone.**  If the modulus (the electric factor) of every step is at
most `ρ < 1` (O1 decay), no uniform Szego margin `∏ 4 r/(1+r)^2 ≥ m > 0` exists, for every phase sequence. -/
theorem margin_collapse_of_elec_decay {z : ℕ → ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hz : ∀ n, ‖z n‖ ≤ ρ) :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ N, m ≤ ∏ n ∈ range N, szegoOfElec ‖z n‖ := by
  rintro ⟨m, hm, hmar⟩
  have hq0 : 0 ≤ szegoOfElec ρ := szegoOfElec_nonneg hρ0
  have hbd : ∀ N, ∏ n ∈ range N, szegoOfElec ‖z n‖ ≤ (szegoOfElec ρ) ^ N := by
    intro N
    calc ∏ n ∈ range N, szegoOfElec ‖z n‖ ≤ ∏ _n ∈ range N, szegoOfElec ρ :=
          prod_le_prod₀ (fun n _ => szegoOfElec_nonneg (norm_nonneg _)) (fun n _ => szegoOfElec_mono (norm_nonneg _) (hz n) hρ.le)
      _ = (szegoOfElec ρ) ^ N := by simp
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (szegoOfElec_lt_one hρ0 hρ)
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hm)).exists
  exact absurd ((hmar N).trans (hbd N)) (not_le.2 hN)

/-- The margin factor of a step does not see its phase. -/
theorem szegoOfElec_phase_invariant (z : ℂ) (α : ℝ) :
    szegoOfElec ‖Complex.exp ((α : ℂ) * Complex.I) * z‖ = szegoOfElec ‖z‖ := by
  rw [norm_mul, norm_rot, one_mul]

/-- Weierstrass: `∏ (1 - a n) ≥ 1 - Σ a n` for `a n ∈ [0,1]`. -/
theorem one_sub_sum_le_prod {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1) (N : ℕ) :
    1 - ∑ n ∈ range N, a n ≤ ∏ n ∈ range N, (1 - a n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, prod_range_succ]
    have hP : 0 ≤ ∏ n ∈ range N, (1 - a n) := prod_nonneg fun n _ => sub_nonneg.2 (h1 n)
    have hS : 0 ≤ ∑ n ∈ range N, a n := sum_nonneg fun n _ => h0 n
    nlinarith [h0 N, h1 N]

/-- **Coordinate `c` read as the gate factor (II.0, `encMach`: gate factor `‖c‖`, Szego factor `1 - ‖c‖^2`)**: decay of the gate-factor product AND a uniform Szego margin, for any phases,
`‖z n‖ = 1/2^(n+1)`.  This is NOT the paper's O1 decay (that is the electric factor `r`, not `|c|`; `r = (1 - |c|)/(1 + |c|)`). -/
theorem margin_with_decay (φ : ℕ → ℝ) :
    (∀ N, ‖∏ n ∈ range N, step (fun n => (1 / 2 : ℝ) ^ (n + 1)) φ n‖ ≤ (1 / 2) ^ N) ∧
    (∀ N, (2 / 3 : ℝ) ≤ ∏ n ∈ range N, (1 - ‖step (fun n => (1 / 2 : ℝ) ^ (n + 1)) φ n‖ ^ 2)) := by
  refine ⟨fun N => ?_, fun N => ?_⟩
  · have := prod_norm_le (r := fun n => (1 / 2 : ℝ) ^ (n + 1)) (φ := φ) (ρ := 1 / 2)
      (fun n => ⟨by positivity, by
        calc (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num⟩) N
    exact this
  · have hsq : ∀ n, ‖step (fun n => (1 / 2 : ℝ) ^ (n + 1)) φ n‖ ^ 2 = (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      rw [step_norm, abs_of_nonneg (by positivity), ← pow_mul]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm]
    have key := one_sub_sum_le_prod (a := fun n => (1 / 4 : ℝ) ^ (n + 1)) (fun n => by positivity)
      (fun n => by
        calc (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ 1 := by norm_num) N
    have hgeo : ∑ n ∈ range N, (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 3 := by
      have : ∀ N, ∑ n ∈ range N, (1 / 4 : ℝ) ^ (n + 1) = (1 / 3) * (1 - (1 / 4) ^ N) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [sum_range_succ, ih]; ring
      rw [this]
      have : (0 : ℝ) ≤ (1 / 4) ^ N := by positivity
      nlinarith
    have : ∏ n ∈ range N, (1 - ‖step (fun n => (1 / 2 : ℝ) ^ (n + 1)) φ n‖ ^ 2) =
        ∏ n ∈ range N, (1 - (1 / 4 : ℝ) ^ (n + 1)) := by
      refine prod_congr rfl fun n _ => ?_
      rw [hsq]
    rw [this]
    linarith

end D6Rotation

#print axioms D6Rotation.joint
#print axioms D6Rotation.joint_mu
#print axioms D6Rotation.modDecay_of_decayStepC
#print axioms D6Rotation.prod_step
#print axioms D6Rotation.prod_norm_le
#print axioms D6Rotation.prod_tendsto_zero
#print axioms D6Rotation.arg_prod
#print axioms D6Rotation.unit_part_prod
#print axioms D6Rotation.magnitude_no_joint
#print axioms D6Rotation.real_sign_joint
#print axioms D6Rotation.margin_collapse_of_elec_decay
#print axioms D6Rotation.szegoOfElec_phase_invariant
#print axioms D6Rotation.szegoOfElec_eq
#print axioms D6Rotation.szego_phase_invariant
#print axioms D6Rotation.no_margin_of_lower_modulus
#print axioms D6Rotation.margin_with_decay
