/-
GUID v9 / Yang-Mills: the angle form of the hand-over duality (2026-12-06). Released under Apache 2.0.
Exact algebraic restatement of the existing constant √2 − 1; it does NOT supply the gap.
-/
import ProofPhase.Flip.Floor
import ProofPhase.Unified.ElectricSUNPress

/-!
# The hand-over duality is a reflection of angles about π/8

Write a ratio in `(0, 1)` as `tan θ`. The hand-over / 't Hooft duality `r ↦ (1 − r)/(1 + r)` (`elec`, the map behind
`elecF_eq_dual`) is `θ ↦ π/4 − θ`: twist angle plus electric angle is `π/4`, an eighth of a turn. Its fixed point is
`θ = π/8`, and `tan (π/8) = √2 − 1`. So "electric ratio `≤ √2 − 1`" is "twist angle `≥ π/8`".

* `tan_pi_div_four_sub`: `tan (π/4 − θ) = (1 − tan θ)/(1 + tan θ)` (`cos θ ≠ 0`, `cos θ + sin θ ≠ 0`).
* `elec_tan`: `elec (tan θ) = tan (π/4 − θ)` for `0 ≤ θ < π/2`.
* `tan_pi_div_eight`: `tan (π/8) = √2 − 1`.
* `twistAngle`, `elecRatio_eq_tan`, `twistAngle_add_elecAngle`: for `0 < Z_tw < Z`, with `θ = arctan (Z_tw/Z)`,
  `(Z − Z_tw)/(Z + Z_tw) = tan (π/4 − θ)` and `θ + arctan ((Z − Z_tw)/(Z + Z_tw)) = π/4`.
* `elecRatio_le_iff_angle`: `(Z − Z_tw)/(Z + Z_tw) ≤ √2 − 1 ↔ π/8 ≤ θ`.
* `handoverSide_of_twistAngle`: for `N = 2`, a pointwise twist ratio `c` with `π/8 ≤ arctan c` gives `HandoverSide`.

**Claim discipline.** Identities and an equivalence; the dynamical content (that the SU(2) slab's twist angle is
`≥ π/8` uniformly in the cutoff) is exactly as open as before.
-/

noncomputable section

open Real

namespace V9YM.Angle

open ProofPhase.Unified

theorem tan_pi_div_four_sub {θ : ℝ} (hc : cos θ ≠ 0) (hs : cos θ + sin θ ≠ 0) :
    tan (π / 4 - θ) = (1 - tan θ) / (1 + tan θ) := by
  have hr : (0 : ℝ) < √2 / 2 := by positivity
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub, cos_sub, cos_pi_div_four, sin_pi_div_four]
  have e1 : √2 / 2 * cos θ - √2 / 2 * sin θ = √2 / 2 * (cos θ - sin θ) := by ring
  have e2 : √2 / 2 * cos θ + √2 / 2 * sin θ = √2 / 2 * (cos θ + sin θ) := by ring
  rw [e1, e2, mul_div_mul_left _ _ hr.ne']
  have e3 : 1 - sin θ / cos θ = (cos θ - sin θ) / cos θ := by field_simp
  have e4 : 1 + sin θ / cos θ = (cos θ + sin θ) / cos θ := by field_simp
  rw [e3, e4, div_div_div_cancel_right₀ hc]

theorem elec_tan {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : elec (tan θ) = tan (π / 4 - θ) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  rw [tan_pi_div_four_sub hc.ne' (by linarith), elec]

theorem tan_pi_div_eight : tan (π / 8) = √2 - 1 := by
  have hp := pi_pos
  have h0 : 0 < π / 8 := by positivity
  have htpos : 0 < tan (π / 8) := tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith)
  have hfix := elec_tan h0.le (by linarith)
  rw [show π / 4 - π / 8 = π / 8 by ring, elec] at hfix
  set t := tan (π / 8)
  have h1t : (1 + t) ≠ 0 := by linarith
  have h : t * (1 + t) = 1 - t := by
    have := hfix; rw [div_eq_iff h1t] at this; linarith
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (t - (√2 - 1)) * (t + (√2 + 1)) = 0 := by linear_combination h - hs
  have hpos : t + (√2 + 1) ≠ 0 := by positivity
  have := (mul_eq_zero.mp hprod).resolve_right hpos
  linarith

/-- The twist angle of a box: `θ = arctan (Z_tw / Z)`. -/
def twistAngle (Z Ztw : ℝ) : ℝ := arctan (Ztw / Z)

theorem twistAngle_mem {Z Ztw : ℝ} (hT : 0 < Ztw) (hlt : Ztw < Z) :
    0 < twistAngle Z Ztw ∧ twistAngle Z Ztw < π / 4 := by
  have hZ : 0 < Z := by linarith
  have hr0 : 0 < Ztw / Z := div_pos hT hZ
  have hr1 : Ztw / Z < 1 := (div_lt_one hZ).mpr hlt
  refine ⟨arctan_pos.mpr hr0, ?_⟩
  rw [← arctan_one]; exact arctan_strictMono hr1

/-- **The electric ratio is the tangent of the complementary angle**: `(Z − Z_tw)/(Z + Z_tw) = tan (π/4 − θ)`. -/
theorem elecRatio_eq_tan {Z Ztw : ℝ} (hT : 0 < Ztw) (hlt : Ztw < Z) :
    (Z - Ztw) / (Z + Ztw) = tan (π / 4 - twistAngle Z Ztw) := by
  have hZ : 0 < Z := by linarith
  have hm := twistAngle_mem hT hlt
  rw [← elec_tan hm.1.le (by linarith [pi_pos]), twistAngle, tan_arctan, elec_ratio hZ]

/-- **Twist angle + electric angle = π/4** (an eighth of a turn). -/
theorem twistAngle_add_elecAngle {Z Ztw : ℝ} (hT : 0 < Ztw) (hlt : Ztw < Z) :
    twistAngle Z Ztw + arctan ((Z - Ztw) / (Z + Ztw)) = π / 4 := by
  have hm := twistAngle_mem hT hlt
  rw [elecRatio_eq_tan hT hlt, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  ring

/-- **The hand-over constant as an angle**: electric ratio `≤ √2 − 1` iff twist angle `≥ π/8`. -/
theorem elecRatio_le_iff_angle {Z Ztw : ℝ} (hT : 0 < Ztw) (hlt : Ztw < Z) :
    (Z - Ztw) / (Z + Ztw) ≤ √2 - 1 ↔ π / 8 ≤ twistAngle Z Ztw := by
  have hZ : 0 < Z := by linarith
  have hp := pi_pos
  have hr : -1 < Ztw / Z := by linarith [div_pos hT hZ]
  have hq : -1 < √2 - 1 := by linarith [sqrt_two_sub_one_pos]
  rw [← elec_ratio hZ, ← elec_selfdual, elec_le_elec_iff hr hq, twistAngle,
    ← arctan_tan (x := π / 8) (by linarith) (by linarith), tan_pi_div_eight, arctan_le_arctan_iff]

/-- **`HandoverSide` for SU(2) from a twist angle at least `π/8`** (sufficient direction, via
`handoverSide_of_twist` and `cstarN_two`). -/
theorem handoverSide_of_twistAngle {ι : Type*} {Xf : ι → Type*} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod 2) (Xf i)] {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y) {c : ℝ}
    (hc0 : 0 < c) (hθ : π / 8 ≤ arctan c) (ht : ∀ i (k : ZMod 2) x y, c * Kh i x y ≤ Kh i x (k +ᵥ y)) :
    HandoverSide 2 Kh := by
  have hp := pi_pos
  have hc : cstarN 2 ≤ c := by
    rw [cstarN_two, ← tan_pi_div_eight, ← arctan_le_arctan_iff,
      arctan_tan (by linarith) (by linarith)]
    exact hθ
  exact handoverSide_of_twist le_rfl hK hc0 hc ht

/-- **The same in free-energy form** (building on `elecF_eq_dual`): `F_e ≥ log(1 + √2)` iff twist angle `≥ π/8`. -/
theorem log_le_elecF_iff_angle {Z Ztw : ℝ} (hT : 0 < Ztw) (hlt : Ztw < Z) :
    Real.log (1 + √2) ≤ ProofPhase.Flip.elecF Z Ztw ↔ π / 8 ≤ twistAngle Z Ztw := by
  rw [← elecRatio_le_iff_angle hT hlt, ProofPhase.Flip.elecF, ← selfdual_cost, neg_le_neg_iff,
    Real.log_le_log_iff (div_pos (by linarith) (by linarith)) sqrt_two_sub_one_pos]

/-- `F_e` as a function of the twist angle: `F_e = −log tan (π/4 − θ)`; with `F_e = dual F_tw` (`elecF_eq_dual`). -/
theorem elecF_eq_angle {Z Ztw : ℝ} (hT : 0 < Ztw) (hlt : Ztw < Z) :
    ProofPhase.Flip.elecF Z Ztw = -Real.log (tan (π / 4 - twistAngle Z Ztw)) := by
  rw [ProofPhase.Flip.elecF, elecRatio_eq_tan hT hlt]

end V9YM.Angle

