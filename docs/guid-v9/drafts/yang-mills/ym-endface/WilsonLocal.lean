import Mathlib

/-!
# Round 11 (2): Wilson Z₂ single-link influence versus the electric (slab) ratio

Single link of the Z₂ Wilson action: given the staple sum `H`, `P(σ = +1 | H) = (1 + tanh (β H))/2`, so the total
variation between the conditionals at staple sums `H, H'` is `|tanh (β H) − tanh (β H')| / 2`.  Flipping one staple
changes `H = h' ± 1`; the influence is `linkInf β h' = (tanh (β (h'+1)) − tanh (β (h'−1)))/2`, equal to
`tanh (2β)/2 = t/(1+t²)` (`t = tanh β`) at `h' = 1` (`linkInf_one`, `half_tanh_two_eq`).

* `half_tanh_two_le_tanh`: `tanh(2β)/2 ≤ tanh β`: at the **one-plaquette** scale the influence is below the one-plaquette
  electric ratio `t` (2D Z₂: the electric ratio of area `A` is `t^A`, brute force, ym-c-exploration).
* `area_break`: for `0 < t ≤ √2 − 1` and `A ≥ 2`, `t^A < t/(1+t²)`: in the whole `HandoverSide` window, the influence
  of one link exceeds the electric ratio of every slab of area `≥ 2`.
* `selfdual_inf`, `column_fails`: at the self-dual edge `t = √2 − 1` the influence is `√2/4`, and the link Dobrushin
  column `6(d−1)·√2/4 > 1` for every `d ≥ 2`.
-/

open Real

noncomputable section

namespace V9YM.WilsonLocal

def linkInf (β h : ℝ) : ℝ := (tanh (β * (h + 1)) - tanh (β * (h - 1))) / 2

theorem linkInf_one (β : ℝ) : linkInf β 1 = tanh (2 * β) / 2 := by
  unfold linkInf; norm_num; rw [mul_comm]

theorem half_tanh_two_eq (β : ℝ) : tanh (2 * β) / 2 = tanh β / (1 + tanh β ^ 2) := by
  have hc : 0 < cosh β := cosh_pos β
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_two_mul, cosh_two_mul]
  have h2 : 0 < cosh β ^ 2 + sinh β ^ 2 := by positivity
  field_simp

theorem half_tanh_two_le_tanh {β : ℝ} (hβ : 0 ≤ β) : tanh (2 * β) / 2 ≤ tanh β := by
  rw [half_tanh_two_eq]
  have ht : 0 ≤ tanh β := by
    rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.2 hβ) (cosh_pos β).le
  have h1 : 1 ≤ 1 + tanh β ^ 2 := by nlinarith
  exact div_le_self ht h1

theorem sqrt2_sub_one_le : √2 - 1 ≤ 0.4143 := by
  have : √2 ≤ 1.4143 := by rw [sqrt_le_left (by norm_num)]; norm_num
  linarith

theorem area_break {t : ℝ} (ht0 : 0 < t) (ht : t ≤ √2 - 1) {A : ℕ} (hA : 2 ≤ A) : t ^ A < t / (1 + t ^ 2) := by
  have ht1 : t ≤ 0.4143 := ht.trans sqrt2_sub_one_le
  have hpow : t ^ A ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le (by linarith) hA
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have key : t ^ 2 < t / (1 + t ^ 2) := by
    rw [lt_div_iff₀ hpos]
    have : t * (1 + t ^ 2) < 1 := by nlinarith
    nlinarith
  linarith

theorem selfdual_inf : (√2 - 1) / (1 + (√2 - 1) ^ 2) = √2 / 4 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hden : (1 + (√2 - 1) ^ 2) = 2 * √2 * (√2 - 1) := by nlinarith
  have hs : 0 < √2 - 1 := by have : (1:ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
                             linarith
  rw [hden]
  field_simp
  nlinarith

theorem column_fails {d : ℕ} (hd : 2 ≤ d) : 1 < ((6 * (d - 1) : ℕ) : ℝ) * (√2 / 4) := by
  have h6 : (6 : ℝ) ≤ ((6 * (d - 1) : ℕ) : ℝ) := by
    have : 6 ≤ 6 * (d - 1) := by omega
    exact_mod_cast this
  have hs : (1.41 : ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith

end V9YM.WilsonLocal

#print axioms V9YM.WilsonLocal.linkInf_one
#print axioms V9YM.WilsonLocal.half_tanh_two_le_tanh
#print axioms V9YM.WilsonLocal.area_break
#print axioms V9YM.WilsonLocal.selfdual_inf
#print axioms V9YM.WilsonLocal.column_fails
