/-
GUID v9 / Yang-Mills, part 11: the 1D chain of slabs for the centre twist (`N = 2`). The twist law of a slab between two
end faces is moved by a change of the end faces by at most the sector ratio; through a chain of `n + 1` hand-over slabs,
by at most `(√2 − 1)^{n+1}`.
-/
import V9YM.Bridge

open Finset ProofPhase ProofPhase.Unified

noncomputable section

namespace V9YM

section Twist

variable {X Y : Type*} [AddAction (ZMod 2) Y]

theorem univ_zmod_two : (univ : Finset (ZMod 2)) = {0, 1} := by decide

theorem stdAddChar_two_neg_one : (ZMod.stdAddChar (-((1 : ZMod 2) * 1)) : ℂ) = -1 := by
  have : (-((1 : ZMod 2) * 1)) = (((-1 : ℤ)) : ZMod 2) := by decide
  rw [this, ZMod.stdAddChar_coe]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (-1) / 2 = -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

/-- The charged sector at `N = 2`: `(K x y − K x (1 +ᵥ y))/2`. -/
theorem secN_two (K : X → Y → ℝ) (x : X) (y : Y) :
    secN K (1 : ZMod 2) x y = (((K x y - K x ((1 : ZMod 2) +ᵥ y)) / 2 : ℝ) : ℂ) := by
  unfold secN
  rw [univ_zmod_two, sum_pair (by decide), zero_mul, neg_zero, AddChar.map_zero_eq_one, stdAddChar_two_neg_one,
    zero_vadd]
  push_cast; ring

theorem sec0N_two (K : X → Y → ℝ) (x : X) (y : Y) :
    sec0N 2 K x y = (K x y + K x ((1 : ZMod 2) +ᵥ y)) / 2 := by
  unfold sec0N
  rw [univ_zmod_two, sum_pair (by decide), zero_vadd]
  push_cast; ring

/-- The twist certificate at `N = 2` in real form. -/
theorem abs_sub_le_of_twistCert {K : X → Y → ℝ} {u : ℝ} (h : twistCertN 2 K 1 u) (x : X) (y : Y) :
    |K x y - K x ((1 : ZMod 2) +ᵥ y)| ≤ u * (K x y + K x ((1 : ZMod 2) +ᵥ y)) := by
  have := h x y
  rw [secN_two, sec0N_two, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two] at this
  linarith

/-- **The twist mean** of `f : ZMod 2 → ℝ` between end faces `x`, `y`: the expectation of `f` under the law
`k ↦ K x (k +ᵥ y)` (normalised) of the relative centre twist. -/
def twistMean (K : X → Y → ℝ) (f : ZMod 2 → ℝ) (x : X) (y : Y) : ℝ :=
  (f 0 * K x y + f 1 * K x ((1 : ZMod 2) +ᵥ y)) / (K x y + K x ((1 : ZMod 2) +ᵥ y))

theorem twistMean_eq (K : X → Y → ℝ) (f : ZMod 2 → ℝ) (x : X) (y : Y)
    (hpos : 0 < K x y + K x ((1 : ZMod 2) +ᵥ y)) :
    twistMean K f x y = (f 0 + f 1) / 2 + (f 0 - f 1) / 2 *
      ((K x y - K x ((1 : ZMod 2) +ᵥ y)) / (K x y + K x ((1 : ZMod 2) +ᵥ y))) := by
  unfold twistMean; field_simp; ring

theorem abs_twistMean_sub_mid {K : X → Y → ℝ} {u : ℝ} (h : twistCertN 2 K 1 u) (f : ZMod 2 → ℝ) (x : X) (y : Y)
    (hpos : 0 < K x y + K x ((1 : ZMod 2) +ᵥ y)) :
    |twistMean K f x y - (f 0 + f 1) / 2| ≤ |f 0 - f 1| / 2 * u := by
  rw [twistMean_eq K f x y hpos, add_sub_cancel_left, abs_mul, abs_div, abs_two, abs_div, abs_of_pos hpos]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hpos]; exact abs_sub_le_of_twistCert h x y

/-- **One slab: a change of end faces moves the twist mean by at most the sector ratio** [Lean]. -/
theorem twistMean_influence {K : X → Y → ℝ} {u : ℝ} (h : twistCertN 2 K 1 u) (f : ZMod 2 → ℝ) {x x' : X}
    {y y' : Y} (hpos : 0 < K x y + K x ((1 : ZMod 2) +ᵥ y)) (hpos' : 0 < K x' y' + K x' ((1 : ZMod 2) +ᵥ y')) :
    |twistMean K f x y - twistMean K f x' y'| ≤ u * |f 0 - f 1| := by
  have h1 := abs_twistMean_sub_mid h f x y hpos
  have h2 := abs_twistMean_sub_mid h f x' y' hpos'
  calc |twistMean K f x y - twistMean K f x' y'|
      ≤ |twistMean K f x y - (f 0 + f 1) / 2| + |twistMean K f x' y' - (f 0 + f 1) / 2| := by
        rw [← abs_neg (twistMean K f x' y' - _)]
        exact (abs_sub_le _ ((f 0 + f 1) / 2) _).trans (by rw [abs_neg, abs_sub_comm ((f 0 + f 1) / 2)])
    _ ≤ |f 0 - f 1| / 2 * u + |f 0 - f 1| / 2 * u := add_le_add h1 h2
    _ = u * |f 0 - f 1| := by ring

end Twist

/-- **A chain of `n + 1` hand-over slabs (1D, `N = 2`)** [Lean]: under `HandoverSide`, a change of both end faces moves
the twist mean of the chain by at most `(√2 − 1)^{n+1}` times the oscillation of `f`: influence through a chain of slabs
is bounded by the product of the slab sector ratios. -/
theorem chain_twistMean_influence {ι : Type*} {Xf : ι → Type*} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod 2) (Xf i)]
    {Kh : ∀ i, Xf i → Xf i → ℝ} (hs : ∀ i, CentreSym 2 (Kh i)) (h : HandoverSide 2 Kh) (i : ι) (n : ℕ)
    (f : ZMod 2 → ℝ) {x x' y y' : Xf i}
    (hpos : 0 < kpow (Kh i) n x y + kpow (Kh i) n x ((1 : ZMod 2) +ᵥ y))
    (hpos' : 0 < kpow (Kh i) n x' y' + kpow (Kh i) n x' ((1 : ZMod 2) +ᵥ y')) :
    |twistMean (kpow (Kh i) n) f x y - twistMean (kpow (Kh i) n) f x' y'| ≤ (√2 - 1) ^ (n + 1) * |f 0 - f 1| :=
  twistMean_influence (twistCertN_kpow (hs i) (h i 1 (by decide)) n) f hpos hpos'

end V9YM
