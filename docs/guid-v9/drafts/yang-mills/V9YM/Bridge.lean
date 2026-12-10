/-
GUID v9 / Yang-Mills, part 2: from the named kernel hypothesis to the card's open step.
Released under Apache 2.0.
-/
import ProofPhase.API.YangMills
import ProofPhase.Unified.ElectricSUNRunning

/-!
# The bridge D6 leaves in prose: `HandoverSide` gives the Yang-Mills card's slot `YMOneBox`

D6 (Part X, the schema item 1) says the Yang-Mills card (`API/YangMills.lean`) has the chain form `YMOneBox` as its slot,
and the kernel statements (`HandoverSide`, the sector-form O1 of `ElectricSUNPress`) are related to it only in prose. This
file makes the link a theorem, for the slab geometry and for the box geometry with a seam.

**The physical ratio.** For a kernel `K` and an outside `(e, x, y)` (nontrivial sector, two end faces) the electric ratio
is `‖Z_e(x, y)‖ / Z_0(x, y)` (`ratio`; `0` where `Z_0 = 0`, by Lean's division). A certificate `twistCertN N K e u` is
exactly a bound `ratio ≤ u` on every outside (`ratio_le_of_cert`, `cert_of_ratio_le`).

**Slab (`cardInput`, `card_open_of_handoverSide`).** Under `HandoverSide` the slab of thickness `3 L_h`
(`kpow (Kh i) 2`, three hand-over slabs) has ratio at most `(√2 − 1)^3 = e^{−3 log(1 + √2)}` on every outside of every
cutoff. So the card input whose box weights are these ratios, with cost `3 log(1 + √2) ≈ 2.644`, is a valid input, and the
card's open step holds for every `d ≤ 14` continuations (`(1 + √2)^3 = 7 + 5√2 > 14`). With `d = 7` this covers the
non-backtracking paths of `Z^4` (`2·4 − 1 = 7` continuations), which bound the connective constant `μ_4 ≈ 6.77`.

**Box (`cardInputBox`, `card_open_of_handoverSide_seam`).** Three box layers on the side, the last two with seam cost
`δ ≤ 1/25`: ratio at most `1/7.45`, card open step for every `d ≤ 7`.

**What this is not.** It moves no open content: the card's conclusion now rests on `HandoverSide` (plus the seam bound in
the box), not on a free cost function. `HandoverSide` itself stays open. The step from the card's chain form to
`FineOneBox` (DLR influence bounds of the Wilson measure) is still the path-counting reading of III.5.9.
-/

open ProofPhase.Unified ProofPhase.API

noncomputable section

namespace V9YM

/-! ## The physical ratio -/

section Ratio

variable {N : ℕ} [NeZero N] {X Y : Type*} [AddAction (ZMod N) Y]

/-- The electric ratio of a kernel at one outside: `‖Z_e‖ / Z_0`. -/
def ratio (K : X → Y → ℝ) (e : ZMod N) (x : X) (y : Y) : ℝ := ‖secN K e x y‖ / sec0N N K x y

theorem ratio_nonneg {K : X → Y → ℝ} (hK : ∀ x y, 0 ≤ K x y) (e : ZMod N) (x : X) (y : Y) :
    0 ≤ ratio K e x y :=
  div_nonneg (norm_nonneg _) (sec0N_nonneg hK x y)

/-- A certificate bounds the ratio at every outside. -/
theorem ratio_le_of_cert {K : X → Y → ℝ} (hK : ∀ x y, 0 ≤ K x y) {e : ZMod N} {u : ℝ} (hu : 0 ≤ u)
    (h : twistCertN N K e u) (x : X) (y : Y) : ratio K e x y ≤ u := by
  unfold ratio
  rcases (sec0N_nonneg (N := N) hK x y).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact hu
  · rw [div_le_iff₀ h0]; exact h x y

/-- Conversely, a ratio bound where `Z_0 > 0`, together with `Z_e = 0` where `Z_0 = 0`, is a certificate. -/
theorem cert_of_ratio_le {K : X → Y → ℝ} {e : ZMod N} {u : ℝ}
    (h : ∀ x y, 0 < sec0N N K x y → ratio K e x y ≤ u)
    (hz : ∀ x y, sec0N N K x y = 0 → secN K e x y = 0) (hK : ∀ x y, 0 ≤ K x y) :
    twistCertN N K e u := by
  intro x y
  rcases (sec0N_nonneg (N := N) hK x y).eq_or_lt with h0 | h0
  · rw [hz x y h0.symm, ← h0]; simp
  · have := h x y h0
    unfold ratio at this
    rwa [div_le_iff₀ h0] at this

end Ratio

/-! ## Numbers -/

theorem one_add_sqrt_two_cube : (1 + √2) ^ 3 = 7 + 5 * √2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (3 + √2) * h2

theorem fourteen_lt_cube : (14 : ℝ) < (1 + √2) ^ 3 := by
  rw [one_add_sqrt_two_cube]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- `e^{−3 log(1 + √2)} = (√2 − 1)^3`. -/
theorem exp_neg_three_log : Real.exp (-(3 * Real.log (1 + √2))) = (√2 - 1) ^ 3 := by
  have hp : (0 : ℝ) < 1 + √2 := by positivity
  rw [Real.exp_neg, show 3 * Real.log (1 + √2) = Real.log ((1 + √2) ^ 3) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]
  have hm := sqrt_two_mul
  rw [← inv_pow, show (1 + √2)⁻¹ = √2 - 1 from (eq_inv_of_mul_eq_one_left hm).symm]

/-- The slab cost clears the path entropy of `d ≤ 14` continuations. -/
theorem log_lt_three_log {d : ℕ} (hd0 : 0 < d) (hd : d ≤ 14) : Real.log d < 3 * Real.log (1 + √2) := by
  rw [show 3 * Real.log (1 + √2) = Real.log ((1 + √2) ^ 3) by rw [Real.log_pow]; norm_num]
  refine Real.log_lt_log (by exact_mod_cast hd0) ?_
  have : (d : ℝ) ≤ 14 := by exact_mod_cast hd
  linarith [fourteen_lt_cube]

/-- The box margin at `μ = 7.45`: three box layers at the self-dual factor with seam cost `δ ≤ 1/25`. -/
theorem three_boxes_seam_num' {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 25) : (7.45 : ℝ) * threeBox (√2 - 1) δ ≤ 1 := by
  have hs : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ht0 : 0 ≤ √2 - 1 := sqrt_two_sub_one_pos.le
  set t := √2 - 1 with htdef
  have ht : t ≤ 0.4143 := by rw [htdef]; linarith
  have h1 : 1 + δ ≤ 1.04 := by linarith
  have htt : t * t ≤ 0.4143 * 0.4143 := mul_le_mul ht ht ht0 (by norm_num)
  have hin : (1 + δ) * (t * t) + δ ≤ 1.04 * (0.4143 * 0.4143) + 0.04 := by
    have := mul_le_mul h1 htt (mul_nonneg ht0 ht0) (by norm_num); linarith
  have hin0 : 0 ≤ (1 + δ) * (t * t) + δ := by positivity
  have h2 : ((1 + δ) * (t * t) + δ) * t ≤ (1.04 * (0.4143 * 0.4143) + 0.04) * 0.4143 :=
    mul_le_mul hin ht ht0 (by norm_num)
  have h3 : (1 + δ) * (((1 + δ) * (t * t) + δ) * t) ≤ 1.04 * ((1.04 * (0.4143 * 0.4143) + 0.04) * 0.4143) :=
    mul_le_mul h1 h2 (mul_nonneg hin0 ht0) (by norm_num)
  have hE : threeBox t δ ≤ 0.1342 := by unfold threeBox; norm_num at h3 ⊢; linarith
  have hE0 : 0 ≤ threeBox t δ := by unfold threeBox; positivity
  calc (7.45 : ℝ) * threeBox t δ ≤ 7.45 * 0.1342 := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ ≤ 1 := by norm_num

theorem log_lt_log_745 {d : ℕ} (hd0 : 0 < d) (hd : d ≤ 7) : Real.log d < Real.log 7.45 := by
  refine Real.log_lt_log (by exact_mod_cast hd0) ?_
  have : (d : ℝ) ≤ 7 := by exact_mod_cast hd
  linarith

/-! ## The slab: the card input built from the physical ratios -/

section Slab

variable {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod N) (Xf i)]

/-- The outsides: a cutoff, a nontrivial sector, and two end faces. -/
abbrev Outside (N : ℕ) [NeZero N] {ι : Type} (Xf : ι → Type) : Type :=
  Σ i : ι, {e : ZMod N // e ≠ 0} × Xf i × Xf i

/-- The electric ratio of the slab of thickness `3 L_h` at an outside. -/
def slabRatio (Kh : ∀ i, Xf i → Xf i → ℝ) (ω : Outside N Xf) : ℝ :=
  ratio (N := N) (kpow (Kh ω.1) 2) ω.2.1.1 ω.2.2.1 ω.2.2.2

/-- Under `HandoverSide`, the slab of thickness `3 L_h` has ratio at most `(√2 − 1)^3` at every outside. -/
theorem slabRatio_le {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y) (hs : ∀ i, CentreSym N (Kh i))
    (h : HandoverSide N Kh) (ω : Outside N Xf) : slabRatio Kh ω ≤ (√2 - 1) ^ 3 := by
  obtain ⟨i, ⟨e, he⟩, x, y⟩ := ω
  have hc := twistCertN_kpow (hs i) (h i e he) 2
  exact ratio_le_of_cert (kpow_nonneg (hK i) 2) (pow_nonneg sqrt_two_sub_one_pos.le _) hc x y

/-- **The card input of the slab**: box weights the physical ratios of the `3 L_h` slab, cost `3 log(1 + √2)`,
`d` continuations, any chain of outsides. Valid exactly because of `HandoverSide` (`slabRatio_le`). -/
def cardInput (Kh : ∀ i, Xf i → Xf i → ℝ) (hK : ∀ i x y, 0 ≤ Kh i x y) (hs : ∀ i, CentreSym N (Kh i))
    (h : HandoverSide N Kh) (d : ℕ) (hd : 0 < d) (chain : ℕ → Outside N Xf) : YangMills.Input where
  Ω := Outside N Xf
  d := d
  d_pos := hd
  w ω _ := slabRatio Kh ω
  Fe _ := 3 * Real.log (1 + √2)
  w_nonneg ω _ := ratio_nonneg (kpow_nonneg (hK ω.1) 2) _ _ _
  w_le ω _ := by
    show slabRatio Kh ω ≤ Real.exp (-(3 * Real.log (1 + √2)))
    rw [exp_neg_three_log]; exact slabRatio_le hK hs h ω
  outsides := chain

/-- **`HandoverSide` gives the card's open step** (`YMOneBox`) for every `d ≤ 14`. -/
theorem card_open_of_handoverSide {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) {d : ℕ} (hd0 : 0 < d) (hd : d ≤ 14)
    (chain : ℕ → Outside N Xf) : YangMills.problem.Open (cardInput Kh hK hs h d hd0 chain) := by
  show YMOneBox (fun _ => 3 * Real.log (1 + √2)) (Fintype.card (Fin d))
  refine ⟨3 * Real.log (1 + √2), ?_, fun _ => le_rfl⟩
  rw [Fintype.card_fin]
  exact log_lt_three_log hd0 hd

/-- **The card's conclusion from `HandoverSide`**: along any chain of outsides, the path sum of the physical `3 L_h`
slab ratios over `d ≤ 14` continuations decays at a positive rate and is summable. -/
theorem card_concl_of_handoverSide {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) {d : ℕ} (hd0 : 0 < d) (hd : d ≤ 14)
    (chain : ℕ → Outside N Xf) : YangMills.problem.Concl (cardInput Kh hK hs h d hd0 chain) :=
  YangMills.problem.holds _ (card_open_of_handoverSide hK hs h hd0 hd chain)

end Slab

/-! ## The box: three layers with a seam -/

section Box

variable {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod N) (Xf i)]

/-- The electric ratio of three box layers at an outside. -/
def boxRatio (K₁ K₂ K₃ : ∀ i, Xf i → Xf i → ℝ) (ω : Outside N Xf) : ℝ :=
  ratio (N := N) (kjoin (kjoin (K₁ ω.1) (K₂ ω.1)) (K₃ ω.1)) ω.2.1.1 ω.2.2.1 ω.2.2.2

theorem boxRatio_le {K₁ K₂ K₃ : ∀ i, Xf i → Xf i → ℝ} (hK₁ : ∀ i x y, 0 ≤ K₁ i x y)
    (hK₂ : ∀ i x y, 0 ≤ K₂ i x y) (hK₃ : ∀ i x y, 0 ≤ K₃ i x y) (h₁ : HandoverSide N K₁) (h₂ : HandoverSide N K₂)
    (h₃ : HandoverSide N K₃) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 25) (hd₂ : ∀ i, SeamDefect N (K₂ i) δ)
    (hd₃ : ∀ i, SeamDefect N (K₃ i) δ) (ω : Outside N Xf) : boxRatio K₁ K₂ K₃ ω ≤ 1 / 7.45 := by
  obtain ⟨i, ⟨e, he⟩, x, y⟩ := ω
  have hb := three_boxes_seam (hK₁ i) (hK₂ i) (hK₃ i) hδ0 sqrt_two_sub_one_pos.le (hd₂ i) (hd₃ i) (h₁ i e he)
    (h₂ i e he) (h₃ i e he) (by norm_num) (three_boxes_seam_num' hδ0 hδ)
  have h0 : ∀ x y, 0 ≤ kjoin (kjoin (K₁ i) (K₂ i)) (K₃ i) x y :=
    kjoin_nonneg (kjoin_nonneg (hK₁ i) (hK₂ i)) (hK₃ i)
  refine ratio_le_of_cert h0 (by norm_num) (fun x y => ?_) x y
  have := hb x y
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by norm_num), mul_comm]
  exact this

def cardInputBox (K₁ K₂ K₃ : ∀ i, Xf i → Xf i → ℝ) (hK₁ : ∀ i x y, 0 ≤ K₁ i x y)
    (hK₂ : ∀ i x y, 0 ≤ K₂ i x y) (hK₃ : ∀ i x y, 0 ≤ K₃ i x y) (h₁ : HandoverSide N K₁) (h₂ : HandoverSide N K₂)
    (h₃ : HandoverSide N K₃) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 25) (hd₂ : ∀ i, SeamDefect N (K₂ i) δ)
    (hd₃ : ∀ i, SeamDefect N (K₃ i) δ) (d : ℕ) (hd : 0 < d) (chain : ℕ → Outside N Xf) : YangMills.Input where
  Ω := Outside N Xf
  d := d
  d_pos := hd
  w ω _ := boxRatio K₁ K₂ K₃ ω
  Fe _ := Real.log 7.45
  w_nonneg ω _ := ratio_nonneg (kjoin_nonneg (kjoin_nonneg (hK₁ ω.1) (hK₂ ω.1)) (hK₃ ω.1)) _ _ _
  w_le ω _ := by
    show boxRatio K₁ K₂ K₃ ω ≤ Real.exp (-(Real.log 7.45))
    rw [Real.exp_neg, Real.exp_log (by norm_num), ← one_div]
    exact boxRatio_le hK₁ hK₂ hK₃ h₁ h₂ h₃ hδ0 hδ hd₂ hd₃ ω
  outsides := chain

/-- **`HandoverSide` on three box layers plus seam cost `≤ 1/25` gives the card's open step for every `d ≤ 7`.** -/
theorem card_open_of_handoverSide_seam {K₁ K₂ K₃ : ∀ i, Xf i → Xf i → ℝ} (hK₁ : ∀ i x y, 0 ≤ K₁ i x y)
    (hK₂ : ∀ i x y, 0 ≤ K₂ i x y) (hK₃ : ∀ i x y, 0 ≤ K₃ i x y) (h₁ : HandoverSide N K₁) (h₂ : HandoverSide N K₂)
    (h₃ : HandoverSide N K₃) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 25) (hd₂ : ∀ i, SeamDefect N (K₂ i) δ)
    (hd₃ : ∀ i, SeamDefect N (K₃ i) δ) {d : ℕ} (hd0 : 0 < d) (hd : d ≤ 7) (chain : ℕ → Outside N Xf) :
    YangMills.problem.Open (cardInputBox K₁ K₂ K₃ hK₁ hK₂ hK₃ h₁ h₂ h₃ hδ0 hδ hd₂ hd₃ d hd0 chain) := by
  show YMOneBox (fun _ => Real.log 7.45) (Fintype.card (Fin d))
  refine ⟨Real.log 7.45, ?_, fun _ => le_rfl⟩
  rw [Fintype.card_fin]
  exact log_lt_log_745 hd0 hd

theorem card_concl_of_handoverSide_seam {K₁ K₂ K₃ : ∀ i, Xf i → Xf i → ℝ} (hK₁ : ∀ i x y, 0 ≤ K₁ i x y)
    (hK₂ : ∀ i x y, 0 ≤ K₂ i x y) (hK₃ : ∀ i x y, 0 ≤ K₃ i x y) (h₁ : HandoverSide N K₁) (h₂ : HandoverSide N K₂)
    (h₃ : HandoverSide N K₃) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 25) (hd₂ : ∀ i, SeamDefect N (K₂ i) δ)
    (hd₃ : ∀ i, SeamDefect N (K₃ i) δ) {d : ℕ} (hd0 : 0 < d) (hd : d ≤ 7) (chain : ℕ → Outside N Xf) :
    YangMills.problem.Concl (cardInputBox K₁ K₂ K₃ hK₁ hK₂ hK₃ h₁ h₂ h₃ hδ0 hδ hd₂ hd₃ d hd0 chain) :=
  YangMills.problem.holds _ (card_open_of_handoverSide_seam hK₁ hK₂ hK₃ h₁ h₂ h₃ hδ0 hδ hd₂ hd₃ hd0 hd chain)

end Box

end V9YM
