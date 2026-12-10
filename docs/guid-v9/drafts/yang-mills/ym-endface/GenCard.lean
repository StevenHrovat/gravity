import Pipeline
import Running

open ProofPhase.Unified ProofPhase.API V9YM V9YM.EndFace V9YM.Pipeline
open scoped Matrix
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.GenCard

section General

variable {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod N) (Xf i)]

/-- `HandoverSide` at a general factor `u` (the repo's `HandoverSide` is `u = √2 − 1`). -/
def HandoverAt (N : ℕ) [NeZero N] {ι : Type*} {Xf : ι → Type*} [∀ i, AddAction (ZMod N) (Xf i)]
    (Kh : ∀ i, Xf i → Xf i → ℝ) (u : ℝ) : Prop :=
  ∀ i (e : ZMod N), e ≠ 0 → twistCertN N (Kh i) e u

theorem handoverSide_iff_at (Kh : ∀ i, Xf i → Xf i → ℝ) : HandoverSide N Kh ↔ HandoverAt N Kh (√2 - 1) := Iff.rfl

theorem slabRatio_le_u {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y) (hs : ∀ i, CentreSym N (Kh i))
    {u : ℝ} (hu : 0 ≤ u) (h : HandoverAt N Kh u) (ω : Outside N Xf) : slabRatio Kh ω ≤ u ^ 3 := by
  obtain ⟨i, ⟨e, he⟩, x, y⟩ := ω
  have hc := twistCertN_kpow (hs i) (h i e he) 2
  exact ratio_le_of_cert (kpow_nonneg (hK i) 2) (pow_nonneg hu _) hc x y

theorem exp_neg_three_log' {u : ℝ} (hu : 0 < u) : Real.exp (-(-3 * Real.log u)) = u ^ 3 := by
  rw [show -(-3 * Real.log u) = ((3 : ℕ) : ℝ) * Real.log u by push_cast; ring, Real.exp_nat_mul, Real.exp_log hu]

/-- The card input of the slab at a general factor `u`: cost `−3 log u`. -/
def cardInputU (Kh : ∀ i, Xf i → Xf i → ℝ) (hK : ∀ i x y, 0 ≤ Kh i x y) (hs : ∀ i, CentreSym N (Kh i))
    {u : ℝ} (hu : 0 < u) (h : HandoverAt N Kh u) (d : ℕ) (hd : 0 < d) (chain : ℕ → Outside N Xf) :
    YangMills.Input where
  Ω := Outside N Xf
  d := d
  d_pos := hd
  w ω _ := slabRatio Kh ω
  Fe _ := -3 * Real.log u
  w_nonneg ω _ := ratio_nonneg (kpow_nonneg (hK ω.1) 2) _ _ _
  w_le ω _ := by
    show slabRatio Kh ω ≤ Real.exp (-(-3 * Real.log u))
    rw [exp_neg_three_log' hu]; exact slabRatio_le_u hK hs hu.le h ω
  outsides := chain

/-- **The card's open step from `HandoverAt u` whenever `d · u³ < 1`** (any `d`, any `0 < u`). -/
theorem card_open_of_handoverAt {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) {u : ℝ} (hu : 0 < u) (h : HandoverAt N Kh u) {d : ℕ} (hd0 : 0 < d)
    (hdu : (d : ℝ) * u ^ 3 < 1) (chain : ℕ → Outside N Xf) :
    YangMills.problem.Open (cardInputU Kh hK hs hu h d hd0 chain) := by
  show YMOneBox (fun _ => -3 * Real.log u) (Fintype.card (Fin d))
  refine ⟨-3 * Real.log u, ?_, fun _ => le_rfl⟩
  rw [Fintype.card_fin]
  have hd : (0 : ℝ) < d := by exact_mod_cast hd0
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  have h1 : (d : ℝ) < (u ^ 3)⁻¹ := by rw [lt_inv_comm₀ hd hu3]; rw [inv_eq_one_div, lt_div_iff₀ hd]; linarith
  have h2 := Real.log_lt_log hd h1
  rw [Real.log_inv, Real.log_pow] at h2
  push_cast at h2
  linarith

theorem card_concl_of_handoverAt {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) {u : ℝ} (hu : 0 < u) (h : HandoverAt N Kh u) {d : ℕ} (hd0 : 0 < d)
    (hdu : (d : ℝ) * u ^ 3 < 1) (chain : ℕ → Outside N Xf) :
    YangMills.problem.Concl (cardInputU Kh hK hs hu h d hd0 chain) :=
  YangMills.problem.holds _ (card_open_of_handoverAt hK hs hu h hd0 hdu chain)

/-- **The v9 card (`V9YM.Concl`) from `HandoverAt u`, `d u³ < 1`** (the card's `d ≤ 14` field retained). -/
theorem card_holds_at (I : V9YM.Input) {u : ℝ} (hu : 0 < u) (h : HandoverAt I.N I.Kh u)
    (hdu : (I.d : ℝ) * u ^ 3 < 1) : V9YM.Concl I :=
  card_concl_of_handoverAt I.Kh_nonneg I.Kh_sym hu h I.d_pos hdu I.chain

end General

/-! ## The threshold `d = 7`: `u < 7^(-1/3)` -/

theorem seven_cube_lt {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 0.5227) : (7 : ℝ) * u ^ 3 < 1 := by
  have h3 : u ^ 3 ≤ 0.5227 ^ 3 := pow_le_pow_left₀ hu0 hu 3
  nlinarith [h3]

theorem seven_cube_not_lt : ¬ (7 : ℝ) * (7 : ℝ)⁻¹ < 1 := by norm_num

/-- `u = 7^(-1/3)` exactly gives `d u³ = 1`, so the threshold `u < 7^(-1/3)` is strict: the card needs `d u³ < 1`. -/
theorem seven_threshold (u : ℝ) (hu : 0 < u) : (7 : ℝ) * u ^ 3 < 1 ↔ u ^ 3 < 1 / 7 := by
  rw [lt_div_iff₀ (by norm_num)]; constructor <;> intro h <;> linarith

/-! ## Z₂ / any `H ∋ −1`: the card from the exact window -/

section Window

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)] [Fintype H]

attribute [local instance] hAct

theorem handoverAt_iff (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    @HandoverAt 2 _ ℕ (fun i => HFace H (m i)) (fun i => hAct H (m i)) (KhFam H m γ E) u ↔
      ∀ i, 4 * (γ i * m i) ≤ theta u := by
  rw [← uniform_iff H m γ hγ E hE hu0 hu1]
  unfold HandoverAt
  have hone : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
  constructor
  · intro h i; exact h i 1 one_ne_zero
  · intro h i e he; rw [hone e he]; exact h i

/-- **The generalized card for the exact window.** If `4γ_i m_i ≤ theta u` at every cutoff and `d u³ < 1` (with
`d ≤ 14`), the card's conclusion holds. `u` is free in `(0,1)`; `u = √2 − 1` is the old case. -/
theorem card_of_window_u (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hwin : ∀ i, 4 * (γ i * m i) ≤ theta u) (d : ℕ) (hd0 : 0 < d) (hd : d ≤ 14) (hdu : (d : ℝ) * u ^ 3 < 1) :
    V9YM.Concl (reducedInput (Ff := fun i => HFace H (m i)) (KhFam H m γ E)
      (fun _ x y => (Kz_pos H _ _ x y).le) (fun i => Kz_centreSym H (γ i) (E i) (hE i)) d hd0 hd
      (fun _ => ⟨0, ⟨1, one_ne_zero⟩, fun _ => 1, fun _ => 1⟩)) :=
  card_holds_at _ hu ((handoverAt_iff H m γ hγ E hE hu.le hu1).2 hwin) hdu

end Window

end V9YM.GenCard

#print axioms V9YM.GenCard.slabRatio_le_u
#print axioms V9YM.GenCard.card_open_of_handoverAt
#print axioms V9YM.GenCard.card_concl_of_handoverAt
#print axioms V9YM.GenCard.card_holds_at
#print axioms V9YM.GenCard.seven_cube_lt
#print axioms V9YM.GenCard.handoverAt_iff
#print axioms V9YM.GenCard.card_of_window_u
