import FluxCard

open ProofPhase.Unified ProofPhase.API V9YM V9YM.EndFace V9YM.Pipeline V9YM.GenCard V9YM.Flux
open Attempts.R4.Layer
open scoped Matrix Classical
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.Defect

/-! ## 1. The defect ratio for an arbitrary involution `σ` (the repo's `Zper`, `Ztw`), and a perimeter-law bound -/

section Gen

variable {ι : Type*} [Fintype ι]

/-- **The defect (partial-twist) ratio** `(Z − Z_σ)/(Z + Z_σ)` with the repo's `Zper`, `Ztw` (LayerSector.lean:347–350) and an
arbitrary involution `σ` (e.g. the partial flip on a link set `S`). For `σ` = global flip it is `Z_1/Z_0`. -/
def defectRatio (T : Matrix ι ι ℝ) (σ : ι ≃ ι) (n : ℕ) : ℝ :=
  (Zper T n - Ztw T σ n) / (Zper T n + Ztw T σ n)

/-- `tb τ P = (1 − e^{−τP})/(1 + e^{−τP}) = tanh(τP/2)`. -/
def tb (τ P : ℝ) : ℝ := (1 - Real.exp (-(τ * P))) / (1 + Real.exp (-(τ * P)))

theorem tb_mono {τ P P' : ℝ} (hτ : 0 ≤ τ) (h : P ≤ P') : tb τ P ≤ tb τ P' := by
  unfold tb
  have h1 : Real.exp (-(τ * P')) ≤ Real.exp (-(τ * P)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have := Real.exp_pos (-(τ * P)); have := Real.exp_pos (-(τ * P'))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Perimeter-law bound ⇒ defect-ratio bound.** If `Z_σ ≥ e^{−τP} Z > 0` then `(Z − Z_σ)/(Z + Z_σ) ≤ tanh(τP/2)`. -/
theorem defectRatio_le_tb (T : Matrix ι ι ℝ) (σ : ι ≃ ι) (n : ℕ) {τ P : ℝ}
    (hZ : 0 < Zper T n) (h : Real.exp (-(τ * P)) * Zper T n ≤ Ztw T σ n) : defectRatio T σ n ≤ tb τ P := by
  unfold defectRatio tb
  have hq := Real.exp_pos (-(τ * P))
  have hpos : 0 < Zper T n + Ztw T σ n := by nlinarith
  rw [div_le_div_iff₀ hpos (by linarith)]
  nlinarith

theorem defectRatio_eq (T : Matrix ι ι ℝ) (σ : ι ≃ ι) (n : ℕ) {c : ℝ} (hZ : 0 < Zper T n)
    (h : Ztw T σ n = c * Zper T n) : defectRatio T σ n = (1 - c) / (1 + c) := by
  unfold defectRatio
  rw [h]
  have : Zper T n ≠ 0 := hZ.ne'
  by_cases hc : 1 + c = 0
  · have : c = -1 := by linarith
    subst this; simp
  · field_simp

end Gen

/-! ## 2. Label-generic decomposition and card -/

section Label

/-- **Label-generic card.** Any real label `ρ_i` with `ρ_i ≤ u₁` and uniform dominance
`‖Z_e(x,y)‖ ≤ C ρ_i Z_0(x,y)` gives the v9 card whenever `d (C u₁)³ < 1`. -/
theorem card_of_label (I : V9YM.Input) (ρ : I.ι → ℝ) {C u₁ : ℝ} (hC : 0 ≤ C) (hρ : ∀ i, ρ i ≤ u₁)
    (hdom : ∀ i (e : ZMod I.N), e ≠ 0 → ∀ x y,
      ‖secN (I.Kh i) e x y‖ ≤ C * ρ i * sec0N I.N (I.Kh i) x y)
    (hu : 0 < C * u₁) (hdu : (I.d : ℝ) * (C * u₁) ^ 3 < 1) : V9YM.Concl I := by
  refine card_holds_at I hu ?_ hdu
  intro i e he x y
  refine (hdom i e he x y).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ i) hC) (sec0N_nonneg (I.Kh_nonneg i) x y)

/-- **Label-independence of the obstruction.** If *any* label decomposition `(ρ, C, u₁)` holds for a single kernel `K`, then
`HandoverAt (C u₁)` holds for `K`, i.e. `C u₁` dominates the all-pairs sup. The decomposition cannot beat the pair sup. -/
theorem twistCert_of_label {N : ℕ} [NeZero N] {X Y : Type*} [AddAction (ZMod N) Y] (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) {ρ C u₁ : ℝ} (hC : 0 ≤ C) (hρ : ρ ≤ u₁) (e : ZMod N)
    (hdom : ∀ x y, ‖secN K e x y‖ ≤ C * ρ * sec0N N K x y) : twistCertN N K e (C * u₁) :=
  fun x y => (hdom x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ hC) (sec0N_nonneg hK x y))

end Label

/-! ## 3. The flip-all kernel at one step: no label helps; the defect label has `C = tanh(2γm)/tanh(2γ|S|)` -/

section KzDefect

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)] [Fintype H]

attribute [local instance] hAct

theorem one_eq_of_ne_zero (e : ZMod 2) (he : e ≠ 0) : e = 1 := by revert e; decide

/-- **At one step, any decomposition has `C u₁ ≥ tanh(2γm)`** (for every label, every `E`). -/
theorem Kz_label_lower {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    {ρ C u₁ : ℝ} (hC : 0 ≤ C) (hρ : ρ ≤ u₁)
    (hdom : ∀ e : ZMod 2, e ≠ 0 → ∀ x y, ‖secN (Kz H γ E) e x y‖ ≤ C * ρ * sec0N 2 (Kz H γ E) x y) :
    uMin γ m ≤ C * u₁ := by
  have hc : twistCertN 2 (Kz H γ E) 1 (C * u₁) :=
    twistCert_of_label _ (fun x y => (Kz_pos H γ E x y).le) hC hρ (1 : ZMod 2) (hdom 1 one_ne_zero)
  by_cases h1 : C * u₁ ≤ 1
  · have hu0 : 0 ≤ C * u₁ := by
      have := hc (fun _ : Fin m => (1 : H)) (fun _ : Fin m => (1 : H))
      have h0 := norm_nonneg (secN (N := 2) (Kz H γ E) (1 : ZMod 2) (fun _ : Fin m => (1 : H)) (fun _ : Fin m => (1 : H)))
      have hs' : 0 < sec0N 2 (Kz H γ E) (fun _ : Fin m => (1 : H)) (fun _ : Fin m => (1 : H)) := by
        unfold sec0N
        have : (0 : ℝ) < ∑ k : ZMod 2, Kz H γ E (fun _ : Fin m => (1 : H)) (k +ᵥ (fun _ => (1 : H))) :=
          Finset.sum_pos (fun k _ => Kz_pos H γ E _ _) Finset.univ_nonempty
        exact mul_pos (by norm_num) this
      by_contra hneg
      rw [not_le] at hneg
      nlinarith
    have := (twistCert_iff_fluxRatio H hγ E hE hu0 h1).1 hc
    rwa [fluxRatio_Kz H hγ E hE] at this
  · rw [not_le] at h1
    have hQ := Real.exp_pos (4 * γ * m)
    have : uMin γ m ≤ 1 := by
      unfold uMin; rw [div_le_one (by linarith)]; linarith
    linarith

/-- **No decomposition clears the card bar at one step when `d · tanh(2γm)³ ≥ 1`** (any label, any `E`). -/
theorem Kz_no_label_decomposition {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ)
    (hE : ∀ y, E (flipH H m y) = E y) {ρ C u₁ : ℝ} (hC : 0 ≤ C) (hρ : ρ ≤ u₁) {d : ℕ}
    (hdom : ∀ e : ZMod 2, e ≠ 0 → ∀ x y, ‖secN (Kz H γ E) e x y‖ ≤ C * ρ * sec0N 2 (Kz H γ E) x y)
    (hdu : (d : ℝ) * (C * u₁) ^ 3 < 1) : (d : ℝ) * (uMin γ m) ^ 3 < 1 := by
  have h := Kz_label_lower H hγ E hE hC hρ hdom
  have hu0 : 0 ≤ uMin γ m := by
    unfold uMin
    have h1 : 1 ≤ Real.exp (4 * γ * m) := Real.one_le_exp (by positivity)
    apply div_nonneg <;> linarith [Real.exp_pos (4 * γ * m)]
  have h3 : (uMin γ m) ^ 3 ≤ (C * u₁) ^ 3 := pow_le_pow_left₀ hu0 h 3
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- The defect label on the flip-all kernel: dominance holds with `C = tanh(2γm)/tanh(2γ|S|)`, label `ρ = tanh(2γ|S|)`
(exact; `C ≥ 1`); the product `C ρ` is again `tanh(2γm)`. -/
theorem Kz_defect_dominance {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    (S : Finset (Fin m)) (hS : 0 < S.card) :
    ∀ e : ZMod 2, e ≠ 0 → ∀ x y, ‖secN (Kz H γ E) e x y‖ ≤
      (uMin γ m / uMin γ S.card) * uMin γ S.card * sec0N 2 (Kz H γ E) x y := by
  intro e he x y
  have hQ : ∀ k : ℕ, 0 < uMin γ k ∨ k = 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inr h
    · left
      unfold uMin
      have : 1 < Real.exp (4 * γ * k) := Real.one_lt_exp_iff.2 (by positivity)
      apply div_pos <;> linarith [Real.exp_pos (4 * γ * k)]
  have hpos : 0 < uMin γ S.card := (hQ _).resolve_right hS.ne'
  rw [div_mul_cancel₀ _ hpos.ne']
  have hu0 : 0 ≤ uMin γ m := by
    unfold uMin
    have h1 : 1 ≤ Real.exp (4 * γ * m) := Real.one_le_exp (by positivity)
    apply div_nonneg <;> linarith [Real.exp_pos (4 * γ * m)]
  have hu1 : uMin γ m ≤ 1 := by
    unfold uMin
    have := Real.exp_pos (4 * γ * m)
    rw [div_le_one (by linarith)]; linarith
  have hc := (twistCert_iff_fluxRatio H hγ.le E hE hu0 hu1).2 (by rw [fluxRatio_Kz H hγ.le E hE])
  rw [one_eq_of_ne_zero e he]
  exact hc x y

end KzDefect

end V9YM.Defect

#print axioms V9YM.Defect.defectRatio_le_tb
#print axioms V9YM.Defect.tb_mono
#print axioms V9YM.Defect.card_of_label
#print axioms V9YM.Defect.Kz_label_lower
#print axioms V9YM.Defect.Kz_no_label_decomposition
#print axioms V9YM.Defect.Kz_defect_dominance
