import EndFace
import Mathlib.Analysis.CStarAlgebra.Matrix

open ProofPhase.Unified V9YM.EndFace
open scoped Matrix
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.Pipeline

abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

theorem coe_zNeg : ((zNeg : SU2) : M2) = -1 := rfl
theorem coe_mul_su2 (a b : SU2) : ((a * b : SU2) : M2) = (a : M2) * (b : M2) := rfl
theorem coe_one_su2 : ((1 : SU2) : M2) = 1 := rfl

/-! ## 1. The timelike-plaquette character `Re tr(g† h)` -/

/-- `Re tr (g† h)`: the temporal-gauge timelike plaquette of a spatial link, `g` at time `t`, `h` at `t + 1`. -/
def phi (g h : SU2) : ℝ := (Matrix.trace ((g : M2)ᴴ * (h : M2))).re

theorem phi_zNeg_right (g h : SU2) : phi g (zNeg * h) = - phi g h := by
  unfold phi
  rw [coe_mul_su2, coe_zNeg]
  simp [Matrix.trace_neg]

theorem phi_zNeg_both (g h : SU2) : phi (zNeg * g) (zNeg * h) = phi g h := by
  unfold phi
  rw [coe_mul_su2, coe_mul_su2, coe_zNeg]
  simp

theorem phi_one_one : phi 1 1 = 2 := by
  unfold phi
  rw [coe_one_su2]
  simp

theorem mem_ug (g : SU2) : (g : M2) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1

theorem abs_phi_le (g h : SU2) : |phi g h| ≤ 2 := by
  have hg := mem_ug g
  have hh := mem_ug h
  have hgs : (g : M2)ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have := Unitary.star_mem hg
    rwa [Matrix.star_eq_conjTranspose] at this
  have hW : (g : M2)ᴴ * (h : M2) ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ hgs hh
  have h0 := entry_norm_bound_of_unitary hW 0 0
  have h1 := entry_norm_bound_of_unitary hW 1 1
  unfold phi
  rw [Matrix.trace_fin_two, Complex.add_re]
  have a0 := Complex.abs_re_le_norm (((g : M2)ᴴ * (h : M2)) 0 0)
  have a1 := Complex.abs_re_le_norm (((g : M2)ᴴ * (h : M2)) 1 1)
  calc |(((g : M2)ᴴ * (h : M2)) 0 0).re + (((g : M2)ᴴ * (h : M2)) 1 1).re|
      ≤ |(((g : M2)ᴴ * (h : M2)) 0 0).re| + |(((g : M2)ᴴ * (h : M2)) 1 1).re| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-! ## 2. Faces over a subgroup `H ∋ -1` (`Z₂`, binary tetrahedral, binary icosahedral, `SU(2)` itself) -/

section Faces

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)]

abbrev HFace (m : ℕ) : Type := Fin m → H

def zH : H := ⟨zNeg, hz.out⟩

theorem zH_mul_self : zH H * zH H = 1 := Subtype.ext zNeg_mul_self

def flipH (m : ℕ) (x : HFace H m) : HFace H m := fun l => zH H * x l

theorem flipH_invol (m : ℕ) : Function.Involutive (flipH H m) := by
  intro x; funext l
  show zH H * (zH H * x l) = x l
  rw [← mul_assoc, zH_mul_self, one_mul]

@[instance_reducible] def hAct (m : ℕ) : AddAction (ZMod 2) (HFace H m) := involAct _ (flipH_invol H m)

attribute [local instance] hAct

theorem one_vadd_eq {m : ℕ} (x : HFace H m) : (1 : ZMod 2) +ᵥ x = flipH H m x := by
  show (if (1 : ZMod 2) = 0 then x else flipH H m x) = _
  simp

def phiH (a b : H) : ℝ := phi (a : SU2) (b : SU2)

theorem phiH_flip_right (a b : H) : phiH H a (zH H * b) = - phiH H a b := phi_zNeg_right _ _

theorem phiH_flip_both (a b : H) : phiH H (zH H * a) (zH H * b) = phiH H a b := phi_zNeg_both _ _

/-- The face overlap `S(x, y) = Σ_l Re tr(x_l† y_l)`. -/
def overlap {m : ℕ} (x y : HFace H m) : ℝ := ∑ l, phiH H (x l) (y l)

theorem overlap_flip_right {m : ℕ} (x y : HFace H m) : overlap H x (flipH H m y) = - overlap H x y := by
  unfold overlap flipH
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => phiH_flip_right H _ _

theorem overlap_flip_both {m : ℕ} (x y : HFace H m) : overlap H (flipH H m x) (flipH H m y) = overlap H x y :=
  Finset.sum_congr rfl fun l _ => phiH_flip_both H _ _

theorem abs_overlap_le {m : ℕ} (x y : HFace H m) : |overlap H x y| ≤ 2 * m := by
  unfold overlap
  calc |∑ l, phiH H (x l) (y l)| ≤ ∑ l, |phiH H (x l) (y l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin m, (2 : ℝ) := Finset.sum_le_sum fun l _ => abs_phi_le _ _
    _ = 2 * m := by simp [mul_comm]

theorem overlap_one {m : ℕ} : overlap H (fun _ : Fin m => (1 : H)) (fun _ => 1) = 2 * m := by
  unfold overlap
  have h : phiH H (1 : H) 1 = 2 := phi_one_one
  simp [h, mul_comm]

/-- **The temporal-gauge one-step transfer kernel** `K(x, y) = exp(γ Σ_l Re tr(x_l† y_l) + E x + E y)`: `γ` the
timelike-plaquette coupling (the repo's weight `e^{β Re tr U_p}`, `Objects.lean:105`, gives `γ = β`), `E` the spatial
energy split symmetrically between the two faces (any function invariant under the centre flip). -/
def Kz {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (x y : HFace H m) : ℝ :=
  Real.exp (γ * overlap H x y + E x + E y)

theorem Kz_pos {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (x y : HFace H m) : 0 < Kz H γ E x y := Real.exp_pos _

theorem Kz_flip {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) (x y : HFace H m) :
    Kz H γ E x (flipH H m y) = Real.exp (-(γ * overlap H x y) + E x + E y) := by
  unfold Kz; rw [overlap_flip_right, hE]; congr 1; ring

theorem Kz_centreSym {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) :
    CentreSym 2 (Kz H γ E) := by
  intro k x y
  have h1 : ∀ a b : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h1 k 0 with rfl | rfl
  · simp
  · rw [one_vadd_eq, one_vadd_eq]
    unfold Kz; rw [overlap_flip_both, hE, hE]

end Faces


/-! ## 3. The exact window of the one-step kernel -/

theorem cond1 (u a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    (1 - u) * (a * C) ≤ (1 + u) * (a⁻¹ * C) ↔ (1 - u) * a ^ 2 ≤ 1 + u := by
  have key : (1 + u) * (a⁻¹ * C) - (1 - u) * (a * C) = (C / a) * ((1 + u) - (1 - u) * a ^ 2) := by
    field_simp
  have hp : 0 < C / a := div_pos hC ha
  constructor
  · intro h
    have h' : 0 ≤ (C / a) * ((1 + u) - (1 - u) * a ^ 2) := by rw [← key]; linarith
    have := (mul_nonneg_iff_of_pos_left hp).1 h'
    linarith
  · intro h
    have : 0 ≤ (C / a) * ((1 + u) - (1 - u) * a ^ 2) := mul_nonneg hp.le (by linarith)
    linarith [key]

theorem cond2 (u a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    (1 - u) * (a⁻¹ * C) ≤ (1 + u) * (a * C) ↔ (1 - u) ≤ (1 + u) * a ^ 2 := by
  have key : (1 + u) * (a * C) - (1 - u) * (a⁻¹ * C) = (C / a) * ((1 + u) * a ^ 2 - (1 - u)) := by
    field_simp
  have hp : 0 < C / a := div_pos hC ha
  constructor
  · intro h
    have h' : 0 ≤ (C / a) * ((1 + u) * a ^ 2 - (1 - u)) := by rw [← key]; linarith
    have := (mul_nonneg_iff_of_pos_left hp).1 h'
    linarith
  · intro h
    have : 0 ≤ (C / a) * ((1 + u) * a ^ 2 - (1 - u)) := mul_nonneg hp.le (by linarith)
    linarith [key]

section Main

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)]

attribute [local instance] hAct

theorem Kz_eq1 {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (x y : HFace H m) :
    Kz H γ E x y = Real.exp (γ * overlap H x y) * Real.exp (E x + E y) := by
  unfold Kz; rw [← Real.exp_add]; congr 1; ring

theorem Kz_eq2 {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) (x y : HFace H m) :
    Kz H γ E x (flipH H m y) = (Real.exp (γ * overlap H x y))⁻¹ * Real.exp (E x + E y) := by
  rw [Kz_flip H γ E hE, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring

/-- **The exact window.** For the one-step temporal-gauge kernel `Kz` on a face of `m` links over any subgroup
`H ∋ −1` of `SU(2)`, with any flip-invariant spatial energy `E` and `γ ≥ 0`, the `N = 2` sector certificate at factor
`u ∈ [0,1]` holds **iff** `(1 − u) e^{4γm} ≤ 1 + u`, i.e. `tanh(2γm) ≤ u`. The extremal pair is `x = y = 1`. -/
theorem twistCert_Kz_iff {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    twistCertN 2 (Kz H γ E) 1 u ↔ (1 - u) * Real.exp (4 * γ * m) ≤ 1 + u := by
  rw [twistCertN_two_iff]
  have hpair : ∀ x y : HFace H m, ((1 - u) * Kz H γ E x y ≤ (1 + u) * Kz H γ E x ((1 : ZMod 2) +ᵥ y) ∧
      (1 - u) * Kz H γ E x ((1 : ZMod 2) +ᵥ y) ≤ (1 + u) * Kz H γ E x y) ↔
      ((1 - u) * Real.exp (2 * (γ * overlap H x y)) ≤ 1 + u ∧
        (1 - u) ≤ (1 + u) * Real.exp (2 * (γ * overlap H x y))) := by
    intro x y
    rw [one_vadd_eq, Kz_eq1, Kz_eq2 H γ E hE]
    have ha := Real.exp_pos (γ * overlap H x y)
    have hC := Real.exp_pos (E x + E y)
    have e2 : Real.exp (γ * overlap H x y) ^ 2 = Real.exp (2 * (γ * overlap H x y)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [cond1 u _ _ ha hC, cond2 u _ _ ha hC, e2]
  simp_rw [hpair]
  constructor
  · intro h
    have := (h (fun _ => 1) (fun _ => 1))
    rw [overlap_one] at this
    have e : 2 * (γ * (2 * (m : ℝ))) = 4 * γ * m := by ring
    rw [e] at this
    exact this.1
  · intro hQ x y
    have hS := abs_le.1 (abs_overlap_le H x y)
    have hup : 2 * (γ * overlap H x y) ≤ 4 * γ * m := by nlinarith [hS.2]
    have hlo : -(4 * γ * m) ≤ 2 * (γ * overlap H x y) := by nlinarith [hS.1]
    refine ⟨?_, ?_⟩
    · calc (1 - u) * Real.exp (2 * (γ * overlap H x y)) ≤ (1 - u) * Real.exp (4 * γ * m) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hup) (by linarith)
        _ ≤ 1 + u := hQ
    · have hQpos := Real.exp_pos (4 * γ * m)
      set R := Real.exp (2 * (γ * overlap H x y)) with hR
      set Q := Real.exp (4 * γ * m) with hQdef
      have hRQ : 1 ≤ R * Q := by
        rw [hR, hQdef, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have h1 : (1 + u) * 1 ≤ (1 + u) * (R * Q) := mul_le_mul_of_nonneg_left hRQ (by linarith)
      have h2 : (1 - u) * Q ≤ ((1 + u) * R) * Q := by nlinarith
      exact le_of_mul_le_mul_right h2 hQpos

end Main



/-! ## 4. Cutoff families, the card, `Z₂`, thickness, and the spatial plaquette energy -/

section Family

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)]

attribute [local instance] hAct

/-- `2 · artanh u`, the largest `4γm` the window at factor `u` allows. -/
def theta (u : ℝ) : ℝ := Real.log ((1 + u) / (1 - u))

theorem win_iff {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (t : ℝ) :
    (1 - u) * Real.exp t ≤ 1 + u ↔ t ≤ theta u := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < (1 + u) / (1 - u) := div_pos (by linarith) h1
  unfold theta
  rw [Real.le_log_iff_exp_le h2, le_div_iff₀ h1, mul_comm]

theorem ratio_sqrt : (1 + (√2 - 1)) / (1 - (√2 - 1)) = 1 + √2 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < 2 - √2 := by
    have : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  rw [div_eq_iff (by linarith)]
  nlinarith

theorem theta_sqrt : theta (√2 - 1) = Real.log (1 + √2) := by
  unfold theta; rw [ratio_sqrt]

theorem sqrt_sub_one_lt : √2 - 1 < 1 := by
  have : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2, Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  linarith

/-- The kernel family: cutoff `i` has a face of `m i` links, timelike coupling `γ i`, spatial energy `E i`. -/
def KhFam (m : ℕ → ℕ) (γ : ℕ → ℝ) (E : ∀ i, HFace H (m i) → ℝ) :
    ∀ i, HFace H (m i) → HFace H (m i) → ℝ := fun i => Kz H (γ i) (E i)

/-- **Uniform window, exactly.** A uniform factor `u < 1` for the whole family holds iff `4 γ_i m_i ≤ theta u` for every
cutoff `i`. -/
theorem uniform_iff (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∀ i, twistCertN 2 (KhFam H m γ E i) 1 u) ↔ ∀ i, 4 * (γ i * m i) ≤ theta u := by
  refine forall_congr' fun i => ?_
  rw [KhFam, twistCert_Kz_iff H (hγ i) (E i) (hE i) hu0 hu1.le, win_iff hu0 hu1]
  constructor <;> intro h <;> linarith

/-- **`HandoverSide` for the family iff `4 γ_i m_i ≤ log(1+√2)` at every cutoff.** -/
theorem handoverSide_iff (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) :
    @HandoverSide 2 _ ℕ (fun i => HFace H (m i)) (fun i => hAct H (m i)) (KhFam H m γ E) ↔
      ∀ i, 4 * (γ i * m i) ≤ Real.log (1 + √2) := by
  have hu0 : 0 ≤ √2 - 1 := by have := Real.one_lt_sqrt_two; linarith
  have hone : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
  rw [← theta_sqrt, ← uniform_iff H m γ hγ E hE hu0 sqrt_sub_one_lt]
  unfold HandoverSide
  constructor
  · intro h i; exact h i 1 one_ne_zero
  · intro h i e he; rw [hone e he]; exact h i

/-- **No uniform `u < 1` unless `γ_i m_i` is bounded.** If the face grows (`γ_i m_i` unbounded, in particular `γ`
constant and `m_i → ∞`), the family has no uniform factor `u < 1`, for any spatial energy. -/
theorem not_uniform (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hunb : ∀ B : ℝ, ∃ i, B < γ i * m i) : ¬ ∀ i, twistCertN 2 (KhFam H m γ E i) 1 u := by
  intro h
  rw [uniform_iff H m γ hγ E hE hu0 hu1] at h
  obtain ⟨i, hi⟩ := hunb (theta u / 4)
  have := h i
  linarith

/-- Strengthening: `(1 − u)(1 + 4γm) ≤ 1 + u`, i.e. `γ m ≤ u / (2 (1 − u))`, for any uniform `u`. -/
theorem uniform_bound_linear (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h : ∀ i, twistCertN 2 (KhFam H m γ E i) 1 u) (i : ℕ) : γ i * m i ≤ u / (2 * (1 - u)) := by
  have h1 := (twistCert_Kz_iff H (hγ i) (E i) (hE i) hu0 hu1.le).1 (h i)
  have h2 := Real.add_one_le_exp (4 * γ i * m i)
  have h3 : 0 < 1 - u := by linarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h3.le]

/-- **The card, from the exact window.** -/
theorem card_of_window [Fintype H] (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) (hwin : ∀ i, 4 * (γ i * m i) ≤ Real.log (1 + √2))
    (d : ℕ) (hd0 : 0 < d) (hd : d ≤ 14) :
    V9YM.Concl (reducedInput (Ff := fun i => HFace H (m i)) (KhFam H m γ E)
      (fun i x y => Kz_pos H _ _ x y |>.le) (fun i => Kz_centreSym H (γ i) (E i) (hE i)) d hd0 hd
      (fun _ => ⟨0, ⟨1, one_ne_zero⟩, fun _ => 1, fun _ => 1⟩)) :=
  card_of_factor (Xf := fun i => HFace H (m i)) (fun _ => id) (fun _ => Function.surjective_id) (fun _ _ _ => rfl)
    (KhFam H m γ E) (fun i x y => (Kz_pos H _ _ x y).le) (fun i => Kz_centreSym H (γ i) (E i) (hE i))
    ((handoverSide_iff H m γ hγ E hE).2 hwin) d hd0 hd _

/-- **Thickness, the proved (weak) direction.** `n + 1` slabs: factor at most `uMin^(n+1)`, `uMin = tanh(2γm)`. -/
def uMin (γ : ℝ) (m : ℕ) : ℝ := (Real.exp (4 * γ * m) - 1) / (Real.exp (4 * γ * m) + 1)

theorem uMin_bounds {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) : 0 ≤ uMin γ m ∧ uMin γ m < 1 := by
  have h1 : 1 ≤ Real.exp (4 * γ * m) := Real.one_le_exp (by positivity)
  unfold uMin
  have hp : 0 < Real.exp (4 * γ * m) + 1 := by linarith
  constructor
  · exact div_nonneg (by linarith) hp.le
  · rw [div_lt_one hp]; linarith

theorem thick_bound [Fintype H] {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) (n : ℕ) :
    twistCertN 2 (kpow (Kz H γ E) n) 1 (uMin γ m ^ (n + 1)) := by
  obtain ⟨h0, h1⟩ := uMin_bounds hγ m
  have hQ := Real.exp_pos (4 * γ * m)
  have hcert : twistCertN 2 (Kz H γ E) 1 (uMin γ m) := by
    rw [twistCert_Kz_iff H hγ E hE h0 h1.le]
    unfold uMin
    have hp : 0 < Real.exp (4 * γ * m) + 1 := by linarith
    apply le_of_eq
    field_simp
    ring
  exact twistCertN_kpow (Kz_centreSym H γ E hE) hcert n

end Family

/-! ## 5. The spatial Wilson plaquette energy is flip-invariant -/

def plaq (a b c d : SU2) : ℝ := (Matrix.trace ((a : M2) * (b : M2) * (c : M2)ᴴ * (d : M2)ᴴ)).re

theorem plaq_flip (a b c d : SU2) : plaq (zNeg * a) (zNeg * b) (zNeg * c) (zNeg * d) = plaq a b c d := by
  unfold plaq
  simp only [coe_mul_su2, coe_zNeg]
  simp

section Plaq

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)]

/-- Spatial Wilson energy `c Σ_p Re tr(U_{p0} U_{p1} U_{p2}† U_{p3}†)` over a set of 4-link plaquettes. -/
def Espat {m : ℕ} (c : ℝ) (P : Finset (Fin 4 → Fin m)) (x : HFace H m) : ℝ :=
  c * ∑ p ∈ P, plaq (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3))

theorem Espat_flip {m : ℕ} (c : ℝ) (P : Finset (Fin 4 → Fin m)) (x : HFace H m) :
    Espat H c P (flipH H m x) = Espat H c P x := by
  unfold Espat
  refine congrArg (c * ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact plaq_flip _ _ _ _

end Plaq

/-! ## 6. `Z₂ = {1, −1}` as a concrete finite subgroup -/

def H2 : Subgroup SU2 where
  carrier := {1, zNeg}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [zNeg_mul_self]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rcases ha with rfl | rfl
    · simp
    · right; exact inv_eq_of_mul_eq_one_right zNeg_mul_self

instance : Fact (zNeg ∈ H2) := ⟨Or.inr rfl⟩

instance : Fintype H2 :=
  haveI : Finite H2 := inferInstanceAs (Finite ↥({1, zNeg} : Set SU2))
  Fintype.ofFinite _


/-! ## 7. Instances -/

section Instances

open V9YM.Pipeline

attribute [local instance] hAct

/-- **`SU(2)` itself** (`H = ⊤`, the compact, non-finite face space): the exact window, no `Fintype` needed. -/
instance : Fact (zNeg ∈ (⊤ : Subgroup SU2)) := ⟨Subgroup.mem_top _⟩

theorem su2_one_step_window (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i)
    (E : ∀ i, HFace (⊤ : Subgroup SU2) (m i) → ℝ) (hE : ∀ i y, E i (flipH ⊤ (m i) y) = E i y) :
    @HandoverSide 2 _ ℕ (fun i => HFace (⊤ : Subgroup SU2) (m i)) (fun i => hAct ⊤ (m i)) (KhFam ⊤ m γ E) ↔
      ∀ i, 4 * (γ i * m i) ≤ Real.log (1 + √2) :=
  handoverSide_iff ⊤ m γ hγ E hE

theorem exp_half_lt : Real.exp (1 / 2) < 1 + √2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : (1 + √2) ^ 2 = 3 + 2 * √2 := by nlinarith
  have h4 : (1.4 : ℝ) ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have h5 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith [h1, h2, h3, h4]

/-- **A concrete `Z₂` instance of the card.** `γ = 1/80` at every cutoff, a face of `m = 10` links at every cutoff,
arbitrary flip-invariant spatial energy: `HandoverSide` holds and the card's conclusion follows (`d = 7`). -/
theorem Z2_card_instance (E : ∀ _ : ℕ, HFace H2 10 → ℝ) (hE : ∀ i y, E i (flipH H2 10 y) = E i y) :
    V9YM.Concl (reducedInput (Ff := fun i => HFace H2 ((fun _ : ℕ => 10) i))
      (KhFam H2 (fun _ => 10) (fun _ => (1 / 80 : ℝ)) E)
      (fun i x y => (Kz_pos H2 _ _ x y).le)
      (fun i => Kz_centreSym H2 _ (E i) (hE i)) 7 (by norm_num) (by norm_num)
      (fun _ => ⟨0, ⟨1, one_ne_zero⟩, fun _ => 1, fun _ => 1⟩)) := by
  refine card_of_window H2 (fun _ => 10) (fun _ => (1 / 80 : ℝ)) (fun _ => by norm_num) E hE ?_ 7 (by norm_num) (by norm_num)
  intro i
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : 4 * ((1 / 80 : ℝ) * ((fun _ : ℕ => 10) i : ℕ)) = 1 / 2 := by norm_num
  rw [this]
  exact exp_half_lt.le

/-- No `Z₂` family with constant coupling and growing face has a uniform `u < 1`. -/
theorem Z2_not_uniform (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (m : ℕ → ℕ) (hm : ∀ M : ℕ, ∃ i, M ≤ m i)
    (E : ∀ i, HFace H2 (m i) → ℝ) (hE : ∀ i y, E i (flipH H2 (m i) y) = E i y) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ¬ ∀ i, twistCertN 2 (KhFam H2 m (fun _ => γ₀) E i) 1 u := by
  refine not_uniform H2 m (fun _ => γ₀) (fun _ => hγ₀.le) E hE hu0 hu1 ?_
  intro B
  obtain ⟨i, hi⟩ := hm ⌈B / γ₀⌉₊.succ
  refine ⟨i, ?_⟩
  have h1 : B / γ₀ < (m i : ℝ) := by
    have := Nat.le_ceil (B / γ₀)
    have h2 : ((⌈B / γ₀⌉₊.succ : ℕ) : ℝ) ≤ m i := by exact_mod_cast hi
    push_cast at h2
    linarith
  have := (div_lt_iff₀ hγ₀).1 h1
  linarith

end Instances

end V9YM.Pipeline

#print axioms V9YM.Pipeline.twistCert_Kz_iff
#print axioms V9YM.Pipeline.uniform_iff
#print axioms V9YM.Pipeline.handoverSide_iff
#print axioms V9YM.Pipeline.not_uniform
#print axioms V9YM.Pipeline.uniform_bound_linear
#print axioms V9YM.Pipeline.card_of_window
#print axioms V9YM.Pipeline.thick_bound
#print axioms V9YM.Pipeline.Espat_flip
#print axioms V9YM.Pipeline.Z2_card_instance
#print axioms V9YM.Pipeline.Z2_not_uniform
#print axioms V9YM.Pipeline.su2_one_step_window
