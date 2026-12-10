import Pipeline
import Running
import GenCard
import Attempts.R4.LayerSector
import ProofPhase.Crossover.HandOver

open ProofPhase.Unified ProofPhase.API V9YM V9YM.EndFace V9YM.Pipeline V9YM.GenCard
open Attempts.R4.Layer
open scoped Matrix Classical
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.Flux

/-! ## 1. The single global flux ratio of a slab (the repo's `Zper`, `Ztw`, `Zsec`, one period) -/

section General

variable {Y : Type*} [Fintype Y] [AddAction (ZMod 2) Y]

/-- The centre flip as a permutation. -/
def sig : Y ≃ Y := AddAction.toPerm (1 : ZMod 2)

theorem sig_apply (y : Y) : (sig : Y ≃ Y) y = (1 : ZMod 2) +ᵥ y := rfl

/-- **The single-flux ratio** `Z_1 / Z_0` of the closed slab `K` (one period): the electric-flux partition function of the
sector `e = 1` over the vacuum sector, from the repo's `Zsec` (`Attempts/R4/LayerSector.lean:353`). One real number per
slab; no end-face data. `freeFlux = −log` of this (`:430`). -/
def fluxRatio (K : Y → Y → ℝ) : ℝ := Zsec (Matrix.of K) (sig : Y ≃ Y) (-1) 1 / Zsec (Matrix.of K) (sig : Y ≃ Y) 1 1

theorem Zper_one (K : Y → Y → ℝ) : Zper (Matrix.of K) 1 = ∑ x, K x x := by
  simp [Zper, Matrix.trace]

theorem Ztw_one (K : Y → Y → ℝ) : Ztw (Matrix.of K) (sig : Y ≃ Y) 1 = ∑ x, K x ((1 : ZMod 2) +ᵥ x) := by
  simp [Ztw, sig_apply]

/-- The single-flux ratio is `(Z − Z_tw) / (Z + Z_tw)` with `Z = tr K`, `Z_tw = Σ_x K(x, Ω x)`. -/
theorem fluxRatio_eq (K : Y → Y → ℝ) :
    fluxRatio K = (∑ x, K x x - ∑ x, K x ((1 : ZMod 2) +ᵥ x)) / (∑ x, K x x + ∑ x, K x ((1 : ZMod 2) +ᵥ x)) := by
  unfold fluxRatio Zsec
  rw [Zper_one, Ztw_one]
  generalize ∑ x, K x x = a
  generalize ∑ x, K x ((1 : ZMod 2) +ᵥ x) = b
  rw [div_div_div_cancel_right₀ (two_ne_zero)]
  ring_nf

/-- **The pointwise certificate implies the single-flux bound** (the diagonal is a sub-family of the end-face pairs). -/
theorem fluxRatio_le_of_cert (K : Y → Y → ℝ) {u : ℝ}
    (hpos : 0 < ∑ x, K x x + ∑ x, K x ((1 : ZMod 2) +ᵥ x)) (h : twistCertN 2 K 1 u) : fluxRatio K ≤ u := by
  rw [fluxRatio_eq, div_le_iff₀ hpos]
  have hs : ∑ x, (K x x - K x ((1 : ZMod 2) +ᵥ x)) ≤ ∑ x, u * (K x x + K x ((1 : ZMod 2) +ᵥ x)) :=
    Finset.sum_le_sum fun x _ => by
      have := ((twistCertN_two_iff K u).1 h x x).1
      linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

/-- **Flux dichotomy** (reusing `Crossover.handover_ratio`, HandOver.lean:38): for a slab with `0 < Z_tw < Z`, either the
twist ratio is at most `√2 − 1` (frozen branch) or the single-flux ratio is below `√2 − 1` (flux branch). -/
theorem flux_dichotomy (K : Y → Y → ℝ) (hT : 0 < ∑ x, K x ((1 : ZMod 2) +ᵥ x))
    (hlt : ∑ x, K x ((1 : ZMod 2) +ᵥ x) < ∑ x, K x x) :
    (∑ x, K x ((1 : ZMod 2) +ᵥ x)) / (∑ x, K x x) ≤ √2 - 1 ∨ fluxRatio K < √2 - 1 := by
  rw [fluxRatio_eq]
  exact ProofPhase.Crossover.handover_ratio hT hlt

end General

/-! ## 2. The flip-all kernel: the single flux ratio is exactly `uMin = tanh(2γm)` -/

section KzFlux

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)] [Fintype H]

attribute [local instance] hAct

theorem phi_self (g : SU2) : phi g g = 2 := by
  have h : (g : M2)ᴴ * (g : M2) = 1 := by
    have := Unitary.star_mul_self_of_mem (mem_ug g)
    rwa [Matrix.star_eq_conjTranspose] at this
  unfold phi
  rw [h]; simp

theorem overlap_self {m : ℕ} (x : HFace H m) : overlap H x x = 2 * m := by
  unfold overlap phiH
  simp [phi_self, mul_comm]

theorem Kz_diag {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (x : HFace H m) :
    Kz H γ E x x = Real.exp (2 * γ * m + 2 * E x) := by
  unfold Kz; rw [overlap_self]; congr 1; ring

theorem Kz_diag_flip {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) (x : HFace H m) :
    Kz H γ E x ((1 : ZMod 2) +ᵥ x) = Real.exp (-(2 * γ * m) + 2 * E x) := by
  rw [one_vadd_eq, Kz_flip H γ E hE, overlap_self]; congr 1; ring

theorem Ztw_Kz {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) :
    ∑ x, Kz H γ E x ((1 : ZMod 2) +ᵥ x) = Real.exp (-(4 * γ * m)) * ∑ x, Kz H γ E x x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Kz_diag_flip H γ E hE, Kz_diag, ← Real.exp_add]; congr 1; ring

theorem Zvac_Kz_pos {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) : 0 < ∑ x, Kz H γ E x x := by
  haveI : Nonempty (HFace H m) := ⟨fun _ => 1⟩
  exact Finset.sum_pos (fun x _ => Kz_pos H γ E x x) Finset.univ_nonempty

/-- **The single global flux ratio of the flip-all slab is `tanh(2γm)`, exactly, for every spatial energy** (`uMin`, 
Pipeline.lean): extensive in the face size `m`. The flip acts on all `m` links, so the flux sector costs `4γm`. -/
theorem fluxRatio_Kz {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) :
    fluxRatio (Kz H γ E) = uMin γ m := by
  rw [fluxRatio_eq, Ztw_Kz H γ E hE]
  have hZ := Zvac_Kz_pos H γ E
  generalize ∑ x, Kz H γ E x x = Z at hZ ⊢
  set q := Real.exp (-(4 * γ * m)) with hq
  set Q := Real.exp (4 * γ * m) with hQ
  have hqQ : q * Q = 1 := by rw [hq, hQ, ← Real.exp_add]; simp
  have hqpos : 0 < q := Real.exp_pos _
  have hQpos : 0 < Q := Real.exp_pos _
  unfold uMin
  rw [← hQ]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * Z) * hqQ

/-- **For the flip-all slab, the all-pairs window and the single-flux ratio are the same number.** -/
theorem twistCert_iff_fluxRatio {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ)
    (hE : ∀ y, E (flipH H m y) = E y) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    twistCertN 2 (Kz H γ E) 1 u ↔ fluxRatio (Kz H γ E) ≤ u := by
  rw [twistCert_Kz_iff H hγ E hE hu0 hu1, fluxRatio_Kz H hγ E hE]
  have hQ := Real.exp_pos (4 * γ * m)
  unfold uMin
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith


/-! ### the defect twist: flux on a support `S` of the face -/

/-- The kernel with a **defect twist on the link set `S`**: the timelike coupling on the links in `S` is reversed
(a vortex sheet meeting the face in the links `S`), `y` unchanged. -/
def Kdef {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (S : Finset (Fin m)) (x y : HFace H m) : ℝ :=
  Real.exp (γ * ∑ l, (if l ∈ S then -phiH H (x l) (y l) else phiH H (x l) (y l)) + E x + E y)

theorem sum_sign {m : ℕ} (S : Finset (Fin m)) :
    ∑ l : Fin m, (if l ∈ S then (-2 : ℝ) else 2) = 2 * m - 4 * S.card := by
  have : ∀ l : Fin m, (if l ∈ S then (-2 : ℝ) else 2) = 2 - 4 * (if l ∈ S then (1 : ℝ) else 0) := by
    intro l; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole]
  ring

theorem Kdef_diag {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (S : Finset (Fin m)) (x : HFace H m) :
    Kdef H γ E S x x = Real.exp (γ * (2 * m - 4 * S.card) + 2 * E x) := by
  unfold Kdef
  have : ∑ l, (if l ∈ S then -phiH H (x l) (x l) else phiH H (x l) (x l)) = ∑ l : Fin m, (if l ∈ S then (-2 : ℝ) else 2) :=
    Finset.sum_congr rfl fun l _ => by
      unfold phiH; rw [phi_self]
  rw [this, sum_sign]; congr 1; ring

theorem Zdef_eq {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (S : Finset (Fin m)) :
    ∑ x, Kdef H γ E S x x = Real.exp (-(4 * γ * S.card)) * ∑ x, Kz H γ E x x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Kdef_diag, Kz_diag, ← Real.exp_add]; congr 1; ring

theorem alg_uMin (Z γ : ℝ) (hZ : 0 < Z) (a : ℕ) :
    (Z - Real.exp (-(4 * γ * a)) * Z) / (Z + Real.exp (-(4 * γ * a)) * Z) = uMin γ a := by
  set q := Real.exp (-(4 * γ * a)) with hq
  set Q := Real.exp (4 * γ * a) with hQ
  have hqQ : q * Q = 1 := by rw [hq, hQ, ← Real.exp_add]; simp
  have hqpos : 0 < q := Real.exp_pos _
  have hQpos : 0 < Q := Real.exp_pos _
  unfold uMin
  rw [← hQ]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * Z) * hqQ

/-- **The single-flux ratio of a defect twist on `S` is `tanh(2γ|S|)`, exactly, for every spatial energy `E`**
(one time step). It depends on the support only through its cardinality; it is `m`-independent iff `|S|` is bounded. -/
theorem eflux_defect {m : ℕ} (γ : ℝ) (E : HFace H m → ℝ) (S : Finset (Fin m)) :
    (∑ x, Kz H γ E x x - ∑ x, Kdef H γ E S x x) / (∑ x, Kz H γ E x x + ∑ x, Kdef H γ E S x x) = uMin γ S.card := by
  rw [Zdef_eq]
  exact alg_uMin _ γ (Zvac_Kz_pos H γ E) S.card

end KzFlux

/-! ## 3. The two-part card: `FluxBranch` (one number) and `ChannelDominance` (the comparability constant) -/

section Card

variable {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod 2) (Xf i)]

/-- **(i) The flux branch**: the single global flux ratio of every cutoff slab is at most `u₁`. -/
def FluxBranch (Kh : ∀ i, Xf i → Xf i → ℝ) (u₁ : ℝ) : Prop := ∀ i, fluxRatio (Kh i) ≤ u₁

/-- **(ii) Single-channel dominance**: the flux sector `e ≠ 0` is carried by the single global flux channel, uniformly in
the end faces and the cutoff, up to a constant `C`: `‖Z_e(x,y)‖ ≤ C · (Z_1/Z_0) · Z_0(x,y)`. -/
def ChannelDominance (Kh : ∀ i, Xf i → Xf i → ℝ) (C : ℝ) : Prop :=
  ∀ i (e : ZMod 2), e ≠ 0 → ∀ x y, ‖secN (Kh i) e x y‖ ≤ C * fluxRatio (Kh i) * sec0N 2 (Kh i) x y

/-- **The one named open step** of the single-flux card. -/
def SingleChannel (Kh : ∀ i, Xf i → Xf i → ℝ) (C u₁ : ℝ) : Prop := FluxBranch Kh u₁ ∧ ChannelDominance Kh C

theorem handoverAt_of_singleChannel {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y) {C u₁ : ℝ}
    (hC : 0 ≤ C) (h : SingleChannel Kh C u₁) : HandoverAt 2 Kh (C * u₁) := by
  intro i e he x y
  refine (h.2 i e he x y).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.1 i) hC) (sec0N_nonneg (hK i) x y)

/-- **The converse direction of the flux branch**: the old end-face certificate (at `u`, sector `1`) already implies the
flux branch at `u` for each slab. The flux branch is therefore *weaker* than `HandoverAt`. -/
theorem fluxBranch_of_handoverAt {Kh : ∀ i, Xf i → Xf i → ℝ} {u : ℝ} (h : HandoverAt 2 Kh u)
    (hpos : ∀ i, 0 < ∑ x, Kh i x x + ∑ x, Kh i x ((1 : ZMod 2) +ᵥ x)) : FluxBranch Kh u :=
  fun i => fluxRatio_le_of_cert (Kh i) (hpos i) (h i 1 one_ne_zero)

/-- The input of the single-flux card: the v9 input at `N = 2`, plus the constants. -/
structure FluxInput where
  ι : Type
  Xf : ι → Type
  [fin : ∀ i, Fintype (Xf i)]
  [act : ∀ i, AddAction (ZMod 2) (Xf i)]
  Kh : ∀ i, Xf i → Xf i → ℝ
  Kh_nonneg : ∀ i x y, 0 ≤ Kh i x y
  Kh_sym : ∀ i, CentreSym 2 (Kh i)
  d : ℕ
  d_pos : 0 < d
  d_le : d ≤ 14
  chain : ℕ → Outside 2 Xf
  C : ℝ
  u₁ : ℝ
  C_pos : 0 < C
  u₁_pos : 0 < u₁
  hdu : (d : ℝ) * (C * u₁) ^ 3 < 1

attribute [instance] FluxInput.fin FluxInput.act

def FluxInput.toInput (I : FluxInput) : V9YM.Input where
  N := 2
  ι := I.ι
  Xf := I.Xf
  Kh := I.Kh
  Kh_nonneg := I.Kh_nonneg
  Kh_sym := I.Kh_sym
  d := I.d
  d_pos := I.d_pos
  d_le := I.d_le
  chain := I.chain

/-- **The v9 Yang-Mills card on the single global flux channel.** The one open step is `SingleChannel`. -/
def fluxCard : Problem where
  name := "Yang-Mills v9 (single flux): the root chain is the only carrier of the flux sector"
  Input := FluxInput
  Open I := OpenStep "SingleChannel: (i) Z_1/Z_0 ≤ u₁ for every cutoff slab; (ii) ‖Z_e(x,y)‖ ≤ C (Z_1/Z_0) Z_0(x,y) for all end faces"
    (SingleChannel I.Kh I.C I.u₁)
  Concl I := V9YM.Concl I.toInput
  proved I h :=
    card_holds_at I.toInput (mul_pos I.C_pos I.u₁_pos) (handoverAt_of_singleChannel I.Kh_nonneg I.C_pos.le h) I.hdu

/-- The card read once. -/
theorem fluxCard_holds (I : FluxInput) (h : SingleChannel I.Kh I.C I.u₁) : V9YM.Concl I.toInput :=
  fluxCard.holds I h

attribute [local instance] hAct

/-- **In the flip-all model, channel dominance holds with `C = 1`** (the pair sup *is* the global flux ratio), while the flux
branch is what carries the `m`-extensive `tanh(2γm)`: the failure lives entirely in (i). -/
theorem Kz_dominance (H : Subgroup SU2) [Fact (zNeg ∈ H)] [Fintype H] {ι : Type} (m : ι → ℕ) (γ : ι → ℝ)
    (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ) (hE : ∀ i y, E i (flipH H (m i) y) = E i y) :
    ChannelDominance (Xf := fun i => HFace H (m i)) (fun i => Kz H (γ i) (E i)) 1 := by
  intro i e he x y
  have hu0 : 0 ≤ uMin (γ i) (m i) := by
    unfold uMin
    have := Real.exp_pos (4 * γ i * (m i))
    have h1 : 1 ≤ Real.exp (4 * γ i * (m i)) := Real.one_le_exp (by have := hγ i; positivity)
    apply div_nonneg <;> linarith
  have hu1 : uMin (γ i) (m i) ≤ 1 := by
    unfold uMin
    have := Real.exp_pos (4 * γ i * (m i))
    rw [div_le_one (by linarith)]; linarith
  have hfr := fluxRatio_Kz H (hγ i) (E i) (hE i)
  have hc : twistCertN 2 (Kz H (γ i) (E i)) 1 (fluxRatio (Kz H (γ i) (E i))) :=
    (twistCert_iff_fluxRatio H (hγ i) (E i) (hE i) (by rw [hfr]; exact hu0) (by rw [hfr]; exact hu1)).2 le_rfl
  have he1 : e = 1 := by
    revert e; decide
  subst he1
  have := hc x y
  simpa using this

end Card

end V9YM.Flux

#print axioms V9YM.Flux.eflux_defect
#print axioms V9YM.Flux.handoverAt_of_singleChannel
#print axioms V9YM.Flux.fluxBranch_of_handoverAt
#print axioms V9YM.Flux.fluxCard_holds
#print axioms V9YM.Flux.Kz_dominance
#print axioms V9YM.Flux.flux_dichotomy
#print axioms V9YM.Flux.fluxRatio_Kz
#print axioms V9YM.Flux.twistCert_iff_fluxRatio
