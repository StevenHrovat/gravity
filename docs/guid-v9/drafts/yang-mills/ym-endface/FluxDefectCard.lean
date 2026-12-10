import FluxDefect

open ProofPhase.Unified ProofPhase.API V9YM V9YM.EndFace V9YM.Pipeline V9YM.GenCard V9YM.Flux V9YM.Defect
open Attempts.R4.Layer
open scoped Matrix Classical
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.DefectCard

/-- The input of the defect-label card: a `FluxInput` (`N = 2`, the closed thick slab kernels `Kh i`), a family of involutions
`σ i` (partial flips on the defect support), a perimeter-law constant `τ` and a perimeter bound `P₀ ≥ P i`. -/
structure DefectInput extends FluxInput where
  σ : ∀ i, Xf i ≃ Xf i
  τ : ℝ
  P : ι → ℝ
  P₀ : ℝ
  τ_nonneg : 0 ≤ τ
  P_le : ∀ i, P i ≤ P₀
  u₁_eq : u₁ = tb τ P₀

instance (I : DefectInput) (i : I.ι) : Fintype (I.Xf i) := I.fin i
instance (I : DefectInput) (i : I.ι) : AddAction (ZMod 2) (I.Xf i) := I.act i

/-- **The one open step, named: the `'t Hooft loop` obeys the perimeter law, and carries the flux sector.**
(a) perimeter law: `Z_σ ≥ e^{−τ P_i} Z > 0` for the defect on the slab `i`;
(b) dominance: `‖Z_e(x,y)‖ ≤ C · (defect ratio) · Z_0(x,y)` for all end faces. -/
def DefectChannel (I : DefectInput) : Prop :=
  (∀ i, 0 < Zper (Matrix.of (I.Kh i)) 1 ∧
      Real.exp (-(I.τ * I.P i)) * Zper (Matrix.of (I.Kh i)) 1 ≤ Ztw (Matrix.of (I.Kh i)) (I.σ i) 1) ∧
  (∀ i (e : ZMod 2), e ≠ 0 → ∀ x y,
      ‖secN (I.Kh i) e x y‖ ≤ I.C * defectRatio (Matrix.of (I.Kh i)) (I.σ i) 1 * sec0N 2 (I.Kh i) x y)

theorem defectChannel_concl (I : DefectInput) (h : DefectChannel I) : V9YM.Concl I.toFluxInput.toInput := by
  refine card_of_label I.toFluxInput.toInput
    (fun (i : I.ι) => defectRatio (Matrix.of (I.Kh i)) (I.σ i) 1) I.C_pos.le ?_ h.2
    (mul_pos I.C_pos I.u₁_pos) I.hdu
  intro (i : I.ι)
  rw [I.u₁_eq]
  exact (defectRatio_le_tb _ _ _ (h.1 i).1 (h.1 i).2).trans (tb_mono I.τ_nonneg (I.P_le i))

/-- **The v9 Yang–Mills card on the defect label.** Open step: `DefectChannel` (perimeter law + dominance). -/
def defectCard : Problem where
  name := "Yang-Mills v9 (defect label): the 't Hooft loop obeys the perimeter law and carries the flux sector"
  Input := DefectInput
  Open I := OpenStep "DefectChannel: (a) Z_σ ≥ e^{−τ P_i} Z; (b) ‖Z_e(x,y)‖ ≤ C · defectRatio · Z_0(x,y)" (DefectChannel I)
  Concl I := V9YM.Concl I.toFluxInput.toInput
  proved I h := defectChannel_concl I h

theorem defectCard_holds (I : DefectInput) (h : DefectChannel I) : V9YM.Concl I.toFluxInput.toInput := defectCard.holds I h

end V9YM.DefectCard

#print axioms V9YM.DefectCard.defectChannel_concl
#print axioms V9YM.DefectCard.defectCard_holds
