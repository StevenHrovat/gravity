/- Scratch probe 2 (throwaway): (a) anchor the act-carrier to Mathlib's real degree map, which
excludes the trivial-H vacuity; (b) DEFINE the describable side by Deligne's circle model instead of
taking it free, so `FaithfulPos.hH` becomes definitional. -/
import Mathlib
import ProofPhase.Unified.HodgeAPI

open AlgebraicGeometry CategoryTheory

namespace Scope2
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- Mathlib's pushforward to the base point, as an additive map (same as Probe1's `deg`). -/
noncomputable def deg (π : X ⟶ Spec (CommRingCat.of K)) [QuasiCompact π] [CompactSpace X]
    (pt : Spec (CommRingCat.of K)) : AlgebraicCycle X ℚ →+ ℚ where
  toFun c := AlgebraicCycle.map π (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) c pt
  map_zero' := by simp [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  map_add' a b := by
    simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_mul]
    have fin : ∀ c : AlgebraicCycle X ℚ, (Set.univ ∩ Function.support c).Finite := fun c =>
      c.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ
    apply finsum_mem_add_distrib'
    · exact (fin a).subset (fun x hx => ⟨trivial, fun h => hx.2 (by simp [h])⟩)
    · exact (fin b).subset (fun x hx => ⟨trivial, fun h => hx.2 (by simp [h])⟩)

open scoped Classical in
theorem deg_single (π : X ⟶ Spec (CommRingCat.of K)) [QuasiCompact π] [CompactSpace X]
    (pt : Spec (CommRingCat.of K)) (x : X) (hx : π x = pt) :
    deg π pt (Function.locallyFinsuppWithin.single x 1) = π.residueDegree x := by
  simp only [deg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AlgebraicCycle.map,
    Function.locallyFinsupp.map_apply, AlgebraicCycle.mapCoeff]
  rw [finsum_eq_single _ x (fun y hy => by simp [Function.locallyFinsuppWithin.single_apply, hy])]
  simp [hx]

/-- **Anchored top-degree carrier**: the act `cl` lands in a slot `Htop` (= `H^{2n}(X,ℚ)`), and the
trace `∫_X` composed with `cl` must equal Mathlib's real degree map. -/
structure AnchoredTop (X : Scheme.{u}) (K : Type u) [Field K] where
  π : X ⟶ Spec (CommRingCat.of K)
  [qc : QuasiCompact π]
  cpt : CompactSpace X
  pt : Spec (CommRingCat.of K)
  Htop : Type
  [acg : AddCommGroup Htop]
  cl : AlgebraicCycle X ℚ →+ Htop
  trace : Htop →+ ℚ
  anchor : ∀ c, trace (cl c) = @deg X K _ π qc cpt pt c

attribute [instance] AnchoredTop.qc AnchoredTop.acg

/-- **The anchor kills the trivial-cohomology vacuity**: a point of nonzero degree forces
`Htop` to be nontrivial and `cl` to be nonzero. (A free `Input` could take `V = 0`.) -/
theorem AnchoredTop.nontrivial (A : AnchoredTop X K) (x : X) (hx : A.π x = A.pt)
    (hd : A.π.residueDegree x ≠ 0) : Nontrivial A.Htop := by
  classical
  have := A.cpt
  refine ⟨⟨A.cl (Function.locallyFinsuppWithin.single x 1), 0, fun h => hd ?_⟩⟩
  have := A.anchor (Function.locallyFinsuppWithin.single x 1)
  rw [h, map_zero, deg_single _ _ x hx] at this
  exact_mod_cast this.symm

/-! ## (b) the describable side defined, not free -/

open ProofPhase.Hodge in
/-- Hodge-side carrier: rational `H`, a comparison `ι : H → H_ℝ` and a polarised Hodge structure on
`H_ℝ` (D6's circle model). The Hodge classes are DEFINED as `ι⁻¹(circle-fixed)`, i.e. Deligne. -/
structure HSCarrier where
  H : Type
  [acg : AddCommGroup H]
  [mod : Module ℚ H]
  HR : Type
  [acgR : AddCommGroup HR]
  [modR : Module ℝ HR]
  [modQR : Module ℚ HR]
  P : PolHS HR
  ι : H →+ HR
  hι : Function.Injective ι
  Q : LinearMap.BilinForm ℚ H
  symm : ∀ x y, Q x y = Q y x
  hQ : ∀ x y, (Q x y : ℝ) = P.Q (ι x) (ι y)

attribute [instance] HSCarrier.acg HSCarrier.mod HSCarrier.acgR HSCarrier.modR HSCarrier.modQR

/-- Deligne's definition, as a ℚ-submodule (preimage of the circle-fixed ℝ-subspace). -/
def HSCarrier.hodge (C : HSCarrier) : Submodule ℚ C.H where
  carrier := {x | C.ι x ∈ C.P.hodge}
  add_mem' := by intro a b ha hb; simpa [map_add] using C.P.hodge.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro q x hx
    show C.ι (q • x) ∈ C.P.hodge
    have : C.ι (q • x) = (q : ℝ) • C.ι x := by
      rw [Rat.cast_smul_eq_qsmul ℝ q (C.ι x)]
      exact map_rat_smul C.ι q x
    rw [this]; exact C.P.hodge.smul_mem _ hx

/-- Hodge–Riemann positivity on the DEFINED Hodge classes: proved, no slot. -/
theorem HSCarrier.hodge_pos (C : HSCarrier) {x : C.H} (hx : x ∈ C.hodge) (h0 : x ≠ 0) :
    0 < C.Q x x := by
  have : (C.Q x x : ℝ) > 0 := by
    have h1 : C.ι x ≠ 0 := fun h => h0 (C.hι (h.trans (map_zero C.ι).symm))
    rw [C.hQ]; exact C.P.hodge_pos hx h1
  exact_mod_cast this

end Scope2

#print axioms Scope2.AnchoredTop.nontrivial
#print axioms Scope2.HSCarrier.hodge_pos
