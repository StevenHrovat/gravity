/- Scratch probe (throwaway, not part of the card): a vAPI-style cycle-class act-carrier over
Mathlib's real `AlgebraicCycle`, plus one genuinely-built instance (top degree, the degree map
via Mathlib's own `AlgebraicCycle.map`). -/
import Mathlib
import ProofPhase.Unified.HodgeAPI

open AlgebraicGeometry CategoryTheory

namespace Scope
universe u
variable {X : Scheme.{u}}

/-- Cycles supported on points of codimension exactly `p` (Mathlib's `Order.coheight`, the notion
`AlgebraicGeometry.Scheme.ord` already uses for codimension 1). -/
def cyclesCodim (X : Scheme.{u}) (p : ℕ∞) : AddSubgroup (AlgebraicCycle X ℚ) where
  carrier := {c | ∀ x, c x ≠ 0 → Order.coheight x = p}
  add_mem' := by
    intro a b ha hb x hx
    by_cases h : a x = 0
    · exact hb x (by simpa [h] using hx)
    · exact ha x h
  zero_mem' := by intro x hx; simp at hx
  neg_mem' := by intro a ha x hx; exact ha x (by simpa using hx)

/-- **The act-carrier** (vAPI shape): one act `cl : cycle ↦ class` from the REAL Mathlib cycle
group into a cohomology slot `H` (= `H^{2p}(X,ℚ)`, NOT in Mathlib, hence a slot), with the
describable side `hodge` and the one classical fact as a named hypothesis. -/
structure Carrier (X : Scheme.{u}) where
  H : Type
  [acg : AddCommGroup H]
  [mod : Module ℚ H]
  p : ℕ
  cl : AlgebraicCycle X ℚ →+ H
  hodge : Submodule ℚ H
  cl_hodge : ProofPhase.API.External "the cycle class of a codim-p cycle is a rational (p,p) class"
    (∀ c ∈ cyclesCodim X p, cl c ∈ hodge)

attribute [instance] Carrier.acg Carrier.mod

/-- The exists side is no longer free: it is DEFINED as the ℚ-span of the image of the act. -/
def Carrier.alg (C : Carrier X) : Submodule ℚ C.H :=
  Submodule.span ℚ (C.cl '' (cyclesCodim X C.p))

theorem Carrier.alg_le (C : Carrier X) : C.alg ≤ C.hodge :=
  Submodule.span_le.mpr (by rintro _ ⟨c, hc, rfl⟩; exact C.cl_hodge c hc)

/-- O1 for this carrier: every Hodge class is in the span of the image of `cl` on codim-p cycles. -/
def Carrier.HodgeConj (C : Carrier X) : Prop := C.hodge ≤ C.alg

/-- Feeds D6's existing card unchanged: `alg` is now derived from a real cycle group. -/
def Carrier.toInput (C : Carrier X) : ProofPhase.API.Hodge.Input where
  V := C.H
  hodge := C.hodge
  alg := C.alg
  alg_le := C.alg_le

theorem Carrier.open_iff (C : Carrier X) :
    ProofPhase.API.Hodge.HodgeConjecture C.toInput ↔ C.HodgeConj := Iff.rfl

/-! ## A genuinely-built act: the degree map (top degree), from Mathlib's own pushforward -/

section Degree
variable {K : Type u} [Field K] (π : X ⟶ Spec (CommRingCat.of K)) [QuasiCompact π]
  [CompactSpace X] (pt : Spec (CommRingCat.of K))

/-- `deg c` = coefficient at the point of `Spec K` of Mathlib's pushforward `π_* c`;
i.e. `∑ c(x) · [κ(x):K]` (Stacks 02R3 weights). -/
noncomputable def deg : AlgebraicCycle X ℚ →+ ℚ where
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
theorem deg_single (x : X) (hx : π x = pt) :
    deg π pt (Function.locallyFinsuppWithin.single x 1) = π.residueDegree x := by
  simp only [deg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AlgebraicCycle.map,
    Function.locallyFinsupp.map_apply, AlgebraicCycle.mapCoeff]
  rw [finsum_eq_single _ x (fun y hy => by simp [Function.locallyFinsuppWithin.single_apply, hy])]
  simp [hx]

open scoped Classical in
theorem deg_span_top (x : X) (hx : π x = pt) (hd : π.residueDegree x ≠ 0) (p : ℕ)
    (hp : Order.coheight x = p) :
    Submodule.span ℚ ((deg π pt) '' (cyclesCodim X p)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro q _
  have hmem : Function.locallyFinsuppWithin.single x (1 : ℚ) ∈ cyclesCodim X p := by
    intro y hy
    by_cases h : y = x
    · subst h; exact hp
    · simp [Function.locallyFinsuppWithin.single_apply, h] at hy
  have h1 : (π.residueDegree x : ℚ) ∈ Submodule.span ℚ ((deg π pt) '' (cyclesCodim X p)) :=
    Submodule.subset_span ⟨_, hmem, deg_single π pt x hx⟩
  have hne : (π.residueDegree x : ℚ) ≠ 0 := by exact_mod_cast hd
  have := Submodule.smul_mem _ (q / π.residueDegree x) h1
  simpa [smul_eq_mul, div_mul_cancel₀ q hne] using this

/-- The top-degree carrier, assembled: `H = ℚ`, act = real degree map, everything Hodge. -/
noncomputable def topCarrier (p : ℕ) : Carrier X where
  H := ℚ
  p := p
  cl := deg π pt
  hodge := ⊤
  cl_hodge := fun _ _ => Submodule.mem_top

theorem topCarrier_hodge (x : X) (hx : π x = pt) (hd : π.residueDegree x ≠ 0) (p : ℕ)
    (hp : Order.coheight x = p) : (topCarrier π pt p).HodgeConj := by
  show (⊤ : Submodule ℚ ℚ) ≤ Submodule.span ℚ ((deg π pt) '' (cyclesCodim X p))
  rw [deg_span_top π pt x hx hd p hp]

end Degree
end Scope

#print axioms Scope.topCarrier_hodge
#print axioms Scope.Carrier.open_iff
