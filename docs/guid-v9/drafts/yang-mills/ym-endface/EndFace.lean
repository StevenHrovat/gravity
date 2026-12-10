import V9YM.Card
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# GUID v9 / Yang-Mills: finite end-face reduction (scratch, not part of the repo)
-/

open ProofPhase.Unified

noncomputable section

namespace V9YM.EndFace

variable {N : ℕ} [NeZero N]

/-! ## 1. Equivariant factoring through a finite face space -/

section Factor

variable {X Y F G : Type*} [AddAction (ZMod N) Y] [AddAction (ZMod N) G]

theorem secN_factor (π : X → F) (ρ : Y → G) (hρ : ∀ (k : ZMod N) y, ρ (k +ᵥ y) = k +ᵥ ρ y)
    (K : F → G → ℝ) (e : ZMod N) (x : X) (y : Y) :
    secN (fun x y => K (π x) (ρ y)) e x y = secN K e (π x) (ρ y) := by
  unfold secN
  simp only [hρ]

theorem sec0N_factor (π : X → F) (ρ : Y → G) (hρ : ∀ (k : ZMod N) y, ρ (k +ᵥ y) = k +ᵥ ρ y)
    (K : F → G → ℝ) (x : X) (y : Y) :
    sec0N N (fun x y => K (π x) (ρ y)) x y = sec0N N K (π x) (ρ y) := by
  unfold sec0N
  simp only [hρ]

/-- The sector certificate of a kernel that factors through surjections, the far one centre-equivariant, is the
certificate of the reduced kernel. -/
theorem twistCertN_factor_iff (π : X → F) (ρ : Y → G) (hπ : Function.Surjective π) (hρs : Function.Surjective ρ)
    (hρ : ∀ (k : ZMod N) y, ρ (k +ᵥ y) = k +ᵥ ρ y) (K : F → G → ℝ) (e : ZMod N) (u : ℝ) :
    twistCertN N (fun x y => K (π x) (ρ y)) e u ↔ twistCertN N K e u := by
  constructor
  · intro h x' y'
    obtain ⟨x, rfl⟩ := hπ x'
    obtain ⟨y, rfl⟩ := hρs y'
    have := h x y
    rwa [secN_factor π ρ hρ, sec0N_factor π ρ hρ] at this
  · intro h x y
    rw [secN_factor π ρ hρ, sec0N_factor π ρ hρ]
    exact h _ _

end Factor

section Side

variable {ι : Type*} {Xf : ι → Type*} {Ff : ι → Type*} [∀ i, AddAction (ZMod N) (Xf i)]
  [∀ i, AddAction (ZMod N) (Ff i)]

/-- **Finite end-face reduction (the reduction lemma).** If the hand-over slab kernel of every cutoff depends on its two
end faces only through a surjective, centre-equivariant map `σ i : Xf i → Ff i`, then `HandoverSide` for the original
family is `HandoverSide` for the reduced family. No finiteness of `Xf i` is needed; `Ff i` may be taken `Fintype`. -/
theorem handoverSide_factor_iff (σ : ∀ i, Xf i → Ff i) (hs : ∀ i, Function.Surjective (σ i))
    (hσ : ∀ i (k : ZMod N) y, σ i (k +ᵥ y) = k +ᵥ σ i y)
    (K : ∀ i, Ff i → Ff i → ℝ) :
    HandoverSide N (fun i x y => K i (σ i x) (σ i y)) ↔ HandoverSide N K := by
  unfold HandoverSide
  refine forall_congr' fun i => forall_congr' fun e => imp_congr_right fun _ => ?_
  exact twistCertN_factor_iff (σ i) (σ i) (hs i) (hs i) (hσ i) (K i) e _

end Side

/-! ## 2. `N = 2`: the constant as a pointwise ratio window -/

section Two

variable {X Y : Type*} [AddAction (ZMod 2) Y]

theorem secN_two_one' (K : X → Y → ℝ) (x : X) (y : Y) :
    secN K (1 : ZMod 2) x y = (((K x y - K x ((1 : ZMod 2) +ᵥ y)) / 2 : ℝ) : ℂ) := by
  unfold secN
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [neg_zero, AddChar.map_zero_eq_one, one_mul, zero_vadd, mul_one]
  rw [show (-(1 : ZMod 2)) = 1 from rfl, stdAddChar_two_one]
  push_cast; ring

theorem sec0N_two' (K : X → Y → ℝ) (x : X) (y : Y) :
    sec0N 2 K x y = (K x y + K x ((1 : ZMod 2) +ᵥ y)) / 2 := by
  unfold sec0N
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide), zero_vadd]
  push_cast; ring

/-- For `N = 2`, the sector certificate at factor `u` is a two-sided linear window on the twist ratio. -/
theorem twistCertN_two_iff (K : X → Y → ℝ) (u : ℝ) :
    twistCertN 2 K 1 u ↔ ∀ x y, (1 - u) * K x y ≤ (1 + u) * K x ((1 : ZMod 2) +ᵥ y) ∧
      (1 - u) * K x ((1 : ZMod 2) +ᵥ y) ≤ (1 + u) * K x y := by
  unfold twistCertN
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [secN_two_one', sec0N_two', Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- For `N = 2` and nonnegative weights, `HandoverSide`'s constant is the window `[√2 − 1, 1/(√2 − 1)]` on
`K x (1 +ᵥ y) / K x y`: the weight of flipping the far face may change by a factor `1 + √2` either way, no more. -/
theorem twistCertN_two_sqrt_iff (K : X → Y → ℝ) :
    twistCertN 2 K 1 (√2 - 1) ↔ ∀ x y, (√2 - 1) * K x y ≤ K x ((1 : ZMod 2) +ᵥ y) ∧
      (√2 - 1) * K x ((1 : ZMod 2) +ᵥ y) ≤ K x y := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  rw [twistCertN_two_iff]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  have key : ∀ a b : ℝ, ((1 - (√2 - 1)) * a ≤ (1 + (√2 - 1)) * b ↔ (√2 - 1) * a ≤ b) := by
    intro a b
    have e1 : (1 - (√2 - 1)) * a = √2 * ((√2 - 1) * a) := by linear_combination (-a) * hs
    have e2 : (1 + (√2 - 1)) * b = √2 * b := by ring
    rw [e1, e2]
    exact mul_le_mul_iff_right₀ hpos
  rw [key, key]

end Two

/-! ## 3. The reduction feeds the v9 card -/

section CardFeed

variable {ι : Type} {Xf Ff : ι → Type} [∀ i, AddAction (ZMod N) (Xf i)] [∀ i, Fintype (Ff i)]
  [∀ i, AddAction (ZMod N) (Ff i)]

/-- The card input on the finite reduced face spaces. -/
def reducedInput (K : ∀ i, Ff i → Ff i → ℝ) (hK : ∀ i x y, 0 ≤ K i x y) (hs : ∀ i, CentreSym N (K i))
    (d : ℕ) (hd0 : 0 < d) (hd : d ≤ 14) (chain : ℕ → Outside N Ff) : V9YM.Input :=
  { N := N, hN := inferInstance, ι := ι, Xf := Ff, fin := inferInstance, act := inferInstance, Kh := K,
    Kh_nonneg := hK, Kh_sym := hs, d := d, d_pos := hd0, d_le := hd, chain := chain }

/-- **The card from `HandoverSide` of the unreduced kernel family**, when that family factors through finite,
centre-equivariant face spaces. The `Fintype` hypothesis of the card is paid by the reduction. -/
theorem card_of_factor (σ : ∀ i, Xf i → Ff i) (hsur : ∀ i, Function.Surjective (σ i))
    (hσ : ∀ i (k : ZMod N) y, σ i (k +ᵥ y) = k +ᵥ σ i y)
    (K : ∀ i, Ff i → Ff i → ℝ) (hK : ∀ i x y, 0 ≤ K i x y) (hs : ∀ i, CentreSym N (K i))
    (h : HandoverSide N (fun i x y => K i (σ i x) (σ i y)))
    (d : ℕ) (hd0 : 0 < d) (hd : d ≤ 14) (chain : ℕ → Outside N Ff) :
    V9YM.Concl (reducedInput K hK hs d hd0 hd chain) :=
  V9YM.card_holds _ ((handoverSide_factor_iff σ hsur hσ K).1 h)

end CardFeed

/-! ## 4. `HandoverSide` is stateable on the compact (non-finite) end-face space -/

section Compact

/-- `Z_2` acts on any type with an involution. -/
@[instance_reducible] def involAct {X : Type*} (f : X → X) (h : Function.Involutive f) : AddAction (ZMod 2) X where
  vadd k x := if k = 0 then x else f x
  zero_vadd x := by
    show (if (0 : ZMod 2) = 0 then x else f x) = x
    simp
  add_vadd k l x := by
    show (if k + l = 0 then x else f x) = if k = 0 then (if l = 0 then x else f x) else f (if l = 0 then x else f x)
    have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases hk : k = 0
    · subst hk; simp
    · obtain rfl := h1 k hk
      by_cases hl : l = 0
      · subst hl; simp
      · obtain rfl := h1 l hl
        simp [h11, h x]

/-- The central element `-1` of `SU(2)`. -/
def zNeg : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, by rw [Matrix.det_neg]; norm_num⟩
    rw [Matrix.mem_unitaryGroup_iff]
    simp⟩

theorem zNeg_mul_self : zNeg * zNeg = 1 := by
  apply Subtype.ext
  simp [zNeg]

/-- End-face space of a slab with `m` face links: the compact space `SU(2)^m` (not finite). -/
abbrev Face (m : ℕ) : Type := Fin m → Matrix.specialUnitaryGroup (Fin 2) ℂ

theorem face_flip_invol (m : ℕ) : Function.Involutive (fun g : Face m => fun l => zNeg * g l) := by
  intro g; funext l
  show zNeg * (zNeg * g l) = g l
  rw [← mul_assoc, zNeg_mul_self, one_mul]

/-- `Z_2` acts on the face by the centre `-1` on every face link. -/
@[instance_reducible] def faceAct (m : ℕ) : AddAction (ZMod 2) (Face m) := involAct _ (face_flip_invol m)

/-- **`HandoverSide` for a family of kernels on the compact face spaces `SU(2)^{m i}`** (any kernel family; this is only
the *statement*, no Fintype needed). -/
def HandoverSideSU2 (m : ℕ → ℕ) (Kh : ∀ i, Face (m i) → Face (m i) → ℝ) : Prop :=
  @HandoverSide 2 _ ℕ (fun i => Face (m i)) (fun i => faceAct (m i)) Kh

end Compact

end V9YM.EndFace

#print axioms V9YM.EndFace.twistCertN_factor_iff
#print axioms V9YM.EndFace.handoverSide_factor_iff
#print axioms V9YM.EndFace.twistCertN_two_iff
#print axioms V9YM.EndFace.twistCertN_two_sqrt_iff
#print axioms V9YM.EndFace.card_of_factor
#print axioms V9YM.EndFace.HandoverSideSU2
#print axioms V9YM.EndFace.faceAct
