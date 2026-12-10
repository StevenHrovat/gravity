/-
GUID v9 / GRH, quadratic fields, piece 3a: the number of ideals of norm `n` is multiplicative in `n`.
Mathlib-native: imports Mathlib only. Valid for every number field.
-/
import Mathlib

/-!
# Multiplicativity of the ideal count

For a number field `K`, `a(n) = #{I ⊆ 𝓞 K : N(I) = n}`. For coprime `m, n` the map `(I, J) ↦ I J` is a bijection
from pairs of norms `(m, n)` to ideals of norm `m n`; its inverse is `L ↦ (L + (m), L + (n))`.
-/

set_option linter.deprecated false

noncomputable section

open Ideal NumberField

namespace V9Quad

variable {K : Type*} [Field K] [NumberField K]

local notation "R" => 𝓞 K

theorem sup_span_eq_top_of_coprime {m n : ℕ} (hmn : m.Coprime n) {J : Ideal R} (hn : (n : R) ∈ J) :
    J ⊔ span {(m : R)} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * m + v * n = 1 := by
    obtain ⟨u, v, h⟩ := Nat.Coprime.isCoprime hmn
    exact ⟨u, v, h⟩
  have h1 : ((u * m + v * n : ℤ) : R) = 1 := by rw [huv]; simp
  rw [← h1]
  push_cast
  refine Ideal.add_mem _ ?_ ?_
  · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hn)

theorem mul_sup_span_eq {m n : ℕ} (hmn : m.Coprime n) {I J : Ideal R} (hm : (m : R) ∈ I) (hn : (n : R) ∈ J) :
    I * J ⊔ span {(m : R)} = I := by
  apply le_antisymm
  · exact sup_le Ideal.mul_le_left ((Ideal.span_singleton_le_iff_mem _).2 hm)
  · calc I = I * (J ⊔ span {(m : R)}) := by rw [sup_span_eq_top_of_coprime hmn hn, Ideal.mul_top]
      _ = I * J ⊔ I * span {(m : R)} := Ideal.mul_sup _ _ _
      _ ≤ I * J ⊔ span {(m : R)} := sup_le_sup_left Ideal.mul_le_right _

theorem sup_mul_sup_eq {m n : ℕ} (hmn : m.Coprime n) {L : Ideal R} (hL : ((m * n : ℕ) : R) ∈ L) :
    (L ⊔ span {(m : R)}) * (L ⊔ span {(n : R)}) = L := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact_mod_cast hL
  · have htop : span {(n : R)} ⊔ span {(m : R)} = ⊤ :=
      sup_span_eq_top_of_coprime hmn (Ideal.mem_span_singleton_self _)
    calc L = L * (span {(n : R)} ⊔ span {(m : R)}) := by rw [htop, Ideal.mul_top]
      _ = L * span {(n : R)} ⊔ L * span {(m : R)} := Ideal.mul_sup _ _ _
      _ ≤ _ := by
        refine sup_le ?_ ?_
        · exact Ideal.mul_mono le_sup_left le_sup_right
        · rw [mul_comm]; exact Ideal.mul_mono le_sup_right le_sup_left

theorem absNorm_sup_span_dvd {m n : ℕ} (hmn : m.Coprime n) {L : Ideal R} (hL : absNorm L = m * n) :
    absNorm (L ⊔ span {(m : R)}) ∣ m := by
  have h1 : absNorm (L ⊔ span {(m : R)}) ∣ m * n := hL ▸ absNorm_dvd_absNorm_of_le le_sup_left
  have h2 : absNorm (L ⊔ span {(m : R)}) ∣ m ^ Module.finrank ℤ R := by
    rw [← absNorm_span_natCast]; exact absNorm_dvd_absNorm_of_le le_sup_right
  have hc : (absNorm (L ⊔ span {(m : R)})).Coprime n :=
    Nat.Coprime.coprime_dvd_left h2 (Nat.Coprime.pow_left _ hmn)
  exact hc.dvd_of_dvd_mul_right h1

/-- **The ideal count is multiplicative**: `a(m n) = a(m) a(n)` for coprime `m, n ≥ 1`. -/
theorem card_absNorm_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    Nat.card {I : Ideal R // absNorm I = m * n} =
      Nat.card {I : Ideal R // absNorm I = m} * Nat.card {I : Ideal R // absNorm I = n} := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1 * x.2.1, by rw [map_mul, x.1.2, x.2.2]⟩
      invFun := fun L => (⟨L.1 ⊔ span {(m : R)}, ?_⟩, ⟨L.1 ⊔ span {(n : R)}, ?_⟩)
      left_inv := ?_
      right_inv := ?_ }
  rotate_left 2
  · rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩
    have hmI : (m : R) ∈ I := hI ▸ absNorm_mem I
    have hnJ : (n : R) ∈ J := hJ ▸ absNorm_mem J
    ext1
    · exact Subtype.ext (mul_sup_span_eq hmn hmI hnJ)
    · exact Subtype.ext (show I * J ⊔ span {(n : R)} = J by rw [mul_comm]; exact mul_sup_span_eq hmn.symm hnJ hmI)
  · rintro ⟨L, hL⟩
    have hmn' : ((m * n : ℕ) : R) ∈ L := hL ▸ absNorm_mem L
    exact Subtype.ext (sup_mul_sup_eq hmn hmn')
  all_goals
    obtain ⟨L, hL⟩ := L
    have hmn' : ((m * n : ℕ) : R) ∈ L := hL ▸ absNorm_mem L
    have hprod := congrArg absNorm (sup_mul_sup_eq hmn hmn')
    rw [map_mul, hL] at hprod
    have ha := absNorm_sup_span_dvd hmn hL
    have hb := absNorm_sup_span_dvd hmn.symm (show absNorm L = n * m by rw [hL, mul_comm])
    set x := absNorm (L ⊔ span {(m : R)}) with hx
    set y := absNorm (L ⊔ span {(n : R)}) with hy
    obtain ⟨a, ha'⟩ := ha
    obtain ⟨b, hb'⟩ := hb
    have hxy0 : x * y ≠ 0 := by
      rw [hprod]; exact mul_ne_zero hm hn
    have hab : a * b = 1 := by
      have : x * y * (a * b) = x * y * 1 := by
        calc x * y * (a * b) = (x * a) * (y * b) := by ring
          _ = m * n := by rw [← ha', ← hb']
          _ = x * y * 1 := by rw [hprod, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hxy0) this
    rw [mul_eq_one] at hab
    first
    | (show x = m; rw [ha', hab.1, mul_one])
    | (show y = n; rw [hb', hab.2, mul_one])

end V9Quad
