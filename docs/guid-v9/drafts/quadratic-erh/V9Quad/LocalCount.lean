/-
GUID v9 / GRH, quadratic fields: the ideal count at prime powers, `a(p^k) = Σ_{i ≤ k} χ_D(p)^i`.
Mathlib-native: imports Mathlib only.
-/
import V9Quad.Kronecker
import V9Quad.PrimePower
import V9Quad.Splitting

set_option linter.deprecated false

noncomputable section

open Polynomial NumberField Ideal UniqueFactorizationMonoid

namespace V9Quad

variable (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

/-- The generator `θ = ω` of `𝓞 K`, transported from Mathlib's `𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (D / 4) (D % 4)`. -/
def theta : 𝓞 K :=
  (QuadraticField.nonempty_algEquiv_quadraticAlgebra_int K).some.symm QuadraticAlgebra.omega

theorem minpoly_theta :
    minpoly ℤ (theta K) = X ^ 2 - C (NumberField.discr K % 4) * X - C (NumberField.discr K / 4) := by
  rw [theta, minpoly.algEquiv_eq, QuadraticAlgebra.minpoly_omega]

theorem exponent_theta : NumberField.RingOfIntegers.exponent (theta K) = 1 := by
  rw [NumberField.RingOfIntegers.exponent_eq_one_iff, theta]
  set e := (QuadraticField.nonempty_algEquiv_quadraticAlgebra_int K).some
  have h := AlgHom.map_adjoin_singleton e.symm.toAlgHom QuadraticAlgebra.omega
  rw [QuadraticAlgebra.adjoin_omega_eq_top, Algebra.map_top, (AlgHom.range_eq_top _).2 e.symm.surjective] at h
  exact h.symm

theorem monicFactorsMod_theta (p : ℕ) [Fact p.Prime] :
    NumberField.RingOfIntegers.monicFactorsMod (theta K) p =
      (normalizedFactors (X ^ 2 - C ((NumberField.discr K % 4 : ℤ) : ZMod p) * X -
        C ((NumberField.discr K / 4 : ℤ) : ZMod p))).toFinset := by
  rw [NumberField.RingOfIntegers.monicFactorsMod, minpoly_theta, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  simp only [eq_intCast]

theorem sum_range_neg_one_pow (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i = if 2 ∣ k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have h1 : ¬ 2 ∣ k + 1 := by rw [← even_iff_two_dvd, Nat.even_add_one, not_not]; exact h
      rw [if_pos (even_iff_two_dvd.1 h), if_neg h1, pow_succ, h.neg_one_pow]; ring
    · have h1 : 2 ∣ k + 1 := by rw [← even_iff_two_dvd, Nat.even_add_one, Nat.not_even_iff_odd]; exact h
      rw [if_neg (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact h), if_pos h1, pow_succ,
        h.neg_one_pow]; ring

/-- **The ideal count of a quadratic field at prime powers**: `a(p^k) = Σ_{i ≤ k} χ_D(p)^i`, for every prime `p`
(split, inert and ramified primes, `p = 2` included). -/
theorem card_absNorm_prime_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = p ^ k} : ℤ) =
      ∑ i ∈ Finset.range (k + 1), (kroneckerFun (NumberField.discr K) p) ^ i := by
  classical
  have hD : NumberField.discr K % 4 = 0 ∨ NumberField.discr K % 4 = 1 :=
    (QuadraticField.isFundamentalDiscr_discr K).1
  have hroots := kroneckerFun_prime hD p
  set A : ZMod p := ((NumberField.discr K / 4 : ℤ) : ZMod p) with hA
  set B : ZMod p := ((NumberField.discr K % 4 : ℤ) : ZMod p) with hB
  set v := kroneckerFun (NumberField.discr K) p with hv
  have hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent (theta K) := by
    rw [exponent_theta]; exact hp.out.not_dvd_one
  have hmf := monicFactorsMod_theta K p
  rw [← hA, ← hB] at hmf
  by_cases hroot : ∃ r : ZMod p, r ^ 2 - B * r - A = 0
  · obtain ⟨r, hr⟩ := hroot
    have hfac := quad_eq_mul A B r hr
    rw [hfac, normalizedFactors_X_sub_C_mul] at hmf
    have hroot_iff : ∀ x : ZMod p, x ^ 2 - B * x - A = 0 ↔ x = r ∨ x = B - r := by
      intro x
      have : x ^ 2 - B * x - A = (x - r) * (x - (B - r)) := by
        have := congrArg (Polynomial.eval x) hfac
        simpa using this
      rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    by_cases hrr : r = B - r
    · -- ramified
      have hcard : (Finset.univ.filter fun x : ZMod p => x ^ 2 - B * x - A = 0).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨r, Finset.ext fun x => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hroot_iff, ← hrr, or_self]
      have hv0 : v = 0 := by rw [hcard] at hroots; push_cast at hroots; omega
      have hsing : NumberField.RingOfIntegers.monicFactorsMod (theta K) p = ({X - C r} : Finset (ZMod p)[X]) := by
        rw [hmf, ← hrr]; simp
      obtain ⟨P, hP, huniq, hN⟩ := primesOver_of_monicFactorsMod_eq_singleton hexp hsing
      rw [natDegree_X_sub_C] at hN
      rw [card_absNorm_prime_pow_of_unique hp.out one_pos hP huniq hN k, hv0]
      simp [Finset.sum_range_succ', zero_pow]
    · -- split
      have hcard : (Finset.univ.filter fun x : ZMod p => x ^ 2 - B * x - A = 0).card = 2 := by
        rw [Finset.card_eq_two]
        refine ⟨r, B - r, hrr, Finset.ext fun x => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
          hroot_iff]
      have hv1 : v = 1 := by rw [hcard] at hroots; push_cast at hroots; omega
      have hne : (X - C r : (ZMod p)[X]) ≠ X - C (B - r) := fun h => hrr (by have := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h; simp at this; linear_combination -this)
      have hpair : NumberField.RingOfIntegers.monicFactorsMod (theta K) p =
          ({X - C r, X - C (B - r)} : Finset (ZMod p)[X]) := by
        rw [hmf]; simp
      obtain ⟨P₁, h1, P₂, h2, h12, hall, hN1, hN2⟩ := primesOver_of_monicFactorsMod_eq_pair hexp hne hpair
      rw [natDegree_X_sub_C, pow_one] at hN1 hN2
      rw [card_absNorm_prime_pow_of_two hp.out h12 h1 h2 hall hN1 hN2 k, hv1]
      simp
  · -- inert
    push Not at hroot
    have hcard : (Finset.univ.filter fun x : ZMod p => x ^ 2 - B * x - A = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ => hroot x
    have hvm : v = -1 := by rw [hcard] at hroots; push_cast at hroots; omega
    rw [normalizedFactors_quad_of_irreducible A B hroot] at hmf
    have hsing : NumberField.RingOfIntegers.monicFactorsMod (theta K) p =
        ({X ^ 2 - C B * X - C A} : Finset (ZMod p)[X]) := by
      rw [hmf]; simp
    obtain ⟨P, hP, huniq, hN⟩ := primesOver_of_monicFactorsMod_eq_singleton hexp hsing
    rw [natDegree_quad] at hN
    rw [card_absNorm_prime_pow_of_unique hp.out two_pos hP huniq hN k, hvm, sum_range_neg_one_pow]
    split_ifs <;> simp

end V9Quad
