/-
GUID v9 / GRH, quadratic fields, piece 2: how a rational prime splits in a quadratic field (Kummer-Dedekind).
Mathlib-native: imports Mathlib only.
-/
import Mathlib

/-!
# Splitting of primes in a quadratic field

`K` quadratic, `D = discr K`, `A = D / 4`, `B = D % 4`. Mathlib gives `𝓞 K ≃ₐ[ℤ] ℤ[ω]` with `ω² = A + B ω`
(`QuadraticField.nonempty_algEquiv_quadraticAlgebra_int`), so `θ = ω` generates `𝓞 K`, its minimal polynomial is
`X² - B X - A`, and Kummer-Dedekind (`Ideal.primesOverSpanEquivMonicFactorsMod`) applies at **every** prime `p`.
We read off the primes above `p` from the factorisation of `X² - B X - A` mod `p`:

* no root mod `p`: one prime above `p`, of norm `p²`;
* exactly one root: one prime above `p`, of norm `p`;
* two roots: two distinct primes above `p`, each of norm `p`.
-/

set_option linter.deprecated false

noncomputable section

open Polynomial NumberField Ideal UniqueFactorizationMonoid

namespace V9Quad

/-! ## Monic quadratics over a field -/

section Quadratic

variable {F : Type*} [Field F] [DecidableEq F]

/-- A root `r` of `X² - B X - A` gives the factorisation `(X - r)(X - (B - r))`. -/
theorem quad_eq_mul (A B r : F) (hr : r ^ 2 - B * r - A = 0) :
    (X ^ 2 - C B * X - C A : F[X]) = (X - C r) * (X - C (B - r)) := by
  have hA : A = r ^ 2 - B * r := by linear_combination -hr
  rw [hA]; simp only [map_sub, map_mul, map_pow]; ring

theorem quad_ne_zero (A B : F) : (X ^ 2 - C B * X - C A : F[X]) ≠ 0 :=
  fun h => by simpa using congrArg (fun q => q.coeff 2) h

theorem natDegree_quad (A B : F) : (X ^ 2 - C B * X - C A : F[X]).natDegree = 2 := by
  compute_degree!

theorem quad_irreducible (A B : F) (h : ∀ x : F, x ^ 2 - B * x - A ≠ 0) :
    Irreducible (X ^ 2 - C B * X - C A : F[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_quad]; decide) fun x hx => h x ?_
  simpa [IsRoot] using hx

theorem normalizedFactors_quad_of_irreducible (A B : F) (h : ∀ x : F, x ^ 2 - B * x - A ≠ 0) :
    normalizedFactors (X ^ 2 - C B * X - C A : F[X]) = {X ^ 2 - C B * X - C A} := by
  rw [normalizedFactors_irreducible (quad_irreducible A B h), Monic.normalize_eq_self (by monicity!)]

theorem normalizedFactors_X_sub_C_mul (r s : F) :
    normalizedFactors ((X - C r) * (X - C s) : F[X]) = {X - C r, X - C s} := by
  rw [normalizedFactors_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero s),
    normalizedFactors_irreducible (irreducible_X_sub_C r), normalizedFactors_irreducible (irreducible_X_sub_C s),
    Monic.normalize_eq_self (monic_X_sub_C r), Monic.normalize_eq_self (monic_X_sub_C s)]
  rfl

end Quadratic

/-! ## Primes above `p` from monic factors -/

variable {K : Type*} [Field K] [NumberField K]

local notation "R" => 𝓞 K

variable {θ : 𝓞 K} {p : ℕ} [hpf : Fact p.Prime]

/-- If `minpoly θ mod p` has a single monic irreducible factor `Q`, there is a single prime above `p`, of norm
`p ^ deg Q`. -/
theorem primesOver_of_monicFactorsMod_eq_singleton (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ) {Q : (ZMod p)[X]}
    (hQ : NumberField.RingOfIntegers.monicFactorsMod θ p = ({Q} : Finset (ZMod p)[X])) :
    ∃ P ∈ (span {(p : ℤ)}).primesOver R, (∀ T ∈ (span {(p : ℤ)}).primesOver R, T = P) ∧
      absNorm P = p ^ Q.natDegree := by
  have hQmem : Q ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by rw [hQ]; exact Finset.mem_singleton_self Q
  set E := primesOverSpanEquivMonicFactorsMod hp
  set P := E.symm ⟨Q, hQmem⟩ with hP
  refine ⟨P.1, P.2, fun T hT => ?_, ?_⟩
  · have hall : ∀ q, q ∈ NumberField.RingOfIntegers.monicFactorsMod θ p → q = Q := fun q hq => by
      rw [hQ] at hq; exact Finset.mem_singleton.1 hq
    have h1 : (E ⟨T, hT⟩ : (ZMod p)[X]) = Q := hall _ (E ⟨T, hT⟩).2
    have : E ⟨T, hT⟩ = ⟨Q, hQmem⟩ := Subtype.ext h1
    rw [hP, ← this, Equiv.symm_apply_apply]
  · rw [← inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp hQmem, ← pow_inertiaDeg p]

/-- If `minpoly θ mod p` has two distinct monic irreducible factors `Q₁, Q₂`, there are exactly two primes above
`p`, of norms `p ^ deg Q₁` and `p ^ deg Q₂`. -/
theorem primesOver_of_monicFactorsMod_eq_pair (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ) {Q₁ Q₂ : (ZMod p)[X]} (hne : Q₁ ≠ Q₂)
    (hQ : NumberField.RingOfIntegers.monicFactorsMod θ p = ({Q₁, Q₂} : Finset (ZMod p)[X])) :
    ∃ P₁ ∈ (span {(p : ℤ)}).primesOver R, ∃ P₂ ∈ (span {(p : ℤ)}).primesOver R, P₁ ≠ P₂ ∧
      (∀ T ∈ (span {(p : ℤ)}).primesOver R, T = P₁ ∨ T = P₂) ∧
      absNorm P₁ = p ^ Q₁.natDegree ∧ absNorm P₂ = p ^ Q₂.natDegree := by
  have h1 : Q₁ ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by rw [hQ]; simp
  have h2 : Q₂ ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by rw [hQ]; simp
  set E := primesOverSpanEquivMonicFactorsMod hp
  refine ⟨(E.symm ⟨Q₁, h1⟩).1, (E.symm ⟨Q₁, h1⟩).2, (E.symm ⟨Q₂, h2⟩).1, (E.symm ⟨Q₂, h2⟩).2, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun x => (E x : (ZMod p)[X])) (Subtype.ext h)
    simp at this
    exact hne this
  · intro T hT
    have hall : ∀ q, q ∈ NumberField.RingOfIntegers.monicFactorsMod θ p → q = Q₁ ∨ q = Q₂ := fun q hq => by
      rw [hQ, Finset.mem_insert, Finset.mem_singleton] at hq; exact hq
    have hmem := hall _ (E ⟨T, hT⟩).2
    rcases hmem with h | h
    · left
      have : E ⟨T, hT⟩ = ⟨Q₁, h1⟩ := Subtype.ext h
      rw [← this, Equiv.symm_apply_apply]
    · right
      have : E ⟨T, hT⟩ = ⟨Q₂, h2⟩ := Subtype.ext h
      rw [← this, Equiv.symm_apply_apply]
  · rw [← inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp h1, ← pow_inertiaDeg p]
  · rw [← inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp h2, ← pow_inertiaDeg p]

end V9Quad
