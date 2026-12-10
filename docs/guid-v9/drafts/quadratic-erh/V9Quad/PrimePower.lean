/-
GUID v9 / GRH, quadratic fields, piece 3b: the number of ideals of norm `p^k`, from the primes above `p`.
Mathlib-native: imports Mathlib only. Valid for every number field.
-/
import Mathlib

set_option linter.deprecated false

noncomputable section

open Ideal NumberField UniqueFactorizationMonoid

namespace V9Quad

variable {K : Type*} [Field K] [NumberField K]

local notation "R" => 𝓞 K

/-- A prime factor of an ideal of norm `p^k` lies over `p`. -/
theorem mem_primesOver_of_mem_normalizedFactors {p k : ℕ} (hp : p.Prime) {I : Ideal R}
    (hI : absNorm I = p ^ k) {P : Ideal R} (hP : P ∈ normalizedFactors I) :
    P ∈ (span {(p : ℤ)}).primesOver R := by
  have hPp : Prime P := prime_of_normalized_factor P hP
  have hPprime : P.IsPrime := isPrime_of_prime hPp
  have hP0 : P ≠ ⊥ := fun h => by
    rw [h] at hP
    exact zero_notMem_normalizedFactors _ hP
  have : NeZero P := ⟨hP0⟩
  refine ⟨hPprime, ?_⟩
  have hle : I ≤ P := dvd_iff_le.1 (dvd_of_mem_normalizedFactors hP)
  have hdvd : absNorm P ∣ p ^ k := hI ▸ absNorm_dvd_absNorm_of_le hle
  have hq := Nat.absNorm_under_prime P
  have hq' : absNorm (under ℤ P) ∣ p ^ k := (Int.absNorm_under_dvd_absNorm P).trans hdvd
  have hqp : absNorm (under ℤ P) = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hq')
  have := Int.liesOver_span_absNorm P
  rwa [hqp] at this

/-- **One prime above `p`, of norm `p^f`**: there is exactly one ideal of norm `p^k` if `f ∣ k`, none otherwise. -/
theorem card_absNorm_prime_pow_of_unique {p : ℕ} (hp : p.Prime) {P : Ideal R} {f : ℕ} (hf : 0 < f)
    (hPmem : P ∈ (span {(p : ℤ)}).primesOver R) (huniq : ∀ Q ∈ (span {(p : ℤ)}).primesOver R, Q = P)
    (hPn : absNorm P = p ^ f) (k : ℕ) :
    Nat.card {I : Ideal R // absNorm I = p ^ k} = if f ∣ k then 1 else 0 := by
  have hinj := Nat.pow_right_injective hp.two_le
  -- every ideal of norm `p^k` is a power of `P`
  have key : ∀ I : Ideal R, absNorm I = p ^ k → I = P ^ (normalizedFactors I).card ∧
      f * (normalizedFactors I).card = k := by
    intro I hI
    have hI0 : I ≠ ⊥ := by
      rintro rfl; rw [absNorm_bot] at hI; exact absurd hI.symm (pow_ne_zero _ hp.ne_zero)
    have hrep : normalizedFactors I = Multiset.replicate (normalizedFactors I).card P :=
      Multiset.eq_replicate.2 ⟨rfl, fun Q hQ => huniq Q (mem_primesOver_of_mem_normalizedFactors hp hI hQ)⟩
    have hIeq : I = P ^ (normalizedFactors I).card := by
      conv_lhs => rw [← prod_normalizedFactors_eq_self hI0, hrep]
      rw [Multiset.prod_replicate]
    refine ⟨hIeq, hinj ?_⟩
    have := congrArg absNorm hIeq
    rw [map_pow, hPn, hI, ← pow_mul] at this
    exact this.symm
  split_ifs with hfk
  · obtain ⟨m, rfl⟩ := hfk
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨P ^ m, by rw [map_pow, hPn, ← pow_mul]⟩, fun ⟨I, hI⟩ => Subtype.ext ?_⟩
    obtain ⟨h1, h2⟩ := key I hI
    show I = P ^ m
    rw [Nat.eq_of_mul_eq_mul_left hf h2] at h1; exact h1
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨I, hI⟩ => hfk ⟨_, (key I hI).2.symm⟩⟩

/-- **Two primes above `p`, each of norm `p`**: there are exactly `k + 1` ideals of norm `p^k`. -/
theorem card_absNorm_prime_pow_of_two {p : ℕ} (hp : p.Prime) {P Q : Ideal R} (hPQ : P ≠ Q)
    (hPmem : P ∈ (span {(p : ℤ)}).primesOver R) (hQmem : Q ∈ (span {(p : ℤ)}).primesOver R)
    (htwo : ∀ T ∈ (span {(p : ℤ)}).primesOver R, T = P ∨ T = Q)
    (hPn : absNorm P = p) (hQn : absNorm Q = p) (k : ℕ) :
    Nat.card {I : Ideal R // absNorm I = p ^ k} = k + 1 := by
  classical
  have hinj := Nat.pow_right_injective hp.two_le
  have hne : ∀ {T : Ideal R}, absNorm T = p → T ≠ ⊥ := by
    rintro T hT rfl; rw [absNorm_bot] at hT; exact hp.ne_zero hT.symm
  have hPp : Prime P := Ideal.prime_of_isPrime (hne hPn) hPmem.1
  have hQp : Prime Q := Ideal.prime_of_isPrime (hne hQn) hQmem.1
  have hnf : ∀ a b : ℕ, normalizedFactors (P ^ a * Q ^ b) = Multiset.replicate a P + Multiset.replicate b Q := by
    intro a b
    rw [normalizedFactors_mul (pow_ne_zero _ hPp.ne_zero) (pow_ne_zero _ hQp.ne_zero), normalizedFactors_pow,
      normalizedFactors_pow, normalizedFactors_irreducible hPp.irreducible,
      normalizedFactors_irreducible hQp.irreducible, normalize_eq, normalize_eq, Multiset.nsmul_singleton,
      Multiset.nsmul_singleton]
  have hcount : ∀ a b : ℕ, (normalizedFactors (P ^ a * Q ^ b)).count P = a := by
    intro a b
    rw [hnf]; simp [Multiset.count_replicate, Ne.symm hPQ]
  have hnorm : ∀ a b : ℕ, absNorm (P ^ a * Q ^ b) = p ^ (a + b) := by
    intro a b; rw [map_mul, map_pow, map_pow, hPn, hQn, pow_add]
  let F : Fin (k + 1) → {I : Ideal R // absNorm I = p ^ k} := fun j =>
    ⟨P ^ (j : ℕ) * Q ^ (k - j), by rw [hnorm]; congr 1; omega⟩
  have hF : Function.Bijective F := by
    refine ⟨fun i j hij => Fin.ext ?_, fun ⟨I, hI⟩ => ?_⟩
    · have := congrArg (fun I : {I : Ideal R // absNorm I = p ^ k} => (normalizedFactors I.1).count P) hij
      simpa [F, hcount] using this
    · have hI0 : I ≠ ⊥ := by
        rintro rfl; rw [absNorm_bot] at hI; exact absurd hI.symm (pow_ne_zero _ hp.ne_zero)
      set a := (normalizedFactors I).count P
      set b := (normalizedFactors I).count Q
      have hrep : normalizedFactors I = Multiset.replicate a P + Multiset.replicate b Q := by
        ext T
        by_cases hTP : T = P
        · rw [hTP]; simp [Multiset.count_replicate, Ne.symm hPQ, a]
        · by_cases hTQ : T = Q
          · rw [hTQ]; simp [Multiset.count_replicate, hPQ, b]
          · have hT : T ∉ normalizedFactors I := by
              intro hT
              rcases htwo T (mem_primesOver_of_mem_normalizedFactors hp hI hT) with h | h
              · exact hTP h
              · exact hTQ h
            simp [Multiset.count_replicate, Multiset.count_eq_zero.2 hT, Ne.symm hTP, Ne.symm hTQ]
      have hIeq : I = P ^ a * Q ^ b := by
        conv_lhs => rw [← prod_normalizedFactors_eq_self hI0, hrep]
        rw [Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate]
      have hab : a + b = k := by
        apply hinj
        have := congrArg absNorm hIeq
        rw [hI, hnorm] at this
        exact this.symm
      refine ⟨⟨a, by omega⟩, Subtype.ext ?_⟩
      show P ^ a * Q ^ (k - a) = I
      rw [hIeq, show k - a = b by omega]
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_fin]

end V9Quad
