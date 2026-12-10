/-
GUID v9 / GRH, quadratic fields, piece 1: the Kronecker character of a discriminant `D ≡ 0, 1 mod 4`.
Mathlib-native: imports Mathlib only.
-/
import Mathlib

/-!
# The Kronecker character `χ_D`

For an integer `D` with `D % 4 = 0` or `D % 4 = 1` (every quadratic discriminant), we build a Dirichlet character
`kroneckerChar D` with values in `ℂ`:

* `D ≡ 1 mod 4`: level `|D|`, `n ↦ J(n | |D|)` (Jacobi symbol);
* `D ≡ 0 mod 4`: level `4|D|`, `n ↦ J(D | n)` for odd `n`, `0` for even `n`.

(For even `D` the level `4|D|` is a multiple of the conductor `|D|`; it has the same values at every `n`, because
`n` is coprime to `4|D|` iff it is coprime to `|D|` when `D` is even.)

The key fact (`kroneckerChar_prime`): at every prime `p`, `χ_D(p) = #{x ∈ ℤ/p : x² - B x - A = 0} - 1`, where
`A = D / 4`, `B = D % 4`; this is the polynomial whose root generates the ring of integers.
-/

set_option linter.deprecated false

noncomputable section

namespace V9Quad

/-- A Dirichlet character from a periodic, completely multiplicative function on `ℕ` that vanishes off the units. -/
def charOfFun (N : ℕ) [NeZero N] (f : ℕ → ℤ) (h1 : f 1 = 1) (hmul : ∀ m n, f (m * n) = f m * f n)
    (hper : ∀ n, f (n % N) = f n) (hzero : ∀ n, ¬ n.Coprime N → f n = 0) : DirichletCharacter ℂ N where
  toFun x := (f x.val : ℂ)
  map_one' := by simp [ZMod.val_one_eq_one_mod, hper, h1]
  map_mul' x y := by simp [ZMod.val_mul, hper, hmul]
  map_nonunit' x hx := by
    have : ¬ x.val.Coprime N := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hx
    simp [hzero _ this]

theorem charOfFun_natCast (N : ℕ) [NeZero N] (f : ℕ → ℤ) (h1 hmul hper hzero) (n : ℕ) :
    charOfFun N f h1 hmul hper hzero (n : ZMod N) = (f n : ℂ) := by
  show (f (n : ZMod N).val : ℂ) = _
  rw [ZMod.val_natCast, hper]

/-! ## The function -/

/-- Level of `χ_D`. -/
def kroneckerLevel (D : ℤ) : ℕ := if D % 4 = 1 then D.natAbs else 4 * D.natAbs

/-- The values of `χ_D` on `ℕ`. -/
def kroneckerFun (D : ℤ) (n : ℕ) : ℤ :=
  if D % 4 = 1 then jacobiSym n D.natAbs else if n % 2 = 1 then jacobiSym D n else 0

variable {D : ℤ}

theorem kroneckerLevel_ne_zero (hD0 : D ≠ 0) : kroneckerLevel D ≠ 0 := by
  unfold kroneckerLevel; split_ifs <;> omega

theorem kroneckerFun_one : kroneckerFun D 1 = 1 := by
  unfold kroneckerFun; split_ifs <;> simp_all [jacobiSym.one_left, jacobiSym.one_right]

theorem kroneckerFun_mul (m n : ℕ) : kroneckerFun D (m * n) = kroneckerFun D m * kroneckerFun D n := by
  have hpar : m * n % 2 = 1 ↔ m % 2 = 1 ∧ n % 2 = 1 := by
    simp only [← Nat.odd_iff, Nat.odd_mul]
  unfold kroneckerFun
  by_cases h : D % 4 = 1
  · simp only [if_pos h]; push_cast; exact jacobiSym.mul_left _ _ _
  · simp only [if_neg h]
    by_cases hm : m % 2 = 1 <;> by_cases hn : n % 2 = 1
    · rw [if_pos (hpar.2 ⟨hm, hn⟩), if_pos hm, if_pos hn]
      have : NeZero m := ⟨by omega⟩
      have : NeZero n := ⟨by omega⟩
      exact jacobiSym.mul_right _ _ _
    all_goals simp [hm, hn, hpar]

theorem kroneckerFun_mod (hD0 : D ≠ 0) (n : ℕ) : kroneckerFun D (n % kroneckerLevel D) = kroneckerFun D n := by
  unfold kroneckerFun kroneckerLevel
  split_ifs with h h1 h2 h2
  · rw [jacobiSym.mod_left (n : ℤ)]; push_cast; rfl
  · rw [jacobiSym.mod_right D (show Odd n by rw [Nat.odd_iff]; omega),
      jacobiSym.mod_right D (show Odd (n % (4 * D.natAbs)) by rw [Nat.odd_iff]; exact h1), Nat.mod_mod]
  · exfalso; have := Nat.mod_mod_of_dvd n (show 2 ∣ 4 * D.natAbs from ⟨2 * D.natAbs, by ring⟩); omega
  · exfalso; have := Nat.mod_mod_of_dvd n (show 2 ∣ 4 * D.natAbs from ⟨2 * D.natAbs, by ring⟩); omega
  · rfl

theorem kroneckerFun_eq_zero (hD0 : D ≠ 0) (n : ℕ) (hn : ¬ n.Coprime (kroneckerLevel D)) : kroneckerFun D n = 0 := by
  unfold kroneckerFun kroneckerLevel at *
  split_ifs at * with h h1
  · rw [jacobiSym.eq_zero_iff]
    refine ⟨?_, ?_⟩
    · omega
    · rwa [Int.gcd_natCast_natCast]
  · rw [jacobiSym.eq_zero_iff]
    refine ⟨by omega, ?_⟩
    intro hg
    apply hn
    rw [Int.gcd_comm, Int.gcd_eq_natAbs] at hg
    simp only [Int.natAbs_natCast] at hg
    have h2 : Nat.Coprime n 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl]; exact Nat.Coprime.pow_right _ ((Nat.coprime_two_right).2 (by
        rw [Nat.odd_iff]; exact h1))
    exact Nat.Coprime.mul_right h2 hg
  · rfl

/-- **The Kronecker character `χ_D`** (for `D ≠ 0`). -/
def kroneckerChar (D : ℤ) (hD0 : D ≠ 0) :
    @DirichletCharacter ℂ _ (kroneckerLevel D) :=
  @charOfFun (kroneckerLevel D) ⟨kroneckerLevel_ne_zero hD0⟩ (kroneckerFun D) kroneckerFun_one kroneckerFun_mul
    (kroneckerFun_mod hD0) (kroneckerFun_eq_zero hD0)

theorem kroneckerChar_natCast (hD0 : D ≠ 0) (n : ℕ) :
    @DFunLike.coe _ _ _ _ (kroneckerChar D hD0) (n : ZMod (kroneckerLevel D)) = (kroneckerFun D n : ℂ) :=
  @charOfFun_natCast _ ⟨kroneckerLevel_ne_zero hD0⟩ _ _ _ _ _ n

/-! ## Values at primes -/

/-- At an odd number `p`, `χ_D(p) = J(D | p)` (quadratic reciprocity, for `D ≡ 1 mod 4`). -/
theorem kroneckerFun_odd (hD : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ} (hp : Odd p) :
    kroneckerFun D p = jacobiSym D p := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.1 hp
  unfold kroneckerFun
  split_ifs with h
  · rcases le_or_gt 0 D with h0 | h0
    · have hD' : D = (D.natAbs : ℤ) := by omega
      rw [hD', Int.natAbs_natCast, jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hp]
    · have hD' : D = -1 * (D.natAbs : ℤ) := by omega
      rw [hD', jacobiSym.mul_left, jacobiSym.at_neg_one hp]
      simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_mul, Int.natAbs_natCast]
      rcases Nat.odd_mod_four_iff.1 hp2 with h4 | h4
      · rw [ZMod.χ₄_nat_one_mod_four h4, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' (by
          rw [Nat.odd_iff]; omega) h4]
      · rw [ZMod.χ₄_nat_three_mod_four h4, jacobiSym.quadratic_reciprocity_three_mod_four (by omega) h4]
        ring
  · first | rfl | rw [if_pos hp2]

/-- The polynomial `X² - B X - A` (`A = D / 4`, `B = D % 4`) has `J(D | p) + 1` roots mod an odd prime `p`. -/
theorem card_roots_odd (hD : D % 4 = 0 ∨ D % 4 = 1) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ.filter fun x : ZMod p => x ^ 2 - ((D % 4 : ℤ) : ZMod p) * x - ((D / 4 : ℤ) : ZMod p) = 0).card
      : ℤ) = jacobiSym D p + 1 := by
  classical
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
    ← quadraticChar_card_sqrts (by rw [ZMod.ringChar_zmod_n]; exact hp2) ((D : ℤ) : ZMod p)]
  congr 1
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hDAB : (D : ZMod p) = 4 * ((D / 4 : ℤ) : ZMod p) + ((D % 4 : ℤ) : ZMod p) ^ 2 := by
    have hsq : (D % 4) ^ 2 = D % 4 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have : D = 4 * (D / 4) + (D % 4) ^ 2 := by rw [hsq]; omega
    conv_lhs => rw [this]
    push_cast; ring
  refine Finset.card_bij (fun x _ => 2 * x - ((D % 4 : ℤ) : ZMod p)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Set.mem_toFinset, Set.mem_setOf_eq]
    rw [hDAB]; linear_combination 4 * hx
  · intro x _ y _ h
    have : 2 * (x - y) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  · intro y hy
    simp only [Set.mem_toFinset, Set.mem_setOf_eq] at hy
    refine ⟨(y + ((D % 4 : ℤ) : ZMod p)) / 2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hDAB] at hy
      field_simp
      linear_combination hy
    · field_simp; ring

theorem card_roots_two (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ((Finset.univ.filter fun x : ZMod 2 => x ^ 2 - ((D % 4 : ℤ) : ZMod 2) * x - ((D / 4 : ℤ) : ZMod 2) = 0).card
      : ℤ) = kroneckerFun D 2 + 1 := by
  have hA : ((D / 4 : ℤ) : ZMod 2) = (((D / 4) % 2 : ℤ) : ZMod 2) := by
    exact (ZMod.intCast_mod (D / 4) 2).symm
  rw [hA]
  unfold kroneckerFun
  rcases hD with h | h
  · rw [h, if_neg (by omega), if_neg (by omega)]
    rcases Int.emod_two_eq_zero_or_one (D / 4) with h' | h' <;> rw [h'] <;> decide
  · rw [h, if_pos rfl, show ((2 : ℕ) : ℤ) = 2 from rfl, jacobiSym.at_two (show Odd D.natAbs by rw [Nat.odd_iff]; omega), ZMod.χ₈_nat_eq_if_mod_eight]
    rcases Int.emod_two_eq_zero_or_one (D / 4) with h' | h'
    · rw [h', if_neg (by omega), if_pos (by omega)]; decide
    · rw [h', if_neg (by omega), if_neg (by omega)]; decide

/-- **`χ_D(p) + 1` is the number of roots of `X² - B X - A` mod `p`**, at every prime `p`. -/
theorem kroneckerFun_prime (hD : D % 4 = 0 ∨ D % 4 = 1) (p : ℕ) [Fact p.Prime] :
    ((Finset.univ.filter fun x : ZMod p => x ^ 2 - ((D % 4 : ℤ) : ZMod p) * x - ((D / 4 : ℤ) : ZMod p) = 0).card
      : ℤ) = kroneckerFun D p + 1 := by
  by_cases hp2 : p = 2
  · subst hp2; exact card_roots_two hD
  · rw [card_roots_odd hD p hp2, kroneckerFun_odd hD ((Fact.out : p.Prime).odd_of_ne_two hp2)]

end V9Quad
