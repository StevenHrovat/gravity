/-
GUID v9 / GRH, quadratic fields, piece 4: `ζ_K = ζ · L(χ_D)` on `Re s > 1`, hence ERH for every quadratic field
given the external Dirichlet hypothesis. Mathlib-native: imports Mathlib and this project only.
-/
import V9Quad.IdealCount
import V9Quad.LocalCount
import V9Quad.Reduction

set_option linter.deprecated false

noncomputable section

open ArithmeticFunction NumberField Ideal

namespace V9Quad

variable (K : Type*) [Field K] [NumberField K]

/-- The ideal-count arithmetic function `n ↦ #{I : N(I) = n}` (value `0` at `0`). -/
def idealCount : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ), if_pos rfl⟩

theorem idealCount_apply {n : ℕ} (hn : n ≠ 0) :
    idealCount K n = (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ) := if_neg hn

theorem isMultiplicative_idealCount : (idealCount K).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn hmn => ?_⟩
  · rw [idealCount_apply K one_ne_zero, Nat.cast_eq_one, Nat.card_eq_one_iff_exists]
    exact ⟨⟨⊤, absNorm_top⟩, fun ⟨I, hI⟩ => Subtype.ext (absNorm_eq_one_iff.1 hI)⟩
  · rw [idealCount_apply K (mul_ne_zero hm hn), idealCount_apply K hm, idealCount_apply K hn,
      card_absNorm_mul hm hn hmn, Nat.cast_mul]

/-- `χ_D` as an arithmetic function. -/
def kroneckerArith (D : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (kroneckerFun D n : ℂ), if_pos rfl⟩

theorem kroneckerArith_apply (D : ℤ) {n : ℕ} (hn : n ≠ 0) : kroneckerArith D n = (kroneckerFun D n : ℂ) :=
  if_neg hn

theorem isMultiplicative_kroneckerArith (D : ℤ) : (kroneckerArith D).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [kroneckerArith_apply D one_ne_zero, kroneckerFun_one, Int.cast_one], fun {m n} hm hn _ => ?_⟩
  rw [kroneckerArith_apply D (mul_ne_zero hm hn), kroneckerArith_apply D hm, kroneckerArith_apply D hn,
    kroneckerFun_mul, Int.cast_mul]

theorem kroneckerFun_pow (D : ℤ) (p i : ℕ) : kroneckerFun D (p ^ i) = kroneckerFun D p ^ i := by
  induction i with
  | zero => simp [kroneckerFun_one]
  | succ i ih => rw [pow_succ, kroneckerFun_mul, ih, pow_succ]

theorem norm_kroneckerFun_le (D : ℤ) (n : ℕ) : ‖(kroneckerFun D n : ℂ)‖ ≤ 1 := by
  have : kroneckerFun D n = 0 ∨ kroneckerFun D n = 1 ∨ kroneckerFun D n = -1 := by
    unfold kroneckerFun
    split_ifs
    · exact jacobiSym.trichotomy _ _
    · exact jacobiSym.trichotomy _ _
    · left; rfl
  rcases this with h | h | h <;> simp [h]

variable [Algebra.IsQuadraticExtension ℚ K]

/-- **The ideal-count identity**: `#{I : N(I) = n} = Σ_{d ∣ n} χ_D(d)` (as arithmetic functions: `a = 1 * χ_D`). -/
theorem idealCount_eq : idealCount K = (zeta : ArithmeticFunction ℂ) * kroneckerArith (discr K) := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_idealCount K) _
    (isMultiplicative_zeta.natCast.mul (isMultiplicative_kroneckerArith _))).2 fun p i hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  rw [idealCount_apply K (pow_ne_zero _ hp.ne_zero), coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (card_absNorm_prime_pow K p i)
  simp only [Int.cast_natCast] at h
  rw [h]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kroneckerArith_apply _ (pow_ne_zero _ hp.ne_zero), kroneckerFun_pow]
  push_cast; rfl

theorem discr_ne_zero' : discr K ≠ 0 := discr_ne_zero K

/-- **The quadratic factorisation** `ζ_K(s) = ζ(s) · L(χ_D, s)` for `Re s > 1`. -/
theorem dedekindZeta_eq_mul {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s *
      @DirichletCharacter.LFunction (kroneckerLevel (discr K)) ⟨kroneckerLevel_ne_zero (discr_ne_zero' K)⟩
        (kroneckerChar (discr K) (discr_ne_zero' K)) s := by
  have : NeZero (kroneckerLevel (discr K)) := ⟨kroneckerLevel_ne_zero (discr_ne_zero' K)⟩
  have hz : LSeriesSummable (fun n => ((zeta : ArithmeticFunction ℂ) n)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => by
      rw [natCoe_apply, zeta_apply_ne hn]; simp) hs
  have hk : LSeriesSummable (fun n => kroneckerArith (discr K) n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => by
      rw [kroneckerArith_apply _ hn]; exact norm_kroneckerFun_le _ _) hs
  rw [dedekindZeta]
  rw [show LSeries (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s =
      LSeries (fun n => idealCount K n) s from LSeries_congr (fun {n} hn => (idealCount_apply K hn).symm) s]
  rw [idealCount_eq, LSeries_mul' hz hk]
  congr 1
  · rw [← LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_congr (fun {n} _ => natCoe_apply) s
  · rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [kroneckerArith_apply _ hn, kroneckerChar_natCast]

/-- The level vector `(1, level(χ_D))` and the characters `(1, χ_D)`. -/
def levels : Fin 2 → ℕ := Fin.cons 1 fun _ => kroneckerLevel (discr K)

theorem levels_neZero : ∀ i, NeZero (levels K i) :=
  Fin.cases (inferInstanceAs (NeZero 1)) fun _ => ⟨kroneckerLevel_ne_zero (discr_ne_zero' K)⟩

def chars : ∀ i, DirichletCharacter ℂ (levels K i) :=
  Fin.cases (motive := fun i => DirichletCharacter ℂ (levels K i)) (1 : DirichletCharacter ℂ 1)
    fun _ => kroneckerChar (discr K) (discr_ne_zero' K)

/-- **Every quadratic field has a Dirichlet factorisation** (`V9GRH.DirichletFactorization`). -/
theorem dirichletFactorization_quadratic : V9GRH.DirichletFactorization K := by
  refine ⟨2, levels K, levels_neZero K, chars K, fun s hs => ?_⟩
  rw [Fin.prod_univ_two, dedekindZeta_eq_mul K hs]
  congr 1
  exact (congrFun (@DirichletCharacter.LFunction_modOne_eq (chars K 0)) s).symm

/-- **ERH for every quadratic field, given the external Dirichlet hypothesis `(H_D)`.** -/
theorem erh_quadratic (hD : V9GRH.DirichletLZerosOnLine) : V9GRH.ExtendedRiemannHypothesis K :=
  V9GRH.erh_of_factorization hD (dirichletFactorization_quadratic K)

end V9Quad
