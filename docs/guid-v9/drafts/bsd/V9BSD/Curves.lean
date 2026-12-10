/-
GUID v9 / BSD, step 4: four test curves (Cremona 11a1, 37a1, 389a1, 5077a1), what Lean checks about them, and the known
values as [external] inputs. Released under Apache 2.0.
-/
import V9BSD.Card

/-!
# Four curves

For each: the integral model and its base change to `ℚ`, the discriminant (kernel), ellipticity, and generators found by
PARI's 2-descent and saturation (`numerics/pari_check.log`) checked to lie on the curve (kernel). Traces of Frobenius at
small primes: a few by the kernel (`decide`), the rest compared at build time against PARI's `ellap` (`#guard`; a build
check, not a kernel proof).

`bsd_of_known`: with the known rank and the known order of the zero as [external] inputs (LMFDB; for 5077a1 Buhler-Gross-
Zagier 1985; for 389a1 the order 2 is a certified computation and the rank 2 a descent), BSD holds for the curve. These are
instances of the card's open step filled by others, not new results.
-/

noncomputable section

namespace V9BSD.Curves

open Arsenal.BSD ProofPhase.API

/-- 11a1: `y² + y = x³ - x² - 10x - 20`. -/
def E11Z : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩
/-- 37a1: `y² + y = x³ - x`. -/
def E37Z : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩
/-- 389a1: `y² + y = x³ + x² - 2x`. -/
def E389Z : WeierstrassCurve ℤ := ⟨0, 1, 1, -2, 0⟩
/-- 5077a1: `y² + y = x³ - 7x + 6`. -/
def E5077Z : WeierstrassCurve ℤ := ⟨0, 0, 1, -7, 6⟩

def E11 : WeierstrassCurve ℚ := E11Z.map (Int.castRingHom ℚ)
def E37 : WeierstrassCurve ℚ := E37Z.map (Int.castRingHom ℚ)
def E389 : WeierstrassCurve ℚ := E389Z.map (Int.castRingHom ℚ)
def E5077 : WeierstrassCurve ℚ := E5077Z.map (Int.castRingHom ℚ)

theorem E11Z_Δ : E11Z.Δ = -161051 := by decide
theorem E37Z_Δ : E37Z.Δ = 37 := by decide
theorem E389Z_Δ : E389Z.Δ = 389 := by decide
theorem E5077Z_Δ : E5077Z.Δ = 5077 := by decide

theorem E11_Δ : E11.Δ = -161051 := by rw [E11, WeierstrassCurve.map_Δ, E11Z_Δ]; norm_num
theorem E37_Δ : E37.Δ = 37 := by rw [E37, WeierstrassCurve.map_Δ, E37Z_Δ]; norm_num
theorem E389_Δ : E389.Δ = 389 := by rw [E389, WeierstrassCurve.map_Δ, E389Z_Δ]; norm_num
theorem E5077_Δ : E5077.Δ = 5077 := by rw [E5077, WeierstrassCurve.map_Δ, E5077Z_Δ]; norm_num

instance : E11.IsElliptic := ⟨isUnit_iff_ne_zero.2 (by rw [E11_Δ]; norm_num)⟩
instance : E37.IsElliptic := ⟨isUnit_iff_ne_zero.2 (by rw [E37_Δ]; norm_num)⟩
instance : E389.IsElliptic := ⟨isUnit_iff_ne_zero.2 (by rw [E389_Δ]; norm_num)⟩
instance : E5077.IsElliptic := ⟨isUnit_iff_ne_zero.2 (by rw [E5077_Δ]; norm_num)⟩

/-- The saturated generators from PARI lie on the curves: 37a1 `(0, -1)`; 389a1 `(0, -1)`, `(1, 0)`; 5077a1 `(1, -1)`,
`(2, -1)`, `(0, -3)`. (That they are independent and generate is [external]: descent and saturation, LMFDB.) -/
theorem generators_on_curves :
    E37.toAffine.Equation 0 (-1) ∧
    E389.toAffine.Equation 0 (-1) ∧ E389.toAffine.Equation 1 0 ∧
    E5077.toAffine.Equation 1 (-1) ∧ E5077.toAffine.Equation 2 (-1) ∧ E5077.toAffine.Equation 0 (-3) := by
  simp only [WeierstrassCurve.Affine.equation_iff, E37, E389, E5077, E37Z, E389Z, E5077Z, WeierstrassCurve.map]
  norm_num

/-- Traces of Frobenius by the kernel: 37a1 at `p = 2, 3, 5`: `-2, -3, -2` (PARI `ellap`: the same). -/
theorem E37_traces : frobTrace (reduceMod E37Z 2) = -2 ∧ frobTrace (reduceMod E37Z 3) = -3 ∧
    frobTrace (reduceMod E37Z 5) = -2 := by decide

/- Build-time comparison with PARI's `ellap` at the primes below 50 of good reduction (`#guard`, not kernel proofs). -/
#guard [frobTrace (reduceMod E11Z 2), frobTrace (reduceMod E11Z 3), frobTrace (reduceMod E11Z 5), frobTrace (reduceMod E11Z 7), frobTrace (reduceMod E11Z 13), frobTrace (reduceMod E11Z 17), frobTrace (reduceMod E11Z 19), frobTrace (reduceMod E11Z 23), frobTrace (reduceMod E11Z 29), frobTrace (reduceMod E11Z 31), frobTrace (reduceMod E11Z 37), frobTrace (reduceMod E11Z 41), frobTrace (reduceMod E11Z 43), frobTrace (reduceMod E11Z 47)] =
  [-2, -1, 1, -2, 4, -2, 0, -1, 0, 7, 3, -8, -6, 8]
#guard [frobTrace (reduceMod E37Z 2), frobTrace (reduceMod E37Z 3), frobTrace (reduceMod E37Z 5), frobTrace (reduceMod E37Z 7), frobTrace (reduceMod E37Z 11), frobTrace (reduceMod E37Z 13), frobTrace (reduceMod E37Z 17), frobTrace (reduceMod E37Z 19), frobTrace (reduceMod E37Z 23), frobTrace (reduceMod E37Z 29), frobTrace (reduceMod E37Z 31), frobTrace (reduceMod E37Z 41), frobTrace (reduceMod E37Z 43), frobTrace (reduceMod E37Z 47)] =
  [-2, -3, -2, -1, -5, -2, 0, 0, 2, 6, -4, -9, 2, -9]
#guard [frobTrace (reduceMod E389Z 2), frobTrace (reduceMod E389Z 3), frobTrace (reduceMod E389Z 5), frobTrace (reduceMod E389Z 7), frobTrace (reduceMod E389Z 11), frobTrace (reduceMod E389Z 13), frobTrace (reduceMod E389Z 17), frobTrace (reduceMod E389Z 19), frobTrace (reduceMod E389Z 23), frobTrace (reduceMod E389Z 29), frobTrace (reduceMod E389Z 31), frobTrace (reduceMod E389Z 37), frobTrace (reduceMod E389Z 41), frobTrace (reduceMod E389Z 43), frobTrace (reduceMod E389Z 47)] =
  [-2, -2, -3, -5, -4, -3, -6, 5, -4, -6, 4, -8, -3, 12, -2]
#guard [frobTrace (reduceMod E5077Z 2), frobTrace (reduceMod E5077Z 3), frobTrace (reduceMod E5077Z 5), frobTrace (reduceMod E5077Z 7), frobTrace (reduceMod E5077Z 11), frobTrace (reduceMod E5077Z 13), frobTrace (reduceMod E5077Z 17), frobTrace (reduceMod E5077Z 19), frobTrace (reduceMod E5077Z 23), frobTrace (reduceMod E5077Z 29), frobTrace (reduceMod E5077Z 31), frobTrace (reduceMod E5077Z 37), frobTrace (reduceMod E5077Z 41), frobTrace (reduceMod E5077Z 43), frobTrace (reduceMod E5077Z 47)] =
  [-2, -3, -4, -4, -6, -4, -4, -7, -6, -6, -2, 0, 0, -8, -9]

/-- **BSD from known values**: a continuation, the rank `n` and the order `n` as [external] inputs give `BSDStatement`. -/
theorem bsd_of_known {W : WeierstrassCurve ℚ} {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ) (n : ℕ)
    (hr : External "the rank (descent, generators)" (algRank W = n))
    (ho : External "the order of the zero (certified computation)" (analyticOrderAt Λ 1 = n)) : BSDStatement W :=
  (bsdStatement_iff hΛ).2 (hr.trans ho.symm)

/-- **5077a1 fills the open step at `n = 3`** from its known values (Buhler-Gross-Zagier 1985: order exactly 3, rank 3):
the card's open step holds for it, with no general theorem. -/
theorem E5077_open {Λ : ℂ → ℂ} (hΛ : IsContinuation E5077 Λ)
    (hr : External "Buhler-Gross-Zagier 1985; LMFDB 5077.a1: rank 3" (algRank E5077 = 3))
    (ho : External "Buhler-Gross-Zagier 1985: L(E, s) has a zero of order exactly 3 at s = 1" (analyticOrderAt Λ 1 = 3)) :
    Card.HighOrderBSD E5077 Λ :=
  Card.highOrder_of_bsd hΛ (bsd_of_known hΛ 3 hr ho)

end V9BSD.Curves
