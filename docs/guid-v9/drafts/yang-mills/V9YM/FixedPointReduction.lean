/-
GUID v9 / Yang-Mills: what NoFixedPoint really asks for (2026-12-10, council round 5). Released under Apache 2.0.

Claim discipline. Everything below is [Lean], elementary, and about real functions only. It says nothing about the
Wilson measure. Its job is to isolate the open step exactly:

* §1 One-scale conjugacy. If the continuum twist angle is a function `f` of physical box size and the step map satisfies
  `τ (f x) = f (2x)`, then `NoFixedPoint τ a b` holds iff `f (2x) > f x` wherever `f x ∈ [a,b]`; strict monotonicity of `f`
  suffices, and one "doubling plateau" `f (2x) = f x` (scale invariance, as in critical 2D Ising) kills it.
* §2 Bypass. The card does not need `NoFixedPoint` at all. It needs one doubling `J` at which every cutoff's angle is
  above `π/8`. That follows from (i) a continuum angle `F J > π/8 + η` and (ii) artefacts `≤ η` at that `J`; and
  conversely a cutoff-uniform crossing forces the continuum angle to reach `π/8` at some `J ≤ N`.
  So the open step is: a continuum limit of the twist angle with uniform artefact control, whose value exceeds `π/8`
  at a finite physical size. Via `θ = arctan (Z_tw/Z)` that is `Z_tw/Z > √2 − 1`, a quantitative form of the
  vortex-free-energy confinement criterion (`Z_tw/Z → 1`, i.e. `θ → π/4`), which suffices by §2c.
-/
import Mathlib
import V9YM.NoFixedPoint

open Set Real Filter Topology

namespace V9YM.FixedPointReduction

open V9YM.NoFixedPoint

/-! ## 1. One-scale conjugacy -/

/-- **Strictly increasing continuum angle ⇒ NoFixedPoint.** `S` = physical sizes (positive, closed under doubling),
`f` = continuum twist angle, `τ (f x) = f (2x)`, and every angle of the stretch is attained. -/
theorem noFixedPoint_of_strictMono {f τ : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}
    (hS : ∀ x ∈ S, 2 * x ∈ S) (hpos : ∀ x ∈ S, 0 < x) (hmono : StrictMonoOn f S)
    (hconj : ∀ x ∈ S, τ (f x) = f (2 * x)) (hsurj : Icc a b ⊆ f '' S) : NoFixedPoint τ a b := by
  intro θ hθ
  obtain ⟨x, hx, rfl⟩ := hsurj hθ
  rw [hconj x hx]
  exact hmono hx (hS x hx) (by linarith [hpos x hx])

/-- **The exact equivalence under conjugacy**: NoFixedPoint ⟺ the angle rises over every doubling that starts in the
stretch. -/
theorem noFixedPoint_iff_rises {f τ : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}
    (hconj : ∀ x ∈ S, τ (f x) = f (2 * x)) (hsurj : Icc a b ⊆ f '' S) :
    NoFixedPoint τ a b ↔ ∀ x ∈ S, f x ∈ Icc a b → f x < f (2 * x) := by
  constructor
  · intro h x hx hm
    rw [← hconj x hx]; exact h _ hm
  · intro h θ hθ
    obtain ⟨x, hx, rfl⟩ := hsurj hθ
    rw [hconj x hx]; exact h x hx hθ

/-- **One doubling plateau kills NoFixedPoint** (the critical-Ising mechanism: a scale-invariant point). -/
theorem not_noFixedPoint_of_plateau {f τ : ℝ → ℝ} {x a b : ℝ}
    (hconj : τ (f x) = f (2 * x)) (hplat : f (2 * x) = f x) (hmem : f x ∈ Icc a b) :
    ¬ NoFixedPoint τ a b := by
  intro h
  have := h _ hmem
  rw [hconj, hplat] at this
  exact lt_irrefl _ this

/-- **Scale invariance is a fixed point everywhere**: a constant continuum angle (critical point) is fixed by `τ`. -/
theorem fixed_of_constant {f τ : ℝ → ℝ} {S : Set ℝ} {θs : ℝ} (hS : ∀ x ∈ S, 2 * x ∈ S)
    (hconst : ∀ x ∈ S, f x = θs) (hconj : ∀ x ∈ S, τ (f x) = f (2 * x)) {x : ℝ} (hx : x ∈ S) : τ θs = θs := by
  have h1 := hconj x hx
  rw [hconst x hx, hconst _ (hS x hx)] at h1
  exact h1

/-! ## 2. Bypass: what the card actually needs -/

/-- **(2a) Continuum crossing + artefact control at one doubling ⇒ every cutoff crosses there.** -/
theorem cross_of_continuum {ι : Type*} {θ : ι → ℕ → ℝ} {F : ℕ → ℝ} {b η : ℝ} {J : ℕ}
    (hJ : b + η < F J) (hart : ∀ i, |θ i J - F J| ≤ η) : ∀ i, b < θ i J := by
  intro i
  have := (abs_le.mp (hart i)).1
  linarith

/-- **(2b) Conversely**: if the lattice angles converge (cutoff `i → ∞`) at every doubling and every cutoff crosses `b`
within `N` doublings, then the continuum angle reaches `b` at some doubling `J ≤ N`. -/
theorem continuum_reaches_of_uniform_cross {θ : ℕ → ℕ → ℝ} {F : ℕ → ℝ} {b : ℝ} {N : ℕ}
    (hlim : ∀ j, Tendsto (fun i => θ i j) atTop (𝓝 (F j)))
    (hcross : ∀ i, ∃ J ≤ N, b < θ i J) : ∃ J ≤ N, b ≤ F J := by
  by_contra h
  push Not at h
  have hev : ∀ J ∈ Finset.range (N + 1), ∀ᶠ i in atTop, θ i J < b := fun J hJ =>
    (hlim J).eventually (gt_mem_nhds (h J (Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ))))
  obtain ⟨i, hi⟩ := ((Filter.eventually_all_finset _).2 hev).exists
  obtain ⟨J, hJN, hJ⟩ := hcross i
  exact lt_asymm hJ (hi J (Finset.mem_range.mpr (Nat.lt_succ_of_le hJN)))

/-- **(2c) Confinement form**: if the continuum angle tends to a limit above `b + η` (for the 't Hooft criterion
`Z_tw/Z → 1` the limit is `π/4`) and the artefacts are `≤ η` at every doubling, some doubling `J` is a crossing for
every cutoff. No fixed-point hypothesis is used. -/
theorem cross_of_confinement {ι : Type*} {θ : ι → ℕ → ℝ} {F : ℕ → ℝ} {b η lim : ℝ}
    (hF : Tendsto F atTop (𝓝 lim)) (hgap : b + η < lim) (hart : ∀ i J, |θ i J - F J| ≤ η) :
    ∃ J, ∀ i, b < θ i J := by
  obtain ⟨J, hJ⟩ := (hF.eventually (lt_mem_nhds hgap)).exists
  exact ⟨J, cross_of_continuum hJ (fun i => hart i J)⟩

/-- **(2d) The hand-over angle in ratio form**: `π/8 < arctan r ⟺ √2 − 1 < r`. So "the continuum angle exceeds `π/8`"
is literally "the continuum twist ratio `Z_tw/Z` exceeds `√2 − 1`". -/
theorem pi_div_eight_lt_arctan_iff (r : ℝ) : π / 8 < arctan r ↔ √2 - 1 < r := by
  rw [← arctan_sqrt_two_sub_one]
  exact arctan_lt_arctan_iff

/-- With the confinement limit `π/4`, any artefact bound `η < π/8` leaves room: `π/8 + η < π/4`. -/
theorem room_at_confinement {η : ℝ} (hη : η < π / 8) : π / 8 + η < π / 4 := by
  linarith [pi_pos]

/-- **The critical-Ising value lies below the hand-over value**: with `s = 2^{1/4}` (so `s⁴ = 2`, `s > 0`),
`s/(2 + s) < √2 − 1`. (The value `2^{1/4}/(2+2^{1/4}) = 0.3729` of the square-torus Ising twist ratio is [classical],
not derived here; this only checks the comparison.) -/
theorem ising_ratio_lt {s : ℝ} (hs : 0 < s) (h4 : s ^ 4 = 2) : s / (2 + s) < √2 - 1 := by
  have hsq : √2 = s ^ 2 := by
    rw [← h4, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq, div_lt_iff₀ (by linarith)]
  -- need s < (s^2 - 1)(2 + s), i.e. 0 < s^3 + 2 s^2 - 2 s - 2; s > 1.18 since 1.18^4 < 2
  have h118 : (1.18 : ℝ) < s := by
    by_contra hc
    push Not at hc
    have : s ^ 4 ≤ (1.18 : ℝ) ^ 4 := by gcongr
    norm_num at this; linarith
  nlinarith [sq_nonneg (s - 1.18), mul_pos hs hs]

end V9YM.FixedPointReduction
