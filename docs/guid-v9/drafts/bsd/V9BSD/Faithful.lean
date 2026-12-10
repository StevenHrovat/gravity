/-
GUID v9 / BSD, step 1: is D6's (IM's) BSD statement the real one? Checked against Mathlib's L-function and against the
formalization in google-deepmind/formal-conjectures (`FormalConjectures/Millennium/BSD.lean`, commit 590d934).
Released under Apache 2.0. The two definitions in `FC` are copied (Apache 2.0, The Formal Conjectures Authors) because
formal-conjectures is pinned to Lean/Mathlib v4.33.1 and cannot be imported into this v4.34.0 project.
-/
import Arsenal.BSD
import Arsenal.BSD.EulerRat
import ProofPhase.API

/-!
# Faithfulness of the statement

* **The L-function is a real object.** `Arsenal.BSD.IsContinuation W Λ` asks `Λ` to equal `W.LSeries` on a right
  half-plane, and `W.LSeries` is Mathlib's `WeierstrassCurve.LSeries` (T. Browning, 2026): the Euler product over all
  primes of `𝓞 K` of the local factors of the *minimal* model (good: `1 - a T + q T²`; split / non-split multiplicative:
  `1 ∓ T`; additive: `1`). So `Λ` is not a free parameter: it is pinned near `s = 1` by the curve (`continuation_unique`).
  This is unlike D6's `YMOneBox`, which took a free cost function.
* **No junk satisfies it.** Mathlib's `LSeries` is `0` where the series does not converge, so `Λ = 0` would be a
  "continuation" if the series converged nowhere; then the order is `⊤`. Under Mordell-Weil the rank is finite
  (`bsd_order_ne_top_of_fg`), and under Hasse the order is finite (`order_ne_top_of_hasse_rat`), so a junk `⊤ = ⊤` cannot
  witness `BSDStatement`.
* **It agrees with formal-conjectures' `WeakBSD`** (`bsdStatement_iff_weakBSD`), given an entire continuation (over `ℚ`:
  modularity, [external]) and Mordell-Weil ([external]; formal-conjectures also takes it as a `sorry`'d instance,
  `EllipticCurveRank.mordell_weil`, and its rank is `finrank`). D6/IM use `analyticOrderAt` on a half-plane continuation
  and the rank in `ℕ∞`; formal-conjectures uses `meromorphicOrderAt` of a global meromorphic continuation and `finrank`.
-/

set_option linter.unusedSectionVars false

namespace V9BSD

open Arsenal.BSD Filter Topology ProofPhase.API

/-! ## 0. The named external inputs of this file (as definitions, so `hypsOn` can see them) -/

/-- **Mordell-Weil** (Mordell 1922, Weil 1929): `E(K)` is finitely generated. [external]; not in Mathlib
(formal-conjectures links M. Stoll's formalization). -/
def MordellWeil {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) : Prop := AddGroup.FG (Pts W)

/-- **An entire continuation** `L` of the L-series, equal to it on `re s > 3/2`: formal-conjectures'
`HasAnalyticContinuation`. Over `ℚ` it is modularity (Wiles; Taylor-Wiles; Breuil-Conrad-Diamond-Taylor) with Hecke's
theory, [external]; over other number fields it is the Hasse-Weil conjecture, open. -/
def EntireContinuation {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s

/-! ## 1. The formal-conjectures statement (copied definitions) -/

namespace FC

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- formal-conjectures `HasseWeil.HasMeromorphicContinuation` (copied). -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- formal-conjectures `WeierstrassCurve.Affine.NumberField.WeakBSD` (copied; `E.Point` for `E : Affine K` is
`Pts E`). -/
def WeakBSD (E : WeierstrassCurve K) : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ (Pts E)

/-- formal-conjectures `HasMeromorphicContinuation.unique` (proof re-done here): two meromorphic continuations agree on a
punctured neighbourhood of every point. -/
theorem HasMeromorphicContinuation.unique {E : WeierstrassCurve K} {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') (x : ℂ) :
    L =ᶠ[𝓝[≠] x] L' := by
  have h2 : meromorphicOrderAt (L - L') 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num)) fun s hs ↦ sub_eq_zero.2 ((hL.2 s hs).trans (hL'.2 s hs).symm)
  have key : meromorphicOrderAt (L - L') x = ⊤ := not_not.1 fun hx ↦
    (hL.1.sub hL'.1).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨x, hx⟩ 2 h2
  exact (meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs ↦ sub_eq_zero.1 hs

end FC

/-! ## 2. The bridge -/

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- An entire continuation is a continuation in IM's sense. -/
theorem EntireContinuation.isContinuation {W : WeierstrassCurve K} {L : ℂ → ℂ} (h : EntireContinuation W L) :
    IsContinuation W L :=
  IsContinuation.of_entire (fun z => (h.1 z).differentiableAt) h.2

/-- An entire continuation is a meromorphic continuation in formal-conjectures' sense. -/
theorem EntireContinuation.hasMeromorphicContinuation {W : WeierstrassCurve K} {L : ℂ → ℂ}
    (h : EntireContinuation W L) : FC.HasMeromorphicContinuation W L :=
  ⟨fun z => (h.1 z).meromorphicAt, h.2⟩

/-- Casting the order: `(n : ℕ∞).map (↑) = (m : ℤ∞)` exactly when `n = m`. -/
theorem map_cast_eq_iff (n : ℕ∞) (m : ℕ) : n.map (Nat.cast : ℕ → ℤ) = ((m : ℤ) : WithTop ℤ) ↔ n = m := by
  have : ((m : ℤ) : WithTop ℤ) = (m : ℕ∞).map (Nat.cast : ℕ → ℤ) := by simp
  rw [this, ENat.map_natCast_inj]

/-- **D6/IM's `BSDStatement` is formal-conjectures' `WeakBSD`**, given Mordell-Weil and an entire continuation (both
[external] over `ℚ`; the second is the open Hasse-Weil conjecture over other number fields). -/
theorem bsdStatement_iff_weakBSD (W : WeierstrassCurve K) (hMW : MordellWeil W) {L : ℂ → ℂ}
    (hL : EntireContinuation W L) : BSDStatement W ↔ FC.WeakBSD W := by
  rw [bsdStatement_iff hL.isContinuation, algRank_eq_finrank W hMW]
  have hm : ∀ L' : ℂ → ℂ, FC.HasMeromorphicContinuation W L' →
      meromorphicOrderAt L' 1 = (analyticOrderAt L 1).map (Nat.cast : ℕ → ℤ) := by
    intro L' hL'
    rw [← (hL.1 1).meromorphicOrderAt_eq]
    exact meromorphicOrderAt_congr (FC.HasMeromorphicContinuation.unique hL' hL.hasMeromorphicContinuation 1)
  constructor
  · intro e
    refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
    rw [hm L hL.hasMeromorphicContinuation, ← e]
    simp
  · rintro ⟨L', hL', e⟩
    rw [hm L' hL'] at e
    exact ((map_cast_eq_iff _ _).1 e).symm

/-! ## 3. No junk witness -/

/-- **Under Mordell-Weil, any witness of `BSDStatement` has a finite order of zero**: the order equals the rank, which
is finite. So `Λ` cannot be eventually zero near `1` (the junk value of a nowhere-convergent `LSeries`). -/
theorem bsd_order_ne_top_of_fg (W : WeierstrassCurve K) (hMW : MordellWeil W) {Λ : ℂ → ℂ}
    (hΛ : IsContinuation W Λ) (h : BSDStatement W) : analyticOrderAt Λ 1 ≠ ⊤ := by
  rw [← (bsdStatement_iff hΛ).1 h]
  exact algRank_ne_top W hMW

/-- Over `ℚ`, the same from Hasse alone (IM's `order_ne_top_rat`), without BSD. -/
theorem order_ne_top_of_hasse_rat {W : WeierstrassCurve ℚ} {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ)
    (hH : Arsenal.R136a1 "Hasse" (Hasse W)) : analyticOrderAt Λ 1 ≠ ⊤ :=
  order_ne_top_rat hΛ hH

end V9BSD
