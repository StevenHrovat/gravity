/-
GUID v9 / BSD, step 3: the card. Proved structure plus exactly the named open step; known theorems not in Lean are named
[external] hypotheses, not open steps. Released under Apache 2.0.
-/
import V9BSD.Faithful
import ProofPhase.Unified.BSDAPI

/-!
# The BSD card (rank part, over `ℚ`)

* **Two bounds** (`bsd_iff_bounds`): with a continuation, BSD is `rank ≤ order` and `order ≤ rank` (D6 VII.1.2a names
  both: "a bound rank ≤ order" and "a construction of r points from a zero of order r").
* **What is known goes in [external] slots**: Gross-Zagier-Kolyvagin with modularity (`GrossZagierKolyvagin`: order at
  most `1` gives rank = order), Hasse (`Arsenal.BSD.Hasse`: makes the order finite, through IM's
  `order_ne_top_rat`), modularity (the continuation).
* **The open step** (`HighOrderBSD`): for every `n ≥ 2`, order `n` gives rank `n`. It splits into the two named halves
  `RankLeOrderHigh` and `PointsFromZero` (`highOrder_iff`).
* **Exactly the residue** (`card_iff`): given the [external] slots, `BSDStatement W ↔ HighOrderBSD W Λ`. So the open step
  is not stronger than BSD: it is BSD with the known cases removed, nothing added.
* **Down to a counterexample's shape** (`counterexample_shape`, D6's reductio method): if BSD fails for `W`, there is an
  `n ≥ 2` with order `n` and rank `≠ n`. No contradiction is reached; that is where the reduction stops.
* **The card** (`problem`) in D6's form layer, and its link to formal-conjectures' `WeakBSD` (`card_weakBSD`).
-/

noncomputable section

namespace V9BSD.Card

open Arsenal.BSD ProofPhase.API Filter Topology

variable (W : WeierstrassCurve ℚ) (Λ : ℂ → ℂ)

/-! ## 1. The named statements -/

/-- **Gross-Zagier-Kolyvagin** (Gross-Zagier 1986, Kolyvagin 1988-90, with modularity): analytic rank at most `1`
gives rank = analytic rank. [external]: not in Lean. -/
def GrossZagierKolyvagin : Prop := analyticOrderAt Λ 1 ≤ 1 → algRank W = analyticOrderAt Λ 1

/-- **The open step**: for every `n ≥ 2`, a zero of order `n` at `s = 1` gives rank `n`. [open] -/
def HighOrderBSD : Prop := ∀ n : ℕ, 2 ≤ n → analyticOrderAt Λ 1 = n → algRank W = n

/-- **Half 1, the bound**: for every `n ≥ 2`, a zero of order `n` gives rank at most `n`. [open] -/
def RankLeOrderHigh : Prop := ∀ n : ℕ, 2 ≤ n → analyticOrderAt Λ 1 = n → algRank W ≤ n

/-- **Half 2, the construction**: for every `n ≥ 2`, a zero of order `n` gives `n` independent rational points.
[open]; no construction of two or more independent points from a higher zero is known (D6 VII.1.2a). -/
def PointsFromZero : Prop := ∀ n : ℕ, 2 ≤ n → analyticOrderAt Λ 1 = n → (n : ℕ∞) ≤ algRank W

/-! ## 2. Structure, proved -/

/-- **BSD is two bounds.** -/
theorem bsd_iff_bounds {W : WeierstrassCurve ℚ} {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ) :
    BSDStatement W ↔ algRank W ≤ analyticOrderAt Λ 1 ∧ analyticOrderAt Λ 1 ≤ algRank W := by
  rw [bsdStatement_iff hΛ, le_antisymm_iff]

/-- **The open step is its two halves.** -/
theorem highOrder_iff : HighOrderBSD W Λ ↔ RankLeOrderHigh W Λ ∧ PointsFromZero W Λ := by
  constructor
  · intro h
    exact ⟨fun n hn ho => (h n hn ho).le, fun n hn ho => (h n hn ho).ge⟩
  · rintro ⟨h1, h2⟩ n hn ho
    exact le_antisymm (h1 n hn ho) (h2 n hn ho)

/-- **The card's proof**: the [external] slots and the open step give BSD. -/
theorem bsd_of_card {W : WeierstrassCurve ℚ} {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ)
    (hH : Arsenal.R136a1 "Hasse" (Hasse W)) (hGZK : GrossZagierKolyvagin W Λ) (hHigh : HighOrderBSD W Λ) :
    BSDStatement W := by
  rw [bsdStatement_iff hΛ]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (order_ne_top_rat hΛ hH)
  by_cases h : n ≤ 1
  · exact hGZK (by rw [← hn]; exact_mod_cast h)
  · rw [← hn]; exact hHigh n (by omega) hn.symm

/-- **BSD gives the open step** (with any continuation). -/
theorem highOrder_of_bsd {W : WeierstrassCurve ℚ} {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ) (h : BSDStatement W) :
    HighOrderBSD W Λ := fun _ _ ho => ((bsdStatement_iff hΛ).1 h).trans ho

/-- **The open step is exactly the residue**: given the [external] slots, BSD for `W` is the open step. -/
theorem card_iff {W : WeierstrassCurve ℚ} {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ)
    (hH : Arsenal.R136a1 "Hasse" (Hasse W)) (hGZK : GrossZagierKolyvagin W Λ) :
    BSDStatement W ↔ HighOrderBSD W Λ :=
  ⟨highOrder_of_bsd hΛ, bsd_of_card hΛ hH hGZK⟩

/-- **The shape of a counterexample** (the reductio, broken down): if BSD fails for `W`, then (given the [external]
slots) there is an `n ≥ 2` such that `L(E, s)` has a zero of order exactly `n` at `s = 1` and the rank is not `n`. -/
theorem counterexample_shape {W : WeierstrassCurve ℚ} {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ)
    (hH : Arsenal.R136a1 "Hasse" (Hasse W)) (hGZK : GrossZagierKolyvagin W Λ) (hno : ¬ BSDStatement W) :
    ∃ n : ℕ, 2 ≤ n ∧ analyticOrderAt Λ 1 = n ∧ algRank W ≠ n := by
  by_contra hc
  push Not at hc
  exact hno (bsd_of_card hΛ hH hGZK hc)

/-- **Under BSD, `E(ℚ)` is infinite exactly when `L(E, 1) = 0`** (IM's `existence_line`, D6 VII.3.5b), here from the
open step and the [external] slots. -/
theorem existence_line_of_card (W : WeierstrassCurve ℚ) [W.IsElliptic] {Λ : ℂ → ℂ} (hΛ : IsContinuation W Λ)
    (hH : Arsenal.R136a1 "Hasse" (Hasse W)) (hGZK : GrossZagierKolyvagin W Λ) (hHigh : HighOrderBSD W Λ) :
    Infinite (Pts W) ↔ Λ 1 = 0 :=
  existence_line W hΛ (bsd_of_card hΛ hH hGZK hHigh)

/-! ## 3. The card in D6's form layer -/

/-- **The input**: an elliptic curve over `ℚ`, a function `Λ`, and the [external] theorems that make `Λ` the curve's
L-function near `s = 1` and fill the known cases. `Λ` is not free: `cont` pins it to Mathlib's `W.LSeries`. -/
structure Input where
  W : WeierstrassCurve ℚ
  [ell : W.IsElliptic]
  Λ : ℂ → ℂ
  cont : External "modularity (Wiles; Taylor-Wiles; Breuil-Conrad-Diamond-Taylor) with Hecke: L(E, s) continues"
    (IsContinuation W Λ)
  hasse : External "Hasse 1933-36 at every prime, Mathlib's local factors" (Arsenal.R136a1 "Hasse" (Hasse W))
  gzk : External "Gross-Zagier 1986, Kolyvagin 1988-90, with modularity" (GrossZagierKolyvagin W Λ)

attribute [instance] Input.ell

/-- **BSD (rank part) as a v9 card.** Open step: `HighOrderBSD`. Conclusion: BSD for the curve, and the existence line. -/
def problem : Problem where
  name := "Birch and Swinnerton-Dyer, rank part, v9: the case order >= 2"
  Input := Input
  Open i := OpenStep "BSD for analytic order >= 2: order n gives rank n" (HighOrderBSD i.W i.Λ)
  Concl i := BSDStatement i.W ∧ (Infinite (Pts i.W) ↔ i.Λ 1 = 0)
  sources := ["modularity", "Hasse", "Gross-Zagier", "Kolyvagin"]
  proved i h := ⟨bsd_of_card i.cont i.hasse i.gzk h, existence_line_of_card i.W i.cont i.hasse i.gzk h⟩

/-- **The open step of the card is equivalent to its conclusion's first part**: the card adds nothing to BSD. -/
theorem problem_open_iff (i : Input) : problem.Open i ↔ BSDStatement i.W :=
  (card_iff i.cont i.hasse i.gzk).symm

/-- **The card's conclusion is formal-conjectures' `WeakBSD`**, given Mordell-Weil and an entire continuation
([external] over `ℚ`). -/
theorem card_weakBSD (i : Input) (h : problem.Open i) (hMW : MordellWeil i.W) {L : ℂ → ℂ}
    (hL : EntireContinuation i.W L) : FC.WeakBSD i.W :=
  (bsdStatement_iff_weakBSD i.W hMW hL).1 (problem.holds i h).1

end V9BSD.Card
