/-
GUID v9 / Yang-Mills: NoFixedPoint for the twist step-scaling map, as an explicit hypothesis (2026-12-10).
Released under Apache 2.0.

Claim discipline. Everything here is proved in Lean ([Lean]) FROM the stated hypotheses. The hypotheses
`NoFixedPoint` (with continuity), the artefact bound and the start in the stretch are NOT derived from the Wilson
action: deriving them, uniformly in the cutoff, is the open step. `NoPureNeutral` is stated as a definition only; the
implication "NoPureNeutral ⇒ NoFixedPoint" is a reading, not a theorem.

Local copies (marked `[copy]`): `uniform_decrement`, `crossing_within`, `reach_of_noFixedPoint`, `monotone_not_enough`
from `guid-v9/yang-mills/Attempts/R3/MonotoneCrossing.lean` (:47, :56, :76, :107), and `tan_pi_div_four_sub`,
`tan_pi_div_eight` from `V9YM/Angle.lean`. Reason: the V9YM project's `.lake` (its oleans and Mathlib v4.34) is no
longer on the box, so this file is standalone (imports only Mathlib) and checked against the prebuilt Mathlib of
`/workspace/mathecon` (Lean v4.36.0).
-/
import Mathlib

noncomputable section

set_option linter.dupNamespace false

open Set Real

namespace V9YM.NoFixedPoint

/-! ## 0. Local copies of the template lemmas (MonotoneCrossing.lean) -/

/-- [copy] No fixed point on a compact stretch gives a uniform decrement (compactness). -/
theorem uniform_decrement {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b))
    (hnf : ∀ u ∈ Icc a b, σ u < u) : ∃ δ > 0, ∀ u ∈ Icc a b, σ u ≤ u - δ := by
  have hc : ContinuousOn (fun u => u - σ u) (Icc a b) := continuousOn_id.sub hσ
  obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  refine ⟨u0 - σ u0, by linarith [hnf u0 hu0], fun u hu => ?_⟩
  have h : u0 - σ u0 ≤ u - σ u := hmin hu
  linarith

/-- [copy] A uniform decrement on `[a, b]` brings every start `u 0 ≤ b` below `a` within `⌈(b − a)/δ⌉ + 1` steps. -/
theorem crossing_within {u : ℕ → ℝ} {a b δ : ℝ} (hδ : 0 < δ) (h0 : u 0 ≤ b)
    (hstep : ∀ j, a ≤ u j → u j ≤ b → u (j + 1) ≤ u j - δ) :
    ∃ J, J ≤ ⌈(b - a) / δ⌉₊ + 1 ∧ u J < a := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have key : ∀ j : ℕ, j ≤ ⌈(b - a) / δ⌉₊ + 1 → u j ≤ b - j * δ := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have hk' : k ≤ ⌈(b - a) / δ⌉₊ + 1 := Nat.le_of_succ_le hk
      have hu := ih hk'
      have ha := hcon k hk'
      have hkδ : (0 : ℝ) ≤ k * δ := by positivity
      have hb : u k ≤ b := by linarith
      have hs := hstep k ha hb
      push_cast
      linarith
  have h1 := key _ le_rfl
  have h2 := hcon _ le_rfl
  have h3 : (b - a) / δ ≤ (⌈(b - a) / δ⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : (b - a) / δ * δ = b - a := by field_simp
  have h5 : ((⌈(b - a) / δ⌉₊ + 1 : ℕ) : ℝ) * δ > b - a := by
    push_cast
    nlinarith
  linarith

/-- [copy] **No fixed point ⇒ bounded crossing, artefacts included** (the template, inverse-coupling orientation). -/
theorem reach_of_noFixedPoint {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b))
    (hnf : ∀ u ∈ Icc a b, σ u < u) :
    ∃ δ > 0, ∀ (u η : ℕ → ℝ), (∀ j, η j ≤ δ / 2) → u 0 ≤ b →
      (∀ j, a ≤ u j → u j ≤ b → u (j + 1) ≤ σ (u j) + η j) →
      ∃ J, J ≤ ⌈(b - a) / (δ / 2)⌉₊ + 1 ∧ u J < a := by
  obtain ⟨δ, hδ, hdec⟩ := uniform_decrement hab hσ hnf
  refine ⟨δ, hδ, fun u η hη h0 hstep => crossing_within (by linarith) h0 (fun j ha hb => ?_)⟩
  have := hstep j ha hb
  have := hdec (u j) ⟨ha, hb⟩
  linarith [hη j]

/-- [copy] **Monotone running is not enough** (frozen coupling). -/
theorem monotone_not_enough {a b : ℝ} (hab : a ≤ b) :
    ∃ u : ℕ → ℝ, u 0 = b ∧ (∀ j, u (j + 1) ≤ u j) ∧ ∀ j, a ≤ u j :=
  ⟨fun _ => b, rfl, fun _ => le_rfl, fun _ => hab⟩

/-! ## 1. The hypotheses, in angle form

`τ` is the twist step-scaling map on twist angles: `θ(2L) ≈ τ (θ(L))`, with `θ(L) = arctan(Z_tw/Z)` (or its pointwise,
boundary-uniform version, see §4). `[a, b]` is the compact crossover stretch: below `a` the weak-coupling (perturbative)
bookkeeping is in charge, `b = π/8` is the hand-over angle. Angles grow toward the infrared. -/

/-- **NoFixedPoint** (named hypothesis; **open** for SU(2)): on the compact stretch the step strictly raises the angle.
This is the angle form of "no infrared fixed point at nonzero coupling". -/
def NoFixedPoint (τ : ℝ → ℝ) (a b : ℝ) : Prop := ∀ θ ∈ Icc a b, θ < τ θ

/-- **Uniform step bound** (named): every doubling inside the stretch raises the angle by at least `δ > 0`. -/
def UniformStep (τ : ℝ → ℝ) (a b δ : ℝ) : Prop := 0 < δ ∧ ∀ θ ∈ Icc a b, θ + δ ≤ τ θ

/-- **NoFixedPoint + continuity give the uniform step** (compactness; it does not have to be assumed separately). -/
theorem uniformStep_of_noFixedPoint {τ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hτ : ContinuousOn τ (Icc a b))
    (hnf : NoFixedPoint τ a b) : ∃ δ, UniformStep τ a b δ := by
  have hσ : ContinuousOn (fun u => -τ (-u)) (Icc (-b) (-a)) := by
    refine (hτ.comp continuousOn_neg ?_).neg
    intro u hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨δ, hδ, hdec⟩ := uniform_decrement (σ := fun u => -τ (-u)) (by linarith) hσ
    (fun u hu => by have := hnf (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩; linarith)
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  have := hdec (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  simp only [neg_neg] at this
  linarith

/-! ## 2. Crossing within a bounded number of doublings, uniformly in the sequence -/

/-- **Angle crossing from NoFixedPoint** (via the template `reach_of_noFixedPoint`, with `u = −θ`): there is `δ > 0`
such that every angle sequence that starts in the stretch and follows `τ` up to artefacts `η j ≤ δ/2` exceeds `b`
within `⌈(b − a)/(δ/2)⌉ + 1` doublings. The bound depends only on `τ, a, b`. -/
theorem cross_of_noFixedPoint {τ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hτ : ContinuousOn τ (Icc a b))
    (hnf : NoFixedPoint τ a b) :
    ∃ δ > 0, ∀ (θ η : ℕ → ℝ), (∀ j, η j ≤ δ / 2) → a ≤ θ 0 →
      (∀ j, a ≤ θ j → θ j ≤ b → τ (θ j) - η j ≤ θ (j + 1)) →
      ∃ J, J ≤ ⌈(b - a) / (δ / 2)⌉₊ + 1 ∧ b < θ J := by
  have hσ : ContinuousOn (fun u => -τ (-u)) (Icc (-b) (-a)) := by
    refine (hτ.comp continuousOn_neg ?_).neg
    intro u hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨δ, hδ, hreach⟩ := reach_of_noFixedPoint (σ := fun u => -τ (-u)) (by linarith) hσ
    (fun u hu => by have := hnf (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩; linarith)
  refine ⟨δ, hδ, fun θ η hη h0 hstep => ?_⟩
  obtain ⟨J, hJ, hlt⟩ := hreach (fun j => -θ j) η hη (by linarith) (fun j ha hb => by
    have := hstep j (by linarith) (by linarith)
    simp only [neg_neg]; linarith)
  have e : -a - -b = b - a := by ring
  rw [e] at hJ
  exact ⟨J, hJ, by linarith⟩

/-- **Uniform in the cutoff.** One bound `N` serves every cutoff `i` of a family of angle sequences. -/
theorem cross_uniform {ι : Type*} {τ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hτ : ContinuousOn τ (Icc a b))
    (hnf : NoFixedPoint τ a b) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (θ η : ι → ℕ → ℝ), (∀ i j, η i j ≤ δ / 2) → (∀ i, a ≤ θ i 0) →
      (∀ i j, a ≤ θ i j → θ i j ≤ b → τ (θ i j) - η i j ≤ θ i (j + 1)) →
      ∀ i, ∃ J ≤ N, b < θ i J := by
  obtain ⟨δ, hδ, h⟩ := cross_of_noFixedPoint hab hτ hnf
  exact ⟨δ, hδ, _, fun θ η hη h0 hs i => h (θ i) (η i) (hη i) (h0 i) (hs i)⟩

/-- **The π/8 crossing**: the case `b = π/8`, the hand-over angle. -/
theorem cross_pi_div_eight {ι : Type*} {τ : ℝ → ℝ} {a : ℝ} (ha : a ≤ π / 8)
    (hτ : ContinuousOn τ (Icc a (π / 8))) (hnf : NoFixedPoint τ a (π / 8)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (θ η : ι → ℕ → ℝ), (∀ i j, η i j ≤ δ / 2) → (∀ i, a ≤ θ i 0) →
      (∀ i j, a ≤ θ i j → θ i j ≤ π / 8 → τ (θ i j) - η i j ≤ θ i (j + 1)) →
      ∀ i, ∃ J ≤ N, π / 8 < θ i J :=
  cross_uniform ha hτ hnf

/-! ## 3. Why NoFixedPoint and not monotonicity -/

/-- [copy, angle form] **A non-decreasing angle need not cross**: the frozen angle `θ j = a` never exceeds `b`. -/
theorem monotone_angle_not_enough {a b : ℝ} (hab : a ≤ b) :
    ∃ θ : ℕ → ℝ, θ 0 = a ∧ (∀ j, θ j ≤ θ (j + 1)) ∧ ∀ j, θ j ≤ b := by
  obtain ⟨u, h0, hmon, hlow⟩ := monotone_not_enough (a := -b) (b := -a) (by linarith)
  exact ⟨fun j => -u j, by simp [h0], fun j => by linarith [hmon j], fun j => by linarith [hlow j]⟩

/-- **Even a strictly rising flow under a continuous monotone map need not cross**: the map `τ θ = (θ + m)/2` with
`m = (a + b)/2` (an infrared fixed point inside the stretch, the critical-Ising situation) raises every angle below
`m`, yet its orbit from `a` stays below `b` for ever. So the hypothesis must exclude fixed points on the whole
stretch; "the angle keeps growing" is not enough. -/
theorem rising_not_enough {a b : ℝ} (hab : a < b) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ Monotone τ ∧ (∃ θs ∈ Icc a b, τ θs = θs) ∧
      ∃ θ : ℕ → ℝ, θ 0 = a ∧ (∀ j, θ (j + 1) = τ (θ j)) ∧ (∀ j, θ j < θ (j + 1)) ∧ ∀ j, θ j < b := by
  set m := (a + b) / 2 with hm
  refine ⟨fun t => (t + m) / 2, by fun_prop, fun x y hxy => by simp only; linarith,
    ⟨m, ⟨by linarith, by linarith⟩, by simp only; ring⟩, ?_⟩
  let θ : ℕ → ℝ := fun j => Nat.rec a (fun _ t => (t + m) / 2) j
  have hlt : ∀ j, θ j < m := by
    intro j; induction j with
    | zero => show a < m; linarith
    | succ k ih => show (θ k + m) / 2 < m; linarith
  refine ⟨θ, rfl, fun j => rfl, fun j => ?_, fun j => by linarith [hlt j]⟩
  show θ j < (θ j + m) / 2
  linarith [hlt j]

/-- **No crossing forces a fixed point** (contrapositive direction, sequence form): if the exact orbit of a continuous
`τ` that maps the stretch into `ℝ` and raises angles (`θ ≤ τ θ`) never exceeds `b`, then `τ` has a fixed point in the
stretch. Exactly the dichotomy behind the contrast test: cross, or sit at a fixed point. -/
theorem fixedPoint_of_no_crossing {τ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hτ : ContinuousOn τ (Icc a b))
    (θ : ℕ → ℝ) (h0 : a ≤ θ 0) (hθ : ∀ j, θ (j + 1) = τ (θ j)) (hb : ∀ j, θ j ≤ b) :
    ∃ t ∈ Icc a b, ¬ t < τ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, h⟩ := cross_of_noFixedPoint hab hτ hcon
  obtain ⟨J, -, hJ⟩ := h θ (fun _ => 0) (fun _ => by linarith) h0 (fun j _ _ => by rw [hθ j]; linarith)
  linarith [hb J]

/-! ## 4. Feeding the hand-over card -/

/-- [copy of `V9YM.Angle.tan_pi_div_four_sub`] -/
theorem tan_pi_div_four_sub {θ : ℝ} (hc : cos θ ≠ 0) (hs : cos θ + sin θ ≠ 0) :
    tan (π / 4 - θ) = (1 - tan θ) / (1 + tan θ) := by
  have hr : (0 : ℝ) < √2 / 2 := by positivity
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub, cos_sub, cos_pi_div_four, sin_pi_div_four]
  have e1 : √2 / 2 * cos θ - √2 / 2 * sin θ = √2 / 2 * (cos θ - sin θ) := by ring
  have e2 : √2 / 2 * cos θ + √2 / 2 * sin θ = √2 / 2 * (cos θ + sin θ) := by ring
  rw [e1, e2, mul_div_mul_left _ _ hr.ne']
  have e3 : 1 - sin θ / cos θ = (cos θ - sin θ) / cos θ := by field_simp
  have e4 : 1 + sin θ / cos θ = (cos θ + sin θ) / cos θ := by field_simp
  rw [e3, e4, div_div_div_cancel_right₀ hc]

/-- [copy of `V9YM.Angle.tan_pi_div_eight`] `tan (π/8) = √2 − 1`. -/
theorem tan_pi_div_eight : tan (π / 8) = √2 - 1 := by
  have hp := pi_pos
  have h0 : 0 < π / 8 := by positivity
  have h1 : π / 8 < π / 2 := by linarith
  have hc : 0 < cos (π / 8) := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 ≤ sin (π / 8) := sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
  have htpos : 0 < tan (π / 8) := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hfix := tan_pi_div_four_sub hc.ne' (by linarith)
  rw [show π / 4 - π / 8 = π / 8 by ring] at hfix
  set t := tan (π / 8)
  have h1t : (1 + t) ≠ 0 := by linarith
  have h : t * (1 + t) = 1 - t := by
    have := hfix; rw [eq_div_iff h1t] at this; linarith
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (t - (√2 - 1)) * (t + (√2 + 1)) = 0 := by linear_combination h - hs2
  have hpos : t + (√2 + 1) ≠ 0 := by positivity
  have := (mul_eq_zero.mp hprod).resolve_right hpos
  linarith

theorem arctan_sqrt_two_sub_one : arctan (√2 - 1) = π / 8 := by
  have hp := pi_pos
  rw [← tan_pi_div_eight, arctan_tan (by linarith) (by linarith)]

/-- **Pointwise twist ratio** of a slab kernel at every cutoff: `c K(x,y) ≤ K(x, k +ᵥ y)` for every twist `k` and
end faces `x, y` (exactly hypothesis `ht` of `V9YM.Angle.handoverSide_of_twistAngle`). -/
def PointwiseRatio {ι : Type*} {Xf : ι → Type*} [∀ i, AddAction (ZMod 2) (Xf i)] (Kh : ∀ i, Xf i → Xf i → ℝ)
    (c : ℝ) : Prop :=
  ∀ i (k : ZMod 2) x y, c * Kh i x y ≤ Kh i x (k +ᵥ y)

/-- **Crossing feeds the card.** Suppose at every cutoff `i` the slab `Kh i` (taken at that cutoff's crossing doubling)
has a pointwise twist ratio `c i` whose angle exceeds `π/8`. Then the uniform constant `c = √2 − 1` satisfies all three
hypotheses `hc0`, `hθ`, `ht` of `V9YM.Angle.handoverSide_of_twistAngle`; that theorem then gives `HandoverSide 2 Kh`
(one line, recorded in `NoFixedPointFeed.lean.txt`). -/
theorem handover_inputs_of_crossing {ι : Type*} {Xf : ι → Type*} [∀ i, AddAction (ZMod 2) (Xf i)]
    {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y) (c : ι → ℝ)
    (hcross : ∀ i, π / 8 < arctan (c i)) (hpt : ∀ i (k : ZMod 2) x y, c i * Kh i x y ≤ Kh i x (k +ᵥ y)) :
    0 < √2 - 1 ∧ π / 8 ≤ arctan (√2 - 1) ∧ PointwiseRatio Kh (√2 - 1) := by
  refine ⟨by have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
             linarith, arctan_sqrt_two_sub_one.ge, fun i k x y => ?_⟩
  have hci : √2 - 1 < c i := by
    rw [← arctan_lt_arctan_iff, arctan_sqrt_two_sub_one]; exact hcross i
  exact le_trans (mul_le_mul_of_nonneg_right hci.le (hK i x y)) (hpt i k x y)

/-- **The whole chain in one statement**: NoFixedPoint (+ continuity, artefacts `≤ δ/2`, start in the stretch) for the
pointwise twist angle `θ i j = arctan (c i j)` of the slab `K i j` at doubling `j` and cutoff `i` gives a bound `N`
and, for every cutoff, a doubling `J i ≤ N` whose slabs satisfy the inputs of `handoverSide_of_twistAngle`. -/
theorem chain {ι : Type*} {Xf : ι → ℕ → Type*} [∀ i j, AddAction (ZMod 2) (Xf i j)]
    {τ : ℝ → ℝ} {a : ℝ} (ha : a ≤ π / 8) (hτ : ContinuousOn τ (Icc a (π / 8))) (hnf : NoFixedPoint τ a (π / 8)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (K : ∀ i j, Xf i j → Xf i j → ℝ) (c η : ι → ℕ → ℝ),
      (∀ i j x y, 0 ≤ K i j x y) →
      (∀ i j (k : ZMod 2) x y, c i j * K i j x y ≤ K i j x (k +ᵥ y)) →
      (∀ i j, η i j ≤ δ / 2) → (∀ i, a ≤ arctan (c i 0)) →
      (∀ i j, a ≤ arctan (c i j) → arctan (c i j) ≤ π / 8 →
        τ (arctan (c i j)) - η i j ≤ arctan (c i (j + 1))) →
      ∃ J : ι → ℕ, (∀ i, J i ≤ N) ∧ 0 < √2 - 1 ∧ π / 8 ≤ arctan (√2 - 1) ∧
        PointwiseRatio (Xf := fun i => Xf i (J i)) (fun i => K i (J i)) (√2 - 1) := by
  obtain ⟨δ, hδ, N, h⟩ := cross_pi_div_eight (ι := ι) ha hτ hnf
  refine ⟨δ, hδ, N, fun K c η hK hpt hη h0 hs => ?_⟩
  have hc := h (fun i j => arctan (c i j)) η hη h0 hs
  choose J hJN hJ using hc
  exact ⟨J, hJN, handover_inputs_of_crossing (Xf := fun i => Xf i (J i)) (Kh := fun i => K i (J i))
    (fun i => hK i (J i)) (fun i => c i (J i)) hJ (fun i => hpt i (J i))⟩

/-! ## 5. NoPureNeutral (stated; its link to NoFixedPoint is a reading) -/

/-- **NoPureNeutral** (named hypothesis, DMP reading): every nontrivial neutral excitation contains at least one
closed charge (`+−`) loop. `loops e` counts the closed loops of excitation `e`. -/
def NoPureNeutral {E : Type*} (neutral nontrivial : E → Prop) (loops : E → ℕ) : Prop :=
  ∀ e, neutral e → nontrivial e → 1 ≤ loops e

/-- What NoPureNeutral buys, and no more: with a per-loop energy floor `m` (`m · loops e ≤ energy e`, `0 ≤ m`), every
nontrivial neutral excitation costs at least `m`. The gap question is thereby moved to the loop floor `m > 0`
uniformly in the cutoff, i.e. to the flux (torelon) side that the crossing above controls. -/
theorem neutral_floor {E : Type*} {neutral nontrivial : E → Prop} {loops : E → ℕ} {energy : E → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hnp : NoPureNeutral neutral nontrivial loops) (hfloor : ∀ e, m * loops e ≤ energy e) :
    ∀ e, neutral e → nontrivial e → m ≤ energy e := by
  intro e hn ht
  have h1 : (1 : ℝ) ≤ loops e := by exact_mod_cast hnp e hn ht
  have := hfloor e
  nlinarith

end V9YM.NoFixedPoint

#print axioms V9YM.NoFixedPoint.uniformStep_of_noFixedPoint
#print axioms V9YM.NoFixedPoint.cross_of_noFixedPoint
#print axioms V9YM.NoFixedPoint.cross_uniform
#print axioms V9YM.NoFixedPoint.cross_pi_div_eight
#print axioms V9YM.NoFixedPoint.monotone_angle_not_enough
#print axioms V9YM.NoFixedPoint.rising_not_enough
#print axioms V9YM.NoFixedPoint.fixedPoint_of_no_crossing
#print axioms V9YM.NoFixedPoint.arctan_sqrt_two_sub_one
#print axioms V9YM.NoFixedPoint.handover_inputs_of_crossing
#print axioms V9YM.NoFixedPoint.chain
#print axioms V9YM.NoFixedPoint.neutral_floor
