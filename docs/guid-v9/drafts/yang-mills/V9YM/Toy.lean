/-
GUID v9 / Yang-Mills, part 3: finite instances of the named hypotheses.
Released under Apache 2.0.
-/
import V9YM.Relations

/-!
# Finite toy kernels: the hypotheses are satisfiable, not trivial, and the running form is strictly weaker

Face space `ZMod N` (the centre acting by translation). The **ordered kernel** with order strength `t ≥ 0`:
`K_t x y = 1 + t·[y = x]`: a uniform (disordered) part plus a weight `t` on the face pair that does not move.

* `secN_ordered`: for `e ≠ 0`, `Z_e = (t/N)·χ(−((x − y)e))`, so `‖Z_e‖ = t/N`; `Z_0 = 1 + t/N`.
* **`handoverSide_ordered_iff`**: for a family `t : ι → ℝ≥0` of order strengths (one per cutoff), `HandoverSide`
  holds **iff** `t i ≤ N/√2` for every cutoff (equivalently `(2 − √2) t i ≤ (√2 − 1) N`). So the hypothesis has an exact
  threshold in this toy: it is satisfiable (`t = 0`, the uniform kernel) and it fails once the order grows.
* **`frozen_separates`**: a family whose order grows without bound violates `HandoverSide`, while
  `HandoverSideRunning` holds on the running set that leaves out the frozen pairs: the running form is strictly weaker
  than the all-outsides form (no converse to `handoverSideRunning_of_handoverSide`).

Nothing here is the Wilson measure. These are finite models of the statement's shape only.
-/

open Finset ProofPhase.Unified ZMod

noncomputable section

namespace V9YM

variable {N : ℕ} [NeZero N]

/-- The ordered kernel on the faces `ZMod N`: uniform part plus order strength `t` on the unmoved pair. -/
def ordered (t : ℝ) (x y : ZMod N) : ℝ := 1 + t * (if y = x then 1 else 0)

omit [NeZero N] in
theorem ordered_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : ZMod N) : 0 ≤ ordered t x y := by
  unfold ordered; split_ifs <;> nlinarith

/-- Summing against the unmoved-pair indicator picks the one twist `k = x − y`. -/
theorem sum_ite_vadd {M : Type*} [AddCommMonoid M] (f : ZMod N → M) (x y : ZMod N) :
    ∑ k : ZMod N, (if k +ᵥ y = x then f k else 0) = f (x - y) := by
  rw [Finset.sum_eq_single (x - y)]
  · simp [vadd_eq_add]
  · intro k _ hk
    have : ¬ (k +ᵥ y = x) := by
      simp only [vadd_eq_add]; intro h; exact hk (by rw [← h]; ring)
    rw [if_neg this]
  · simp

theorem sec0N_ordered (t : ℝ) (x y : ZMod N) : sec0N N (ordered t) x y = 1 + t / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold sec0N ordered
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have : ∑ k : ZMod N, t * (if k +ᵥ y = x then (1 : ℝ) else 0) = t := by
    simp_rw [mul_ite, mul_one, mul_zero]
    exact sum_ite_vadd (fun _ => t) x y
  rw [this]; field_simp

theorem secN_ordered (t : ℝ) {e : ZMod N} (he : e ≠ 0) (x y : ZMod N) :
    secN (ordered t) e x y = ((t / N : ℝ) : ℂ) * (stdAddChar (-((x - y) * e)) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold secN ordered
  have h1 : ∀ k : ZMod N, (stdAddChar (-(k * e)) : ℂ) * (((1 + t * (if k +ᵥ y = x then 1 else 0) : ℝ)) : ℂ) =
      (stdAddChar (-(k * e)) : ℂ) + (if k +ᵥ y = x then (t : ℂ) * (stdAddChar (-(k * e)) : ℂ) else 0) := by
    intro k; split_ifs <;> push_cast <;> ring
  simp_rw [h1]
  rw [sum_add_distrib, sum_stdAddChar_neg_mul he, zero_add,
    sum_ite_vadd (fun k => (t : ℂ) * (stdAddChar (-(k * e)) : ℂ)) x y]
  push_cast; field_simp

theorem norm_secN_ordered {t : ℝ} (ht : 0 ≤ t) {e : ZMod N} (he : e ≠ 0) (x y : ZMod N) :
    ‖secN (ordered t) e x y‖ = t / N := by
  rw [secN_ordered t he, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg ht (Nat.cast_nonneg N))]
  have : ‖(stdAddChar (-((x - y) * e)) : ℂ)‖ = 1 := AddChar.norm_apply _ _
  rw [this, mul_one]

/-- The one-kernel side: `‖Z_e‖ ≤ (√2 − 1) Z_0` for every `e ≠ 0` iff `(2 − √2) t ≤ (√2 − 1) N`. -/
theorem cert_ordered_iff (hN : 2 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (∀ e : ZMod N, e ≠ 0 → twistCertN N (ordered (N := N) t) e (√2 - 1)) ↔ (2 - √2) * t ≤ (√2 - 1) * N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key : t / N ≤ (√2 - 1) * (1 + t / N) ↔ (2 - √2) * t ≤ (√2 - 1) * N := by
    rw [show (√2 - 1) * (1 + t / N) = ((√2 - 1) * N + (√2 - 1) * t) / N by field_simp,
      div_le_div_iff_of_pos_right hNpos]
    constructor <;> intro h <;> linarith
  rw [← key]
  constructor
  · intro h
    have h1 : (1 : ZMod N) ≠ 0 := by
      have : Fact (1 < N) := ⟨by omega⟩
      exact one_ne_zero
    have := h 1 h1 0 0
    rwa [norm_secN_ordered ht h1, sec0N_ordered] at this
  · intro h e he x y
    rw [norm_secN_ordered ht he, sec0N_ordered]; exact h

/-- `(2 − √2) t ≤ (√2 − 1) N` is `t ≤ N/√2`. -/
theorem threshold_eq (t : ℝ) (Nr : ℝ) : (2 - √2) * t ≤ (√2 - 1) * Nr ↔ t ≤ Nr / √2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs : 0 < √2 := by positivity
  have hp : 0 < 2 - √2 := by nlinarith
  rw [le_div_iff₀ hs]
  -- (2 − √2) = √2 (√2 − 1)
  have e : (2 - √2) = √2 * (√2 - 1) := by nlinarith
  have hq : 0 < √2 - 1 := sqrt_two_sub_one_pos
  rw [e]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **The exact threshold of the toy**: `HandoverSide` for the family of ordered kernels holds iff every order strength
is at most `N/√2`. -/
theorem handoverSide_ordered_iff (hN : 2 ≤ N) {ι : Type*} (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    HandoverSide N (Xf := fun _ : ι => ZMod N) (fun i => ordered (t i)) ↔ ∀ i, t i ≤ N / √2 := by
  constructor
  · intro h i
    exact (threshold_eq _ _).1 ((cert_ordered_iff hN (ht i)).1 (fun e he => h i e he))
  · intro h i e he
    exact (cert_ordered_iff hN (ht i)).2 ((threshold_eq _ _).2 (h i)) e he

/-- The uniform kernel (`t = 0`, no order) satisfies `HandoverSide`: the hypothesis is satisfiable. -/
theorem handoverSide_uniform (hN : 2 ≤ N) {ι : Type*} :
    HandoverSide N (Xf := fun _ : ι => ZMod N) (fun _ => ordered 0) :=
  (handoverSide_ordered_iff hN (fun _ => 0) (fun _ => le_rfl)).2 fun _ => by positivity

/-- A frozen family: order strength `n` at cutoff `n`, growing without bound. -/
def frozenFamily (n : ℕ) : ZMod N → ZMod N → ℝ := ordered (n : ℝ)

/-- **The running form is strictly weaker.** The frozen family violates `HandoverSide`, while `HandoverSideRunning`
holds on the running set that leaves out every face pair of the cutoffs where the order exceeds the threshold. -/
theorem frozen_separates (hN : 2 ≤ N) :
    ¬ HandoverSide N (Xf := fun _ : ℕ => ZMod N) (frozenFamily (N := N)) ∧
      HandoverSideRunning N (Xf := fun _ : ℕ => ZMod N) (frozenFamily (N := N))
        (fun n => {_p | (n : ℝ) ≤ N / √2}) := by
  constructor
  · intro h
    have h' := (handoverSide_ordered_iff hN (fun n : ℕ => (n : ℝ)) (fun n => Nat.cast_nonneg n)).1 h N
    have hs : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have : (N : ℝ) / √2 < N := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · intro n e he x y hxy
    have hc := (cert_ordered_iff hN (Nat.cast_nonneg n)).2 ((threshold_eq _ _).2 hxy) e he
    exact hc x y

end V9YM
