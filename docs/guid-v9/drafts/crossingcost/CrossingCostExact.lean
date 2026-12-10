/-
CrossingCost, pinned down (round 7, 2026-12-10).  Released under Apache 2.0.

Standalone; imports the project's `ProofPhase.Proof.LiftingNP` (which holds `CrossingCost`, `LiftCPConst`, `comp`, `CPRefutes`).
Compile from `docs/guid-v9/drafts/p-vs-np`:  `lake env lean ../crossingcost/CrossingCostExact.lean`.

What is proved (Lean, standard axioms only):
* `crossingCost_iff_pow`: for an integer `k ≥ 2`, `CrossingCost R (1 - 1/k) b` is EXACTLY the size bound `k^b ≤ |P|` for every refutation.
  (The project had one direction and `θ = 1/2` only.)  So CrossingCost has no content beyond a size lower bound.
* `pow_le_card_of_crossingCost`: for `0 ≤ θ ≤ 1`, `CrossingCost R θ b` gives `1 ≤ (1-θ)^b |P|`; so it is stronger than the project's `exp(θ b) ≤ |P|`.
* `liftCPConst_of_nonpos`: `LiftCPConst G c` holds for every gadget when `c ≤ 0`: `c > 0` is load-bearing.
* `le_log_of_liftCPConst`: `LiftCPConst G c` bounds `c ≤ log |P|` by the size of ANY refutation of ANY lifted formula `F ∘ G`, `F` without empty clause.
* `not_liftCPConst_of_refutes_unit`: if `{{¬x}} ∘ G` has some CP refutation (that is `g ≡ true`), `LiftCPConst G c` is false for every `c > 0` (the satisfiable formula
  `{{¬x}}` is allowed at every width `w`).  `not_liftCPConst_degenerate`: the refutation exists for `a = b = 0`.
  So a usable gadget has `g` nonconstant (a constant `g` makes the satisfiable formula `{{¬x}}` unsatisfiable after lifting).
Nothing here says anything about a non-degenerate constant gadget (indexing, XOR); that stays open / classical-recalled.
-/
import ProofPhase.Proof.LiftingNP

open Finset ProofPhase.Proof ProofPhase.Proof.Edge ProofPhase.Proof.Lifting ProofPhase.Unified

namespace CrossingCostExact

/-! ### 1. CrossingCost is a size bound -/

/-- A chain with ratio `r ≥ 0` shrinks by `r^i`. -/
theorem chain_bound {Line : Type*} {Q : ℕ → Finset Line} {r : ℝ} (hr : 0 ≤ r) {b : ℕ}
    (h : ∀ i < b, ((Q (i + 1)).card : ℝ) ≤ r * (Q i).card) :
    ∀ i ≤ b, ((Q i).card : ℝ) ≤ r ^ i * (Q 0).card := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := h i (by omega)
    have h2 := ih (by omega)
    calc ((Q (i + 1)).card : ℝ) ≤ r * (Q i).card := h1
      _ ≤ r * (r ^ i * (Q 0).card) := mul_le_mul_of_nonneg_left h2 hr
      _ = r ^ (i + 1) * (Q 0).card := by ring

theorem pow_le_card_of_crossingCost {Line : Type*} {R : Finset Line → Prop} {θ : ℝ} {b : ℕ}
    (hθ : θ ≤ 1) (h : CrossingCost R θ b) {P : Finset Line} (hP : R P) :
    1 ≤ (1 - θ) ^ b * (P.card : ℝ) := by
  obtain ⟨Q, hQ0, hstep, hend⟩ := h P hP
  have hb := chain_bound (by linarith) hstep b le_rfl
  have h1 : (1 : ℝ) ≤ (Q b).card := by exact_mod_cast hend.card_pos
  have h2 : ((Q 0).card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hQ0
  calc (1 : ℝ) ≤ (Q b).card := h1
    _ ≤ (1 - θ) ^ b * (Q 0).card := hb
    _ ≤ (1 - θ) ^ b * P.card :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)

/-- **Exact equivalence at `θ = 1 - 1/k`.** -/
theorem crossingCost_iff_pow {Line : Type*} {R : Finset Line → Prop} {k b : ℕ} (hk : 2 ≤ k) :
    CrossingCost R (1 - 1 / (k : ℝ)) b ↔ ∀ P, R P → k ^ b ≤ P.card := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr : (1 : ℝ) - (1 - 1 / (k : ℝ)) = 1 / k := by ring
  constructor
  · intro h P hP
    have := pow_le_card_of_crossingCost (θ := 1 - 1 / (k : ℝ)) (by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith) h hP
    rw [hr, one_div, inv_pow] at this
    have hkb : (0 : ℝ) < (k : ℝ) ^ b := by positivity
    have h3 : (k : ℝ) ^ b ≤ P.card := by
      have := mul_le_mul_of_nonneg_left this hkb.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hkb.ne', one_mul] at this
    exact_mod_cast h3
  · intro h P hP
    have hex : ∀ i : ℕ, ∃ t ⊆ P, t.card = P.card / k ^ i := fun i =>
      Finset.exists_subset_card_eq (Nat.div_le_self _ _)
    choose Q hQ hc using hex
    refine ⟨Q, hQ 0, ?_, ?_⟩
    · intro i _
      rw [hc, hc, hr]
      have h1 : P.card / k ^ (i + 1) = P.card / k ^ i / k := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [h1]
      have h2 := Nat.cast_div_le (α := ℝ) (m := P.card / k ^ i) (n := k)
      calc ((P.card / k ^ i / k : ℕ) : ℝ) ≤ ((P.card / k ^ i : ℕ) : ℝ) / k := h2
        _ = 1 / k * ((P.card / k ^ i : ℕ) : ℝ) := by ring
    · rw [← Finset.card_pos, hc]
      exact Nat.div_pos (h P hP) (by positivity)

/-! ### 2. `LiftCPConst`: what `c > 0` and the gadget must do -/

theorem CPR.mem {α : Type*} [DecidableEq α] [Fintype α] {V : Finset α} {Ax : Set (CPLine α)} {P : Finset (CPLine α)}
    {L : CPLine α} (h : CPR V Ax P L) : L ∈ P := by
  cases h with
  | ax _ h2 => exact h2
  | add _ _ h3 => exact h3
  | scale _ _ _ h4 => exact h4
  | round _ _ _ _ h5 => exact h5

theorem card_pos_of_refutes {α : Type*} [DecidableEq α] [Fintype α] {F : CNF α} {P : Finset (CPLine α)}
    (h : CPRefutes F P) : 1 ≤ P.card :=
  Finset.card_pos.2 ⟨_, CPR.mem h⟩

/-- `c ≤ 0` is trivially fine for every gadget: the hypothesis `c > 0` carries all the content. -/
theorem liftCPConst_of_nonpos (G : Gadget) {c : ℝ} (hc : c ≤ 0) : LiftCPConst G c := by
  intro α _ _ F w _ _ P hP
  have h1 : Real.exp (c * (w + 1)) ≤ 1 := by
    have : c * (w + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    simpa using this
  have h2 : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos_of_refutes hP
  linarith

theorem not_WD_zero {α : Type*} [DecidableEq α] {F : CNF α} (hF : ∀ D ∈ F, D.Nonempty) (C : Clause α) :
    ¬ WD F 0 C := by
  intro h
  cases h with
  | ax hA hc => exact (hF _ hA).ne_empty (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
  | res y hP _ hy _ _ =>
    have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hP.card_le)
    rw [h0] at hy
    simp at hy

/-- **A single refutation of a lifted formula bounds `c`.** Width `w = 0` is always allowed, so a refutation of `F ∘ G`
of `s` lines forces `exp c ≤ s`. -/
theorem le_log_of_liftCPConst {G : Gadget} {c : ℝ} (h : LiftCPConst G c) {α : Type} [Fintype α] [DecidableEq α]
    {F : CNF α} (hF : ∀ D ∈ F, D.Nonempty) {P : Finset (CPLine (LV α G))} (hP : CPRefutes (comp G F) P) :
    c ≤ Real.log P.card := by
  have h1 := h α F 0 hF (not_WD_zero hF _) P hP
  have hpos : (0 : ℝ) < P.card := by exact_mod_cast card_pos_of_refutes hP
  rw [Nat.cast_zero, zero_add, mul_one] at h1
  calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
    _ ≤ Real.log P.card := Real.log_le_log (Real.exp_pos _) h1

/-- The satisfiable one-clause formula `{{¬x}}`: width `w` is never enough to refute it, for every `w`. -/
def Funit : CNF Unit := {{((), false)}}

theorem Funit_nonempty : ∀ D ∈ Funit, D.Nonempty := by
  intro D hD
  simp only [Funit, Finset.mem_singleton] at hD
  subst hD; exact ⟨((), false), by simp⟩

theorem Funit_not_WD (w : ℕ) : ¬ WD Funit w (∅ : Clause Unit) := by
  intro h
  obtain ⟨A, hA, hf⟩ := h.exists_falsified (fun _ => false) (by intro l hl; simp at hl)
  simp only [Funit, Finset.mem_singleton] at hA
  subst hA
  exact hf ((), false) (by simp) rfl

/-- **A necessary condition on the gadget.** If the lift of the satisfiable `{{¬x}}` has *any* CP refutation `P` (this happens
exactly for gadgets with `g ≡ true`, by soundness and completeness of CP: classical, not formalised here), then `LiftCPConst G c`
is false for every `c > 0`: `{{¬x}}` is satisfiable, so every width `w` is allowed, while `|P|` is fixed. (`g ≡ false` is symmetric,
with `{{x}}`; not written out.) -/
theorem not_liftCPConst_of_refutes_unit {G : Gadget} {P : Finset (CPLine (LV Unit G))}
    (hP : CPRefutes (comp G Funit) P) {c : ℝ} (hc : 0 < c) : ¬ LiftCPConst G c := by
  intro h
  obtain ⟨w, hw⟩ := exists_nat_gt (Real.log P.card / c)
  have h1 := h Unit Funit w Funit_nonempty (Funit_not_WD w) P hP
  have hpos : (0 : ℝ) < P.card := by exact_mod_cast card_pos_of_refutes hP
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have h3 : Real.log P.card < c * w := by
    rw [div_lt_iff₀ hc] at hw; linarith
  nlinarith

/-- The degenerate gadget: no bits, output `true`. -/
def G0 : Gadget := ⟨0, 0, fun _ _ => true⟩

/-- For `G0` the refutation exists (the empty clause is an axiom of the lift), so `LiftCPConst G0 c` is false for every `c > 0`. -/
theorem not_liftCPConst_degenerate {c : ℝ} (hc : 0 < c) : ¬ LiftCPConst G0 c := by
  have hmem : (∅ : Clause (LV Unit G0)) ∈ comp G0 Funit := by
    rw [mem_comp]
    refine ⟨{((), false)}, by simp [Funit], fun _ => (fun j => j.elim0, fun j => j.elim0), ?_, ?_⟩
    · intro l hl
      simp only [Finset.mem_singleton] at hl
      subst hl; rfl
    · unfold compClause certClause
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, h1 | h1⟩ <;> obtain ⟨j, _, _⟩ := h1 <;> exact j.elim0
  have hP : CPRefutes (comp G0 Funit) {clauseLine (∅ : Clause (LV Unit G0))} := by
    have hl : clauseLine (∅ : Clause (LV Unit G0)) = ((fun _ => 0, 1) : CPLine (LV Unit G0)) := by
      unfold clauseLine; simp
    unfold CPRefutes
    rw [← hl]
    exact CPR.ax ⟨∅, hmem, by simp, rfl⟩ (by simp)
  exact not_liftCPConst_of_refutes_unit hP hc

end CrossingCostExact

#print axioms CrossingCostExact.crossingCost_iff_pow
#print axioms CrossingCostExact.pow_le_card_of_crossingCost
#print axioms CrossingCostExact.liftCPConst_of_nonpos
#print axioms CrossingCostExact.le_log_of_liftCPConst
#print axioms CrossingCostExact.not_liftCPConst_of_refutes_unit
#print axioms CrossingCostExact.not_liftCPConst_degenerate
