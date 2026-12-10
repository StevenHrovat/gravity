import Pipeline
import ProofPhase.Unified.ElectricSUNRunning

open ProofPhase.Unified ProofPhase.API V9YM.EndFace V9YM.Pipeline
open scoped Matrix
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.Running

/-! ## 1. Running window -/

section Pair

variable (H : Subgroup SU2) [hz : Fact (zNeg ∈ H)]

attribute [local instance] hAct

/-- The window of one pair with overlap `s`. -/
def Win (u γ s : ℝ) : Prop :=
  (1 - u) * Real.exp (2 * (γ * s)) ≤ 1 + u ∧ (1 - u) ≤ (1 + u) * Real.exp (2 * (γ * s))

theorem pair_iff {m : ℕ} {γ : ℝ} (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y) (u : ℝ)
    (x y : HFace H m) :
    ((1 - u) * Kz H γ E x y ≤ (1 + u) * Kz H γ E x ((1 : ZMod 2) +ᵥ y) ∧
      (1 - u) * Kz H γ E x ((1 : ZMod 2) +ᵥ y) ≤ (1 + u) * Kz H γ E x y) ↔ Win u γ (overlap H x y) := by
  rw [one_vadd_eq, Kz_eq1, Kz_eq2 H γ E hE]
  have ha := Real.exp_pos (γ * overlap H x y)
  have hC := Real.exp_pos (E x + E y)
  have e2 : Real.exp (γ * overlap H x y) ^ 2 = Real.exp (2 * (γ * overlap H x y)) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [cond1 u _ _ ha hC, cond2 u _ _ ha hC, e2]
  rfl

theorem twistCertOn_two_iff {X Y : Type*} [AddAction (ZMod 2) Y] (K : X → Y → ℝ) (R : Set (X × Y)) (u : ℝ) :
    twistCertOn 2 K R 1 u ↔ ∀ x y, (x, y) ∈ R → ((1 - u) * K x y ≤ (1 + u) * K x ((1 : ZMod 2) +ᵥ y) ∧
      (1 - u) * K x ((1 : ZMod 2) +ᵥ y) ≤ (1 + u) * K x y) := by
  unfold twistCertOn
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => ?_
  rw [secN_two_one', sec0N_two', Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- **Exact, pair by pair.** For any running set `R`, the running certificate of `Kz` at factor `u` holds iff every
running pair's overlap lies in the window. -/
theorem twistCertOn_Kz_iff {m : ℕ} {γ : ℝ} (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    (R : Set (HFace H m × HFace H m)) (u : ℝ) :
    twistCertOn 2 (Kz H γ E) R 1 u ↔ ∀ x y, (x, y) ∈ R → Win u γ (overlap H x y) := by
  rw [twistCertOn_two_iff]
  exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => pair_iff H E hE u x y

/-- The running set `{|overlap| ≤ S}`: the frozen pairs (overlap near `2m`) are excised. -/
def runSet {m : ℕ} (S : ℝ) : Set (HFace H m × HFace H m) := {p | |overlap H p.1 p.2| ≤ S}

theorem runSet_diag {m : ℕ} (S : ℝ) : DiagInvariant 2 (runSet H (m := m) S) := by
  intro k x y hxy
  have h1 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h1 k with rfl | rfl
  · simpa using hxy
  · rw [one_vadd_eq, one_vadd_eq]
    show |overlap H (flipH H m x) (flipH H m y)| ≤ S
    rw [overlap_flip_both]; exact hxy

/-- **Sufficient window.** If `(1 − u) e^{2γS} ≤ 1 + u` then the running certificate holds on `{|overlap| ≤ S}`. -/
theorem running_window_suff {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    {S u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h : (1 - u) * Real.exp (2 * (γ * S)) ≤ 1 + u) :
    twistCertOn 2 (Kz H γ E) (runSet H S) 1 u := by
  rw [twistCertOn_Kz_iff H E hE]
  intro x y hxy
  have hS := abs_le.1 (show |overlap H x y| ≤ S from hxy)
  have hup : 2 * (γ * overlap H x y) ≤ 2 * (γ * S) := by nlinarith [hS.2]
  have hlo : -(2 * (γ * S)) ≤ 2 * (γ * overlap H x y) := by nlinarith [hS.1]
  refine ⟨?_, ?_⟩
  · calc (1 - u) * Real.exp (2 * (γ * overlap H x y)) ≤ (1 - u) * Real.exp (2 * (γ * S)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hup) (by linarith)
      _ ≤ 1 + u := h
  · have hQpos := Real.exp_pos (2 * (γ * S))
    set R := Real.exp (2 * (γ * overlap H x y)) with hR
    set Q := Real.exp (2 * (γ * S)) with hQdef
    have hRQ : 1 ≤ R * Q := by
      rw [hR, hQdef, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have h1 : (1 + u) * 1 ≤ (1 + u) * (R * Q) := mul_le_mul_of_nonneg_left hRQ (by linarith)
    have h2 : (1 - u) * Q ≤ ((1 + u) * R) * Q := by nlinarith
    exact le_of_mul_le_mul_right h2 hQpos

/-- **Necessary.** Any running pair forces the window at its own overlap. -/
theorem running_window_necessary {m : ℕ} {γ : ℝ} (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    {R : Set (HFace H m × HFace H m)} {u : ℝ} (h : twistCertOn 2 (Kz H γ E) R 1 u) {x y : HFace H m}
    (hxy : (x, y) ∈ R) : Win u γ (overlap H x y) :=
  (twistCertOn_Kz_iff H E hE R u).1 h x y hxy

/-- **Exact running window when the cap `S` is attained**: `(1 − u) e^{2γS} ≤ 1 + u`, i.e. `u ≥ tanh(γ S)`. -/
theorem running_window_iff {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    {S u : ℝ} (hS0 : 0 ≤ S) (hatt : ∃ x y : HFace H m, overlap H x y = S) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    twistCertOn 2 (Kz H γ E) (runSet H S) 1 u ↔ (1 - u) * Real.exp (2 * (γ * S)) ≤ 1 + u := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := hatt
    have := running_window_necessary H E hE h (x := x) (y := y) (by
      show |overlap H x y| ≤ S
      rw [hxy, abs_of_nonneg hS0])
    rw [hxy] at this
    exact this.1
  · exact running_window_suff H hγ E hE hu0 hu1

/-- **No uniform `u < 1` for running sets with extensive overlap.** If every cutoff's running set contains a pair with
overlap at least `c · m_i`, a uniform running factor `u < 1` forces `2 γ_i c m_i ≤ theta u`. -/
theorem running_bounded (m : ℕ → ℕ) (γ : ℕ → ℝ) (hγ : ∀ i, 0 ≤ γ i) (E : ∀ i, HFace H (m i) → ℝ)
    (hE : ∀ i y, E i (flipH H (m i) y) = E i y) (R : ∀ i, Set (HFace H (m i) × HFace H (m i))) {u c : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hc : 0 ≤ c)
    (hext : ∀ i, ∃ x y, (x, y) ∈ R i ∧ c * m i ≤ overlap H x y)
    (h : ∀ i, twistCertOn 2 (Kz H (γ i) (E i)) (R i) 1 u) (i : ℕ) :
    2 * (γ i * (c * m i)) ≤ theta u := by
  obtain ⟨x, y, hxy, hs⟩ := hext i
  have hw := (running_window_necessary H (E i) (hE i) (h i) hxy).1
  have hmono : 2 * (γ i * (c * m i)) ≤ 2 * (γ i * overlap H x y) := by nlinarith [hγ i]
  have h1 : (1 - u) * Real.exp (2 * (γ i * (c * m i))) ≤ 1 + u :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmono) (by linarith)) hw
  exact (win_iff hu0 hu1 _).1 h1

/-! ### The cap `S_k = 2m − 4k` is attained -/

theorem phiH_one_one : phiH H (1 : H) 1 = 2 := phi_one_one

theorem phiH_one_zH : phiH H (1 : H) (zH H) = -2 := by
  have := phi_zNeg_right (1 : SU2) 1
  rw [mul_one, phi_one_one] at this
  exact this

theorem sum_ite_two (k : ℕ) : ∀ m : ℕ, k ≤ m → ∑ i ∈ Finset.range m, (if i < k then (-2 : ℝ) else 2) = 2 * m - 4 * k := by
  intro m
  induction m with
  | zero => intro h; have : k = 0 := by omega
            subst this; simp
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge n k with hlt | hge
    · have hk : k = n + 1 := by omega
      subst hk
      rw [Finset.sum_range_succ]
      have : ∑ i ∈ Finset.range n, (if i < n + 1 then (-2 : ℝ) else 2) = ∑ i ∈ Finset.range n, (-2 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi |>.trans (Nat.lt_succ_self n)]
      rw [this]; simp; push_cast; ring
    · rw [Finset.sum_range_succ, ih hge]
      have : ¬ n < k := by omega
      simp [this]; push_cast; ring

theorem overlap_attained {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    overlap H (fun _ : Fin m => (1 : H)) (fun l => if l.val < k then zH H else 1) = 2 * m - 4 * k := by
  unfold overlap
  have : ∀ l : Fin m, phiH H (1 : H) (if l.val < k then zH H else 1) = if l.val < k then (-2 : ℝ) else 2 := by
    intro l; split_ifs
    · exact phiH_one_zH H
    · exact phiH_one_one H
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (-2 : ℝ) else 2) m]
  exact sum_ite_two k m hk

/-- **The exact running window at the attained caps `S_k = 2m − 4k`** (`0 ≤ 2k ≤ m`): factor `u` iff
`4γ(m − 2k) ≤ theta u`. For `k = 0` this is the all-pairs window `tanh(2γm)`. -/
theorem running_window_iff_k {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (E : HFace H m → ℝ) (hE : ∀ y, E (flipH H m y) = E y)
    {k : ℕ} (hk : 2 * k ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    twistCertOn 2 (Kz H γ E) (runSet H (2 * m - 4 * k)) 1 u ↔ 4 * γ * (m - 2 * k) ≤ theta u := by
  have hk' : (2 * k : ℝ) ≤ m := by exact_mod_cast hk
  rw [running_window_iff H hγ E hE (by linarith) ⟨_, _, overlap_attained H k (by omega)⟩ hu0 hu1.le,
    win_iff hu0 hu1]
  constructor <;> intro h <;> linarith

end Pair

end V9YM.Running

#print axioms V9YM.Running.twistCertOn_Kz_iff
#print axioms V9YM.Running.runSet_diag
#print axioms V9YM.Running.running_window_suff
#print axioms V9YM.Running.running_window_iff
#print axioms V9YM.Running.running_bounded
#print axioms V9YM.Running.overlap_attained
#print axioms V9YM.Running.running_window_iff_k
