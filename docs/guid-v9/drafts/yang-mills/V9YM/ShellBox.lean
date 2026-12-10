/-
GUID v9 / Yang-Mills, part 10: a bounded shell influence closes `FineOneBox` with a cube box. The shell of a cube of side
`L` on `(ZMod M)^4` has at most `(L+2)^4 − L^4 ≤ 80 L^3` sites; with `λ = 1/L` the one-box sum is `≤ 2.72 · 80 L^3 · C`,
below `L^4/2` once `L ≥ 436 C`.
-/
import V9YM.Shell

open MeasureTheory Finset AreaLaw.Concrete OneScale OneScale.Gauge OneScale.LinkDist ProofPhase ProofPhase.V3
  ProofPhase.OneBox ProofPhase.OneBox2 ProofPhase.Unified

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM

section Count

variable {M : ℕ} [NeZero M]

/-- The cube enlarged by one layer: coordinates `−1, 0, …, L`. -/
def segX (M L : ℕ) : Finset (ZMod M) := (range (L + 2)).image (fun k : ℕ => (k : ZMod M) - 1)

def cubeX (M L : ℕ) : Finset (FinLatticeSites 4 M) := Fintype.piFinset (fun _ : Fin 4 => segX M L)

theorem card_cubeX_le (L : ℕ) : (cubeX M L).card ≤ (L + 2) ^ 4 := by
  simp only [cubeX, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left ((card_image_le).trans (by simp)) 4

theorem cube_sub_cubeX {L : ℕ} (hLM : L ≤ M) : cube M L ⊆ cubeX M L := by
  intro v hv
  simp only [cube, cubeX, Fintype.mem_piFinset] at hv ⊢
  intro i
  have := hv i
  simp only [seg, segX, mem_image, mem_range] at this ⊢
  obtain ⟨k, hk, hkv⟩ := this
  exact ⟨k + 1, by omega, by rw [← hkv]; push_cast; ring⟩

theorem cyc_le_one_rep {a : ZMod M} (h : cyc a ≤ 1) : a = 0 ∨ a = 1 ∨ a = -1 := by
  have h1 : (a.valMinAbs).natAbs ≤ 1 := h
  have h2 := ZMod.coe_valMinAbs a
  rcases (show a.valMinAbs = 0 ∨ a.valMinAbs = 1 ∨ a.valMinAbs = -1 by omega) with h3 | h3 | h3
  · left; rw [← h2, h3]; simp
  · right; left; rw [← h2, h3]; simp
  · right; right; rw [← h2, h3]; simp

theorem shell_sub_cubeX {L : ℕ} (hLM : L ≤ M) {u : FinLatticeSites 4 M} (hu : InShell (cube M L) u) :
    u ∈ cubeX M L := by
  obtain ⟨v, hv, hd⟩ := hu
  simp only [cube, cubeX, Fintype.mem_piFinset] at hv ⊢
  intro i
  have hvi := hv i
  simp only [seg, segX, mem_image, mem_range] at hvi ⊢
  obtain ⟨k, hk, hkv⟩ := hvi
  have hc : cyc (u i - v i) ≤ 1 := (cyc_le_siteDist u v i).trans hd
  have hu' : ∀ a, u i - v i = a → u i = v i + a := fun a ha => by rw [← ha]; ring
  rcases cyc_le_one_rep hc with h | h | h
  · exact ⟨k + 1, by omega, by rw [hu' _ h, ← hkv]; push_cast; ring⟩
  · exact ⟨k + 2, by omega, by rw [hu' _ h, ← hkv]; push_cast; ring⟩
  · exact ⟨k, by omega, by rw [hu' _ h, ← hkv]; ring⟩

theorem one_le_card_cube {L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) : 1 ≤ (cube M L).card := by
  rw [card_cube hLM]; exact Nat.one_le_pow _ _ hL

/-- **The cube's shell one-box sum** [Lean]: influence `C` on the shell, `0` off it, `λ = 1/L`, `γ = 1/2`,
any `M ≥ L ≥ 1`, `L ≥ 436 C`. -/
theorem cube_shell_oneBoxSum {L : ℕ} (hL1 : 1 ≤ L) (hLM : L ≤ M) {C : ℝ} (hC : 0 ≤ C) (hLC : 436 * C ≤ L) :
    OneBoxSum (fun u => if InShell (cube M L) u then C else 0) (boxReach (cube M L)) (cube M L)
      (1 / (L : ℝ)) (1 / 2) := by
  unfold OneBoxSum
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hterm : ∀ u ∈ univ.filter (fun u => u ∉ cube M L),
      (if InShell (cube M L) u then C else 0) * Real.exp (1 / (L : ℝ) * boxReach (cube M L) u) ≤
        if u ∈ cubeX M L then C * 2.72 else 0 := by
    intro u _
    by_cases hs : InShell (cube M L) u
    · have hx := shell_sub_cubeX hLM hs
      simp only [hs, hx, ite_true]
      obtain ⟨v, hv, hd⟩ := hs
      have hr := boxReach_cube_le hL1 hLM u hv
      have hle : 1 / (L : ℝ) * boxReach (cube M L) u ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        have : (siteDist u v : ℝ) ≤ 1 := by exact_mod_cast hd
        have : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub hL1]; simp
        linarith
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hle).trans
        (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith)) hC
    · simp only [hs, ite_false, zero_mul]; split_ifs <;> positivity
  refine (sum_le_sum hterm).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hsub : (univ.filter (fun u => u ∉ cube M L)).filter (fun u => u ∈ cubeX M L) ⊆ cubeX M L \ cube M L := by
    intro u; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; tauto
  have hcard := card_le_card hsub
  have h2 := card_sdiff_add_card_eq_card (cube_sub_cubeX hLM)
  have h3 := card_cubeX_le (M := M) L
  rw [card_cube hLM] at h2
  have hreal : (((univ.filter (fun u => u ∉ cube M L)).filter (fun u => u ∈ cubeX M L)).card : ℝ) ≤ 80 * (L : ℝ) ^ 3 := by
    have h4 : ((cubeX M L \ cube M L).card : ℝ) + (L : ℝ) ^ 4 ≤ ((L : ℝ) + 2) ^ 4 := by
      have : (cubeX M L \ cube M L).card + L ^ 4 ≤ (L + 2) ^ 4 := h2 ▸ h3
      exact_mod_cast this
    have h5 : ((((univ.filter (fun u => u ∉ cube M L)).filter (fun u => u ∈ cubeX M L)).card : ℕ) : ℝ) ≤
        ((cubeX M L \ cube M L).card : ℝ) := by exact_mod_cast hcard
    nlinarith [pow_pos (by linarith : (0 : ℝ) < L) 2, pow_pos (by linarith : (0 : ℝ) < L) 3]
  rw [card_cube hLM]; push_cast
  have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  calc (((univ.filter (fun u => u ∉ cube M L)).filter (fun u => u ∈ cubeX M L)).card : ℝ) * (C * 2.72)
      ≤ 80 * (L : ℝ) ^ 3 * (C * 2.72) := mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = (217.6 * C) * (L : ℝ) ^ 3 := by ring
    _ ≤ (1 / 2 * L) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hL3
    _ = 1 / 2 * (L : ℝ) ^ 4 := by ring

theorem univ_diam {L : ℕ} (hLM : M < L) :
    ∀ u ∈ (univ : Finset (FinLatticeSites 4 M)), ∀ u' ∈ (univ : Finset (FinLatticeSites 4 M)),
      (siteDist u u' : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
  intro u _ u' _
  have : siteDist u u' ≤ L - 1 :=
    siteDist_le fun i => (cyc_le_val _).trans (by have := ZMod.val_lt (u i - u' i); omega)
  exact Nat.cast_le.mpr this

theorem card_univ_le {L : ℕ} (hLM : M < L) : (univ : Finset (FinLatticeSites 4 M)).card ≤ L ^ 4 := by
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact Nat.pow_le_pow_left hLM.le 4

end Count

/-- **A bounded shell influence gives `FineOneBox`** [Lean]: cube of side `L ≥ 436 C` (whole torus in smaller volumes),
block cells, `λ = 1/L`, `γ = 1/2`, `D₀ = L − 1`, `n_max = L^4`. No `HandoverSide`, no `Kh`. -/
theorem fineOneBox_of_shellBound (T : Tuning) {C : ℝ} {L : ℕ} (hC : 0 ≤ C) (hL1 : 1 ≤ L) (hLC : 436 * C ≤ L)
    (h : WilsonShellBound T C L) : FineOneBox T := by
  obtain ⟨k₀, hk⟩ := h
  apply fineOneBox_of_wilsonOneBox
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL1
  refine ⟨blockCell T, 1, 1, cellGeometry_blockCell T, 1 / (L : ℝ), 1 / 2, ((L - 1 : ℕ) : ℝ), L ^ 4,
    by positivity, by norm_num, by norm_num, k₀, fun k hk₀ j => ?_⟩
  by_cases hLM : L ≤ coarseSide j
  · refine ⟨cube (coarseSide j) L, fun u => if InShell (cube (coarseSide j) L) u then C else 0,
      one_le_card_cube hL1 hLM, (card_cube hLM).le, cube_diam hL1 hLM, fun t z hz => ?_,
      cube_shell_oneBoxSum hL1 hLM hC hLC⟩
    have hz' : z.site - t ∉ cube (coarseSide j) L := by simpa [boxBlock] using hz
    by_cases hs : InShell (cube (coarseSide j) L) (z.site - t)
    · simp only [hs, ite_true]; exact hk k hk₀ j hLM t z hz' hs
    · simp only [hs, ite_false]; exact blockCell_influence_zero T k j (T.β k) _ t _ hs
  · push Not at hLM
    refine ⟨univ, fun _ => 0, ?_, card_univ_le hLM, univ_diam hLM, fun t z hz => ?_, ?_⟩
    · rw [card_univ]; exact Fintype.card_pos
    · simp [boxBlock] at hz
    · unfold OneBoxSum
      have : univ.filter (fun u : FinLatticeSites 4 (coarseSide j) => u ∉ (univ : Finset _)) = ∅ := by simp
      rw [this, sum_empty]; positivity

/-- **The same with the bound allowed to grow with the box**: shell influence `≤ L/436` on the cube of side `L`
suffices [Lean]. (The trivial bound is the number of block links, `4 L^4`.) -/
theorem fineOneBox_of_shellBound_linear (T : Tuning) {L : ℕ} (hL1 : 1 ≤ L)
    (h : WilsonShellBound T ((L : ℝ) / 436) L) : FineOneBox T :=
  fineOneBox_of_shellBound T (by positivity) hL1 (by rw [mul_div_cancel₀ _ (by norm_num)]) h

/-! ## The path route reduces to a shell bound -/

/-- Influence bounds are monotone in the bound on a nonempty block. -/
theorem isInfluenceBoundOn_mono {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    {Adm : (ι → S) → ((ι → S) → ℝ) → Prop} {B : Finset ι} (hB : B.Nonempty) {q : (ι → S) → Measure (ι → S)}
    {z : ι} {k k' : ℝ} (hk : k ≤ k') (h : IsInfluenceBoundOn Adm B q z k) : IsInfluenceBoundOn Adm B q z k' := by
  intro σ s F L hF hdep hadm hosc
  obtain ⟨y, hy⟩ := hB
  have hL : 0 ≤ L := (abs_nonneg _).trans (hosc σ y (σ y) hy)
  exact (h σ s F L hF hdep hadm hosc).trans (mul_le_mul_of_nonneg_right hk hL)

theorem boxBlock_cube_nonempty {M : ℕ} [NeZero M] {L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) (t : FinLatticeSites 4 M) :
    (boxBlock (cube M L) t).Nonempty := by
  refine ⟨⟨t, 0⟩, ?_⟩
  simp only [boxBlock, mem_filter, mem_univ, true_and, sub_self, cube, Fintype.mem_piFinset]
  intro i; rw [mem_seg hLM]; simp; omega

/-- The path tail summed over any box is at most `3 · 24^4` at the hand-over rate. -/
theorem sum_tail_le {M : ℕ} [NeZero M] (Λ₀ : Finset (FinLatticeSites 4 M)) (u : FinLatticeSites 4 M) :
    ∑ v ∈ Λ₀, tail (((7 : ℕ) : ℝ) * ρ₀) (siteDist u v) ≤ 3 * 24 ^ 4 := by
  set x := ((7 : ℕ) : ℝ) * ρ₀
  have hx0 : 0 ≤ x := mul_nonneg (by norm_num) (pow_nonneg sqrt_two_sub_one_pos.le 3)
  have hx1 : x ≤ 0.504 := seven_rho_le
  set t : ℝ := 23 / 25
  have ht0 : 0 ≤ t := by norm_num [t]
  have hxt : x ≤ t ^ 8 := by simp only [t]; norm_num at hx1 ⊢; linarith
  have hpt : ∀ v, tail x (siteDist u v) ≤ 3 * ∏ i, t ^ cyc (v i - u i) := by
    intro v
    unfold tail
    have hd : ∑ i, cyc (v i - u i) ≤ 4 * siteDist u v := by
      have : ∀ i ∈ (univ : Finset (Fin 4)), cyc (v i - u i) ≤ siteDist u v := fun i _ => by
        rw [cyc_sub_comm]; exact cyc_le_siteDist u v i
      simpa using sum_le_sum this
    have h1 : x ^ siteDist u v ≤ ∏ i, t ^ cyc (v i - u i) := by
      rw [prod_pow_eq_pow_sum]
      calc x ^ siteDist u v ≤ (t ^ 8) ^ siteDist u v := pow_le_pow_left₀ hx0 hxt _
        _ ≤ t ^ (4 * siteDist u v) := by
          rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ t ^ (∑ i, cyc (v i - u i)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    have h2 : 1 / (1 - x) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc x ^ siteDist u v / (1 - x) = x ^ siteDist u v * (1 / (1 - x)) := by ring
      _ ≤ (∏ i, t ^ cyc (v i - u i)) * 3 :=
        mul_le_mul h1 h2 (by rw [one_div]; exact inv_nonneg.2 (by linarith))
          (prod_nonneg fun _ _ => pow_nonneg ht0 _)
      _ = 3 * ∏ i, t ^ cyc (v i - u i) := by ring
  calc ∑ v ∈ Λ₀, tail x (siteDist u v) ≤ ∑ v, tail x (siteDist u v) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => tail_nonneg' hx0 (by linarith) _
    _ ≤ ∑ v, 3 * ∏ i, t ^ cyc (v i - u i) := sum_le_sum fun v _ => hpt v
    _ = 3 * (∑ a : ZMod M, t ^ cyc a) ^ 4 := by rw [← mul_sum, sum_prod_cyc]
    _ ≤ 3 * ((1 + t) / (1 - t)) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg ht0 _)
          (sum_cyc_le ht0 (by norm_num [t])) 4) (by norm_num)
    _ = 3 * 24 ^ 4 := by norm_num [t]

/-- **`HandoverSide` + shell domination by paths ⇒ a bounded shell influence**, `C = 3 · 24^4` [Lean]. -/
theorem shellBound_of_paths (T : Tuning) {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod N) (Xf i)] {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) {L : ℕ} (hL : 1 ≤ L)
    (hP : WilsonShellByPaths T N Kh 7 L) : WilsonShellBound T (3 * 24 ^ 4) L := by
  obtain ⟨k₀, hk⟩ := hP
  refine ⟨k₀, fun k hk₀ j hLM t z hz hsh => ?_⟩
  obtain ⟨κ, hinf, hpath⟩ := hk k hk₀ j hLM
  have hρ : 0 ≤ ρ₀ := pow_nonneg sqrt_two_sub_one_pos.le 3
  have hb := hpath _ hz hsh ρ₀ hρ (d_mul_rho_lt_one (by norm_num)) (slabRatio_le hK hs h)
  exact isInfluenceBoundOn_mono (boxBlock_cube_nonempty hL hLM t) (hb.trans (sum_tail_le _ _)) (hinf t z hz hsh)

/-- **`FineOneBox` from `HandoverSide` and shell domination by paths** [Lean], cube side `L ≥ 436 · 3 · 24^4`. -/
theorem fineOneBox_of_handoverSide_shellPaths (T : Tuning) {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type}
    [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod N) (Xf i)] {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) {L : ℕ} (hL : 436 * (3 * 24 ^ 4) ≤ L)
    (hP : WilsonShellByPaths T N Kh 7 L) : FineOneBox T :=
  fineOneBox_of_shellBound T (by norm_num) (by omega) (by exact_mod_cast hL)
    (shellBound_of_paths T hK hs h (by omega) hP)

end V9YM
