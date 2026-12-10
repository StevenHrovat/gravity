/-
GUID v9 / Yang-Mills, part 8: the grid lemma `GridPathSum`, closed.
Released under Apache 2.0.
-/
import V9YM.Grid

/-!
# `GridPathSum` holds: a cube of side `L = 10^8` on the torus, `λ = 10^{−8}`, `γ = 1/2`

**The box.** In `(ZMod M)^4` the cube `cube L = S^4`, `S = {0, …, L − 1}` (`L ≤ M`), `|cube L| = L^4`, diameter
`≤ L − 1`. In volumes with `M < L` the box is the whole torus (outside empty, sum `0`).

**The bound** (`cube_pathSum_le`, every `M ≥ L`, wrap-around included). For `u ∉ cube`, `v ∈ cube`, `d = siteDist u v`:
1. *Depth* (`depth_le`): some coordinate `i` has `δ(v_i) ≤ d`, `δ(c) = min(L − c, c + 1)`, on the torus for every
   `M ≥ L` (the way round the torus is at least `c + 1`). So no condition on `M` beyond `L ≤ M` is needed.
2. *Reach*: `boxReach(u) ≤ d + (L − 1)`.
3. *Split*: with `x e^λ ≤ t^8`, `x = 7ρ₀`: `x^d e^{λ d} ≤ t^{8d} ≤ (Σ_i s^{δ(v_i)}) · Π_i t^{cyc(u_i − v_i)}`, `s = t^4`,
   using `max ≥ (sum)/4`.
4. *Torus sums*: `Σ_{a ∈ ZMod M} t^{cyc a} ≤ (1 + t)/(1 − t)` (`sum_cyc_le`, uniform in `M`), so the sum over all `u` of
   the product is at most `((1 + t)/(1 − t))^4`; and `Σ_{v ∈ cube} Σ_i s^{δ(v_i)} ≤ 4 L^3 · 2s/(1 − s)`.

Total: `≤ e^{λ(L−1)}/(1 − x) · 4 L^3 · 2s/(1 − s) · ((1 + t)/(1 − t))^4`. With `t = 23/25`, `λ = 1/L`, `L = 10^8` this is
`≤ L^4/2` (`gridPathSum_closed`). The constants are crude (`n_max = 10^32`); only existence is claimed.
-/

open Finset ProofPhase ProofPhase.Unified ProofPhase.OneBox OneScale.LinkDist

noncomputable section

namespace V9YM

variable {M : ℕ} [NeZero M]

/-! ## Sums on `ZMod M` -/

theorem sum_val (f : ℕ → ℝ) : ∑ a : ZMod M, f a.val = ∑ k ∈ range M, f k := by
  refine Finset.sum_nbij' (fun a => a.val) (fun k => (k : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro a _; simpa using ZMod.val_lt a
  · intro k _; simp
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro k hk; have hk' : k < M := by simpa using hk
    exact ZMod.val_cast_of_lt hk'
  · intro a _; rfl

theorem geom_range_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (n : ℕ) : ∑ k ∈ range n, t ^ k ≤ 1 / (1 - t) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h0 h1
  rw [pow_zero] at this; rwa [range_eq_Ico]

/-- **The torus sum, uniform in `M`.** -/
theorem sum_cyc_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : ∑ a : ZMod M, t ^ cyc a ≤ (1 + t) / (1 - t) := by
  have hpt : ∀ a : ZMod M, t ^ cyc a ≤ t ^ a.val + t * t ^ (M - 1 - a.val) := by
    intro a
    have hv := ZMod.val_lt a
    rw [cyc_eq_min]
    rcases le_total a.val (M - a.val) with h | h
    · rw [min_eq_left h]; have := pow_nonneg h0 (M - 1 - a.val); nlinarith
    · rw [min_eq_right h, show M - a.val = (M - 1 - a.val) + 1 by omega, pow_succ]
      have := pow_nonneg h0 a.val; nlinarith
  calc ∑ a : ZMod M, t ^ cyc a ≤ ∑ a : ZMod M, (t ^ a.val + t * t ^ (M - 1 - a.val)) := sum_le_sum fun a _ => hpt a
    _ = ∑ k ∈ range M, t ^ k + t * ∑ k ∈ range M, t ^ (M - 1 - k) := by
        rw [sum_add_distrib, ← mul_sum, sum_val (fun k => t ^ k), sum_val (fun k => t ^ (M - 1 - k))]
    _ = ∑ k ∈ range M, t ^ k + t * ∑ k ∈ range M, t ^ k := by rw [sum_range_reflect (fun k => t ^ k) M]
    _ ≤ 1 / (1 - t) + t * (1 / (1 - t)) := by
        have := geom_range_le h0 h1 M; nlinarith
    _ = (1 + t) / (1 - t) := by ring

/-- Translation invariance on `ZMod M`. -/
theorem sum_sub_const (g : ZMod M → ℝ) (c : ZMod M) : ∑ a, g (a - c) = ∑ a, g a :=
  Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ => rfl)

/-! ## The cube -/

/-- `{0, …, L − 1} ⊆ ZMod M`. -/
def seg (M L : ℕ) : Finset (ZMod M) := (range L).image (fun k : ℕ => (k : ZMod M))

theorem mem_seg {L : ℕ} (hLM : L ≤ M) (a : ZMod M) : a ∈ seg M L ↔ a.val < L := by
  unfold seg; simp only [mem_image, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; rw [ZMod.val_cast_of_lt (by omega)]; exact hk
  · intro h; exact ⟨a.val, h, ZMod.natCast_zmod_val a⟩

theorem card_seg {L : ℕ} (hLM : L ≤ M) : (seg M L).card = L := by
  unfold seg
  rw [card_image_of_injOn, card_range]
  intro a ha b hb h
  simp only [coe_range, Set.mem_Iio] at ha hb
  have := congrArg ZMod.val h
  simp only at this
  rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this

/-- The cube of side `L` at the origin. -/
def cube (M L : ℕ) : Finset (FinLatticeSites 4 M) := Fintype.piFinset (fun _ : Fin 4 => seg M L)

theorem card_cube {L : ℕ} (hLM : L ≤ M) : (cube M L).card = L ^ 4 := by
  simp [cube, Fintype.card_piFinset, card_seg hLM]

/-- The depth of a coordinate in the segment. -/
def depth (L : ℕ) (c : ZMod M) : ℕ := min (L - c.val) (c.val + 1)

/-- **Depth, on the torus.** An outside point is at sup distance at least the depth of some coordinate of an inside
point, for every `M ≥ L`. -/
theorem depth_le {L : ℕ} (hLM : L ≤ M) {u v : FinLatticeSites 4 M} (hu : u ∉ cube M L) (hv : v ∈ cube M L) :
    ∃ i, depth L (v i) ≤ siteDist u v := by
  simp only [cube, Fintype.mem_piFinset, not_forall, mem_seg hLM] at hu hv
  obtain ⟨i, hi⟩ := hu
  refine ⟨i, le_trans ?_ (cyc_le_siteDist u v i)⟩
  have hvi := hv i
  have hui := ZMod.val_lt (u i)
  have hle : (v i).val ≤ (u i).val := by omega
  rw [cyc_eq_min, ZMod.val_sub hle]
  unfold depth
  omega

theorem siteDist_cube_le {L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) {v w : FinLatticeSites 4 M} (hv : v ∈ cube M L)
    (hw : w ∈ cube M L) : siteDist v w ≤ L - 1 := by
  simp only [cube, Fintype.mem_piFinset, mem_seg hLM] at hv hw
  exact siteDist_le fun i => cyc_sub_le_of_val_le (by have := hv i; omega) (by have := hw i; omega)

theorem boxReach_cube_le {L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) (u : FinLatticeSites 4 M) {v : FinLatticeSites 4 M}
    (hv : v ∈ cube M L) : boxReach (cube M L) u ≤ (siteDist u v : ℝ) + (L - 1 : ℕ) := by
  unfold boxReach
  have : (cube M L).sup (fun u' => siteDist u u') ≤ siteDist u v + (L - 1) :=
    Finset.sup_le fun w hw => (siteDist_triangle u v w).trans (by
      have := siteDist_cube_le hL hLM hv hw; omega)
  exact_mod_cast this

/-- `Σ_{c ∈ seg} s^{depth c} ≤ 2s/(1 − s)`. -/
theorem sum_depth_le {L : ℕ} (hLM : L ≤ M) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    ∑ c ∈ seg M L, s ^ depth L c ≤ 2 * s / (1 - s) := by
  unfold seg
  rw [sum_image (fun a ha b hb h => by
    have ha : a < L := by simpa using ha
    have hb : b < L := by simpa using hb
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this)]
  have hpt : ∀ k ∈ range L, s ^ depth L (k : ZMod M) ≤ s * s ^ (L - 1 - k) + s * s ^ k := by
    intro k hk
    rw [mem_range] at hk
    unfold depth
    rw [ZMod.val_cast_of_lt (by omega)]
    rcases le_total (L - k) (k + 1) with h | h
    · rw [min_eq_left h, show L - k = (L - 1 - k) + 1 by omega, pow_succ]
      have := pow_nonneg h0 k; nlinarith [pow_nonneg h0 (L - 1 - k)]
    · rw [min_eq_right h, pow_succ]; nlinarith [pow_nonneg h0 (L - 1 - k), pow_nonneg h0 k]
  calc ∑ k ∈ range L, s ^ depth L (k : ZMod M) ≤ ∑ k ∈ range L, (s * s ^ (L - 1 - k) + s * s ^ k) :=
        sum_le_sum hpt
    _ = s * ∑ k ∈ range L, s ^ k + s * ∑ k ∈ range L, s ^ k := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_reflect (fun k => s ^ k) L]
    _ ≤ s * (1 / (1 - s)) + s * (1 / (1 - s)) := by
        have := geom_range_le h0 h1 L; nlinarith
    _ = 2 * s / (1 - s) := by ring

/-- The sum over the cube of the depth weight of one coordinate. -/
theorem sum_cube_depth {L : ℕ} (hLM : L ≤ M) (s : ℝ) (i : Fin 4) :
    ∑ v ∈ cube M L, s ^ depth L (v i) = (∑ c ∈ seg M L, s ^ depth L c) * (L : ℝ) ^ 3 := by
  have h := prod_univ_sum (fun _ : Fin 4 => seg M L)
    (fun (j : Fin 4) (c : ZMod M) => if j = i then s ^ depth L c else (1 : ℝ))
  have hprod : ∀ v : FinLatticeSites 4 M,
      ∏ j, (if j = i then s ^ depth L (v j) else (1 : ℝ)) = s ^ depth L (v i) := by
    intro v; simp [prod_ite_eq']
  simp only [hprod] at h
  unfold cube; rw [← h]
  have hs : ∀ j : Fin 4, ∑ c ∈ seg M L, (if j = i then s ^ depth L c else (1 : ℝ)) =
      if j = i then ∑ c ∈ seg M L, s ^ depth L c else (L : ℝ) := by
    intro j; split_ifs <;> simp [card_seg hLM]
  simp only [hs]
  fin_cases i <;> simp [Fin.prod_univ_four] <;> ring

/-- The sum over all points of the product weight. -/
theorem sum_prod_cyc (t : ℝ) (v : FinLatticeSites 4 M) :
    ∑ u : FinLatticeSites 4 M, ∏ i, t ^ cyc (u i - v i) = (∑ a : ZMod M, t ^ cyc a) ^ 4 := by
  have h := prod_univ_sum (fun _ : Fin 4 => (univ : Finset (ZMod M))) (fun i a => t ^ cyc (a - v i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [sum_sub_const (fun a => t ^ cyc a), prod_const, card_univ, Fintype.card_fin]

/-! ## The bound -/

/-- **The cube path sum on the torus**, every `M ≥ L`. -/
theorem cube_pathSum_le {L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) {t lam : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlam : 0 ≤ lam) (hy : ((7 : ℕ) : ℝ) * ρ₀ * Real.exp lam ≤ t ^ 8) :
    ∑ u ∈ univ.filter (fun u => u ∉ cube M L),
        (∑ v ∈ cube M L, tail (((7 : ℕ) : ℝ) * ρ₀) (siteDist u v)) * Real.exp (lam * boxReach (cube M L) u) ≤
      Real.exp (lam * (L - 1 : ℕ)) / (1 - ((7 : ℕ) : ℝ) * ρ₀) *
        (4 * (L : ℝ) ^ 3 * (2 * t ^ 4 / (1 - t ^ 4))) * ((1 + t) / (1 - t)) ^ 4 := by
  set x : ℝ := ((7 : ℕ) : ℝ) * ρ₀ with hx
  have hx0 : 0 ≤ x := mul_nonneg (by norm_num) (pow_nonneg sqrt_two_sub_one_pos.le 3)
  have hx1 : x < 1 := d_mul_rho_lt_one (by norm_num)
  set s : ℝ := t ^ 4 with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by rw [hs]; exact pow_lt_one₀ ht0 ht1 (by norm_num)
  set E : ℝ := Real.exp (lam * (L - 1 : ℕ)) with hE
  set W : FinLatticeSites 4 M → ℝ := fun v => ∑ i, s ^ depth L (v i) with hW
  set P : FinLatticeSites 4 M → FinLatticeSites 4 M → ℝ := fun u v => ∏ i, t ^ cyc (u i - v i) with hP
  have hP0 : ∀ u v, 0 ≤ P u v := fun u v => prod_nonneg fun i _ => pow_nonneg ht0 _
  have hW0 : ∀ v, 0 ≤ W v := fun v => sum_nonneg fun i _ => pow_nonneg hs0 _
  -- the pointwise bound
  have hpt : ∀ u, u ∉ cube M L → ∀ v ∈ cube M L,
      tail x (siteDist u v) * Real.exp (lam * boxReach (cube M L) u) ≤ E / (1 - x) * (W v * P u v) := by
    intro u hu v hv
    set d := siteDist u v
    have hreach := boxReach_cube_le hL hLM u hv
    have he : Real.exp (lam * boxReach (cube M L) u) ≤ E * Real.exp lam ^ d := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hxd : x ^ d * Real.exp lam ^ d ≤ (t ^ 8) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hy d
    -- t^{8d} = s^d · t^{4d}
    have hsplit : (t ^ 8) ^ d = s ^ d * t ^ (4 * d) := by
      rw [hs, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    obtain ⟨i, hi⟩ := depth_le hLM hu hv
    have h1 : s ^ d ≤ W v := by
      calc s ^ d ≤ s ^ depth L (v i) := pow_le_pow_of_le_one hs0 hs1.le hi
        _ ≤ W v := single_le_sum (f := fun i => s ^ depth L (v i)) (fun j _ => pow_nonneg hs0 _) (mem_univ i)
    have h2 : t ^ (4 * d) ≤ P u v := by
      show t ^ (4 * d) ≤ ∏ i, t ^ cyc (u i - v i)
      rw [prod_pow_eq_pow_sum]
      apply pow_le_pow_of_le_one ht0 ht1.le
      calc ∑ i, cyc (u i - v i) ≤ ∑ _i : Fin 4, d := sum_le_sum fun i _ => cyc_le_siteDist u v i
        _ = 4 * d := by simp
    have h1x : 0 < 1 - x := by linarith
    unfold tail
    calc x ^ d / (1 - x) * Real.exp (lam * boxReach (cube M L) u) ≤ x ^ d / (1 - x) * (E * Real.exp lam ^ d) :=
          mul_le_mul_of_nonneg_left he (div_nonneg (pow_nonneg hx0 _) h1x.le)
      _ = E / (1 - x) * (x ^ d * Real.exp lam ^ d) := by ring
      _ ≤ E / (1 - x) * (s ^ d * t ^ (4 * d)) := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left hxd (div_nonneg (Real.exp_pos _).le h1x.le)
      _ ≤ E / (1 - x) * (W v * P u v) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.exp_pos _).le h1x.le)
          exact mul_le_mul h1 h2 (pow_nonneg ht0 _) (hW0 v)
  have hC : 0 ≤ E / (1 - x) := div_nonneg (Real.exp_pos _).le (by linarith)
  calc ∑ u ∈ univ.filter (fun u => u ∉ cube M L),
          (∑ v ∈ cube M L, tail x (siteDist u v)) * Real.exp (lam * boxReach (cube M L) u)
        = ∑ u ∈ univ.filter (fun u => u ∉ cube M L),
            ∑ v ∈ cube M L, tail x (siteDist u v) * Real.exp (lam * boxReach (cube M L) u) := by
          simp only [sum_mul]
      _ ≤ ∑ u ∈ univ.filter (fun u => u ∉ cube M L), ∑ v ∈ cube M L, E / (1 - x) * (W v * P u v) :=
          sum_le_sum fun u hu => sum_le_sum fun v hv => hpt u (mem_filter.1 hu).2 v hv
      _ ≤ ∑ u : FinLatticeSites 4 M, ∑ v ∈ cube M L, E / (1 - x) * (W v * P u v) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
            sum_nonneg fun v _ => mul_nonneg hC (mul_nonneg (hW0 v) (hP0 u v))
      _ = E / (1 - x) * ∑ v ∈ cube M L, W v * ∑ u : FinLatticeSites 4 M, P u v := by
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun v _ => ?_; rw [mul_sum, mul_sum]
      _ = E / (1 - x) * ((∑ v ∈ cube M L, W v) * (∑ a : ZMod M, t ^ cyc a) ^ 4) := by
          rw [sum_mul]; congr 1; refine sum_congr rfl fun v _ => ?_; rw [hP, sum_prod_cyc]
      _ ≤ E / (1 - x) * ((4 * (L : ℝ) ^ 3 * (2 * s / (1 - s))) * ((1 + t) / (1 - t)) ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          have hWs : ∑ v ∈ cube M L, W v ≤ 4 * (L : ℝ) ^ 3 * (2 * s / (1 - s)) := by
            rw [hW, sum_comm]
            simp only [sum_cube_depth hLM s]
            calc ∑ _i : Fin 4, (∑ c ∈ seg M L, s ^ depth L c) * (L : ℝ) ^ 3
                ≤ ∑ _i : Fin 4, (2 * s / (1 - s)) * (L : ℝ) ^ 3 :=
                  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sum_depth_le hLM hs0 hs1) (by positivity)
              _ = 4 * (L : ℝ) ^ 3 * (2 * s / (1 - s)) := by simp; ring
          have hB : 0 ≤ ∑ a : ZMod M, t ^ cyc a := sum_nonneg fun a _ => pow_nonneg ht0 _
          have hB' := sum_cyc_le (M := M) ht0 ht1
          have hWn : 0 ≤ ∑ v ∈ cube M L, W v := sum_nonneg fun v _ => hW0 v
          exact mul_le_mul hWs (pow_le_pow_left₀ hB hB' 4) (pow_nonneg hB 4) (by
            have : 0 ≤ 2 * s / (1 - s) := div_nonneg (by positivity) (by linarith); positivity)
      _ = _ := by ring

/-! ## The numbers -/

/-- The cube side. -/
abbrev Lside : ℕ := 10 ^ 8

theorem one_le_Lside : 1 ≤ Lside := Nat.one_le_pow _ _ (by norm_num)

theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by linarith)]
  nlinarith [Real.exp_pos x]

theorem seven_rho_le : ((7 : ℕ) : ℝ) * ρ₀ ≤ 0.504 := by
  have := rho_le; push_cast; linarith

theorem hy_num : ((7 : ℕ) : ℝ) * ρ₀ * Real.exp (1 / (Lside : ℝ)) ≤ (23 / 25 : ℝ) ^ 8 := by
  have he : Real.exp (1 / (Lside : ℝ)) ≤ 1.01 := by
    refine (exp_le_inv_one_sub (by norm_num)).trans ?_
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have h7 := seven_rho_le
  have h0 : 0 ≤ ((7 : ℕ) : ℝ) * ρ₀ := mul_nonneg (by norm_num) (pow_nonneg sqrt_two_sub_one_pos.le 3)
  calc ((7 : ℕ) : ℝ) * ρ₀ * Real.exp (1 / (Lside : ℝ)) ≤ 0.504 * 1.01 :=
        mul_le_mul h7 he (Real.exp_pos _).le (by norm_num)
    _ ≤ (23 / 25 : ℝ) ^ 8 := by norm_num

/-- **The cube clears the one-box sum** at `L = 10^8`, `λ = 1/L`, `γ = 1/2`, in every volume `M ≥ L`. -/
theorem cube_pathSumBelow (hLM : Lside ≤ M) :
    PathSumBelow (fun u v : FinLatticeSites 4 M => siteDist u v) (boxReach (cube M Lside)) (cube M Lside) 7 ρ₀
      (1 / (Lside : ℝ)) (1 / 2) := by
  unfold PathSumBelow
  have hb := cube_pathSum_le (M := M) (L := Lside) (by norm_num) hLM (t := 23 / 25) (lam := 1 / (Lside : ℝ))
    (by norm_num) (by norm_num) (by positivity) hy_num
  refine hb.trans ?_
  rw [card_cube hLM]
  have hE : Real.exp (1 / (Lside : ℝ) * ((Lside - 1 : ℕ) : ℝ)) ≤ 2.72 := by
    have h1 : 1 / (Lside : ℝ) * ((Lside - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact_mod_cast Nat.sub_le _ _
    exact (Real.exp_le_exp.2 h1).trans (by have := Real.exp_one_lt_d9; linarith)
  have h7 := seven_rho_le
  have h05 : (0.504 : ℝ) < 1 := by norm_num
  have hd : 0 < 1 - ((7 : ℕ) : ℝ) * ρ₀ := sub_pos.2 (lt_of_le_of_lt h7 h05)
  have hinv : 1 / (1 - ((7 : ℕ) : ℝ) * ρ₀) ≤ 1 / (1 - 0.504) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hC : Real.exp (1 / (Lside : ℝ) * ((Lside - 1 : ℕ) : ℝ)) / (1 - ((7 : ℕ) : ℝ) * ρ₀) ≤ 2.72 * (1 / (1 - 0.504)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hE hinv (by positivity) (by norm_num)
  have hrest : 0 ≤ 4 * ((Lside : ℕ) : ℝ) ^ 3 * (2 * (23 / 25 : ℝ) ^ 4 / (1 - (23 / 25) ^ 4)) *
      ((1 + 23 / 25) / (1 - 23 / 25)) ^ 4 := by norm_num
  calc Real.exp (1 / (Lside : ℝ) * ((Lside - 1 : ℕ) : ℝ)) / (1 - ((7 : ℕ) : ℝ) * ρ₀) *
        (4 * ((Lside : ℕ) : ℝ) ^ 3 * (2 * (23 / 25 : ℝ) ^ 4 / (1 - (23 / 25) ^ 4))) * ((1 + 23 / 25) / (1 - 23 / 25)) ^ 4
      = Real.exp (1 / (Lside : ℝ) * ((Lside - 1 : ℕ) : ℝ)) / (1 - ((7 : ℕ) : ℝ) * ρ₀) *
        (4 * ((Lside : ℕ) : ℝ) ^ 3 * (2 * (23 / 25 : ℝ) ^ 4 / (1 - (23 / 25) ^ 4)) * ((1 + 23 / 25) / (1 - 23 / 25)) ^ 4) := by
        ring
    _ ≤ 2.72 * (1 / (1 - 0.504)) *
        (4 * ((Lside : ℕ) : ℝ) ^ 3 * (2 * (23 / 25 : ℝ) ^ 4 / (1 - (23 / 25) ^ 4)) * ((1 + 23 / 25) / (1 - 23 / 25)) ^ 4) :=
        mul_le_mul_of_nonneg_right hC hrest
    _ ≤ 1 / 2 * (((Lside ^ 4 : ℕ)) : ℝ) := by norm_num

/-- In a small volume the whole torus is the box: nothing is outside. -/
theorem univ_pathSumBelow (lam γ : ℝ) (hγ : 0 ≤ γ) :
    PathSumBelow (fun u v : FinLatticeSites 4 M => siteDist u v) (boxReach (univ : Finset (FinLatticeSites 4 M)))
      univ 7 ρ₀ lam γ := by
  unfold PathSumBelow
  have : univ.filter (fun u : FinLatticeSites 4 M => u ∉ (univ : Finset (FinLatticeSites 4 M))) = ∅ := by simp
  rw [this, sum_empty]; positivity

theorem cube_diam {L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) :
    ∀ u ∈ cube M L, ∀ u' ∈ cube M L, (siteDist u u' : ℝ) ≤ ((L - 1 : ℕ) : ℝ) :=
  fun _ hu _ hu' => Nat.cast_le.mpr (siteDist_cube_le hL hLM hu hu')

/-- The box choice in one volume `M` (any `M ≥ 1`). -/
theorem box_exists :
    ∃ Λ₀ : Finset (FinLatticeSites 4 M), 1 ≤ Λ₀.card ∧ Λ₀.card ≤ Lside ^ 4 ∧
      (∀ u ∈ Λ₀, ∀ u' ∈ Λ₀, (siteDist u u' : ℝ) ≤ ((Lside - 1 : ℕ) : ℝ)) ∧
      PathSumBelow (fun u v => siteDist u v) (boxReach Λ₀) Λ₀ 7 ρ₀ (1 / (Lside : ℝ)) (1 / 2) := by
  by_cases hLM : Lside ≤ M
  · refine ⟨cube M Lside, ?_, ?_, ?_, cube_pathSumBelow hLM⟩
    · rw [card_cube hLM]; exact Nat.one_le_pow _ _ (by norm_num)
    · rw [card_cube hLM]
    · exact cube_diam one_le_Lside hLM
  · push Not at hLM
    refine ⟨univ, ?_, ?_, ?_, univ_pathSumBelow _ _ (by norm_num)⟩
    · rw [card_univ]; exact Fintype.card_pos
    · rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact Nat.pow_le_pow_left hLM.le 4
    · intro u _ u' _
      have : siteDist u u' ≤ Lside - 1 :=
        siteDist_le fun i => (cyc_le_val _).trans (by have := ZMod.val_lt (u i - u' i); omega)
      exact Nat.cast_le.mpr this

/-- **`GridPathSum` holds**: `d = 7`, `D₀ = 10^8 − 1`, `n_max = 10^32`, `λ = 10^{−8}`, `γ = 1/2`, every coarse
volume (cube of side `10^8` when it fits, the whole torus otherwise). No condition on `coarseSide`. -/
theorem gridPathSum_closed :
    GridPathSum 7 ((Lside - 1 : ℕ) : ℝ) (Lside ^ 4) (1 / (Lside : ℝ)) (1 / 2) :=
  fun _ => box_exists

/-- **`FineOneBox` from `HandoverSide` and the identification alone** (the grid lemma is now a theorem):
`D₀ = 10^8 − 1`, `n_max = 10^32`. -/
theorem fineOneBox_of_handoverSide_identification (T : Tuning) {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type}
    [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod N) (Xf i)] {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh)
    (hF : FineStructureByPaths T N Kh 7 ((Lside - 1 : ℕ) : ℝ) (Lside ^ 4)) : FineOneBox T :=
  fineOneBox_of_paths T hK hs h hF (by positivity) (by norm_num) (by norm_num) gridPathSum_closed

end V9YM
