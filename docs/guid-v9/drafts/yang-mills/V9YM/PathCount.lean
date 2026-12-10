/-
GUID v9 / Yang-Mills, part 6: path counting, from the chain form to D6's one-box sum.
Released under Apache 2.0.
-/
import V9YM.Bridge
import ProofPhase.OneBox.Criterion

/-!
# Path counting: per-step ratio bound ⇒ D6's `OneBoxSum`

D6 III.5.4/III.5.9 bounds the influence between two boxes at distance `D` by a sum over paths of boxes, each box costing
at most the per-step ratio `ρ`, with `d` continuations per step: `Σ_{m ≥ D} (dρ)^m = (dρ)^D/(1 − dρ)` (`tail`,
`hasSum_tail`). This file proves the *combinatorial* half of that step in Lean and names the *identification* half.

* `PathDominated κ dist Λ₀ d ρ` (**named; the identification, open for the Wilson measure**): the influence number of
  every outside position `u` is at most `Σ_{v ∈ Λ₀} tail(dρ, dist u v)`.
* `InfluenceByPaths Kh κ dist Λ₀ d`: the same with `ρ` any uniform bound on the physical slab ratios of `Kh`
  (`slabRatio`, `V9YM/Bridge.lean`). This is what ties the influence numbers to the kernels of `HandoverSide`.
* **`oneBoxSum_of_paths`**: path domination plus the numeric path sum below `γ|Λ₀|` gives D6's `OneBoxSum` (the
  definition of `ProofPhase/OneBox/Criterion.lean`, unchanged).
* **`pathDominated_of_handoverSide`**: `HandoverSide` + `InfluenceByPaths` give path domination at `ρ = (√2 − 1)^3` for
  every `d ≤ 14`.
* `sum_le_shells`: the shell decomposition `Σ_u g(ℓ u) ≤ Σ_n S(n) g(n)` from a shell count `S`.

**1D chain (closed).** Positions `Fin M` (a chain of `M` boxes, any `M`), distance `|i − j|`, one-site box `{i₀}`,
`Ehat = distance`: every shell has at most 2 positions (`chain_shell_card`), and with `HandoverSide` and
`InfluenceByPaths` at `d = 1` the one-box sum holds with `λ = 1/2`, `γ = 1/2`, uniformly in `M`
(`chain_oneBoxSum_of_handoverSide`). The 1D sum is `≤ 2θ/((1 − θ)(1 − ρ)) ≤ 0.30`, `θ = ρ e^{1/2} ≤ 0.12`.
-/

open Finset ProofPhase.Unified ProofPhase.OneBox

noncomputable section

namespace V9YM

/-! ## The path tail -/

/-- `Σ_{m ≥ n} x^m`, in closed form. -/
def tail (x : ℝ) (n : ℕ) : ℝ := x ^ n / (1 - x)

theorem hasSum_tail {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : HasSum (fun m => x ^ (n + m)) (tail x n) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (x ^ n)
  simpa [tail, pow_add, div_eq_mul_inv] using this

theorem tail_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : 0 ≤ tail x n :=
  div_nonneg (pow_nonneg h0 n) (by linarith)

theorem tail_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y < 1) (n : ℕ) : tail x n ≤ tail y n :=
  div_le_div₀ (pow_nonneg (h0.trans hxy) n) (pow_le_pow_left₀ h0 hxy n) (by linarith) (by linarith)

/-! ## The named identification and the abstract theorem -/

section Abstract

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **Path domination (named; for the Wilson measure, the identification, open).** The influence number of every
outside position is at most the path tail summed over the box sites. -/
def PathDominated (κ : U → ℝ) (dist : U → U → ℕ) (Λ₀ : Finset U) (d : ℕ) (ρ : ℝ) : Prop :=
  ∀ u, u ∉ Λ₀ → κ u ≤ ∑ v ∈ Λ₀, tail (d * ρ) (dist u v)

/-- The numeric path sum that D6's one-box sum asks of the path bound. -/
def PathSumBelow (dist : U → U → ℕ) (Ehat : U → ℝ) (Λ₀ : Finset U) (d : ℕ) (ρ lam γ : ℝ) : Prop :=
  ∑ u ∈ univ.filter (fun u => u ∉ Λ₀), (∑ v ∈ Λ₀, tail (d * ρ) (dist u v)) * Real.exp (lam * Ehat u) ≤ γ * Λ₀.card

/-- **Path domination and the numeric path sum give D6's `OneBoxSum`.** -/
theorem oneBoxSum_of_paths {κ Ehat : U → ℝ} {dist : U → U → ℕ} {Λ₀ : Finset U} {d : ℕ} {ρ lam γ : ℝ}
    (hκ : PathDominated κ dist Λ₀ d ρ) (hs : PathSumBelow dist Ehat Λ₀ d ρ lam γ) : OneBoxSum κ Ehat Λ₀ lam γ := by
  unfold OneBoxSum
  refine le_trans (sum_le_sum fun u hu => ?_) hs
  exact mul_le_mul_of_nonneg_right (hκ u (mem_filter.1 hu).2) (Real.exp_pos _).le

/-- **The shell decomposition.** -/
theorem sum_le_shells {V : Type*} (s : Finset V) (ℓ : V → ℕ) {R : ℕ} (hR : ∀ u ∈ s, ℓ u < R) (S : ℕ → ℝ)
    (hS : ∀ n, ((s.filter (fun u => ℓ u = n)).card : ℝ) ≤ S n) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ u ∈ s, g (ℓ u) ≤ ∑ n ∈ range R, S n * g n := by
  rw [← sum_fiberwise_of_maps_to (g := ℓ) (t := range R) (fun u hu => mem_range.2 (hR u hu))]
  refine sum_le_sum fun n _ => ?_
  rw [sum_congr rfl (fun u hu => by rw [(mem_filter.1 hu).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hS n) (hg n)

end Abstract

/-! ## From `HandoverSide` -/

section Kernel

variable {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod N) (Xf i)]
  {U : Type*} [Fintype U] [DecidableEq U]

/-- **Influence by paths of slabs (named; the identification, open).** For every uniform bound `ρ` on the physical
`3 L_h` slab ratios of `Kh` with `dρ < 1`, the influence numbers are path dominated at `ρ`. -/
def InfluenceByPaths (N : ℕ) [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod N) (Xf i)] (Kh : ∀ i, Xf i → Xf i → ℝ) (κ : U → ℝ) (dist : U → U → ℕ) (Λ₀ : Finset U) (d : ℕ) : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → d * ρ < 1 → (∀ ω : Outside N Xf, slabRatio (N := N) Kh ω ≤ ρ) → PathDominated κ dist Λ₀ d ρ

theorem d_mul_rho_lt_one {d : ℕ} (hd : d ≤ 14) : (d : ℝ) * (√2 - 1) ^ 3 < 1 := by
  have := three_steps_clear (μ := d) (Nat.cast_nonneg d) (by exact_mod_cast hd)
  linarith [mul_comm ((√2 - 1) ^ 3) (d : ℝ)]

/-- **`HandoverSide` + influence by paths ⇒ path domination at `ρ = (√2 − 1)^3`**, every `d ≤ 14`. -/
theorem pathDominated_of_handoverSide {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) {κ : U → ℝ} {dist : U → U → ℕ} {Λ₀ : Finset U} {d : ℕ}
    (hd : d ≤ 14) (hI : InfluenceByPaths N Kh κ dist Λ₀ d) : PathDominated κ dist Λ₀ d ((√2 - 1) ^ 3) :=
  hI _ (pow_nonneg sqrt_two_sub_one_pos.le 3) (d_mul_rho_lt_one hd) (slabRatio_le hK hs h)

/-- **From `HandoverSide` to D6's `OneBoxSum`**, any geometry: the identification and the numeric path sum at
`ρ = (√2 − 1)^3` are the remaining inputs. -/
theorem oneBoxSum_of_handoverSide {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) {κ Ehat : U → ℝ} {dist : U → U → ℕ} {Λ₀ : Finset U}
    {d : ℕ} (hd : d ≤ 14) (hI : InfluenceByPaths N Kh κ dist Λ₀ d) {lam γ : ℝ}
    (hsum : PathSumBelow dist Ehat Λ₀ d ((√2 - 1) ^ 3) lam γ) : OneBoxSum κ Ehat Λ₀ lam γ :=
  oneBoxSum_of_paths (pathDominated_of_handoverSide hK hs h hd hI) hsum

end Kernel

/-! ## The 1D chain: closed -/

section Chain

variable {M : ℕ}

/-- Distance along the chain. -/
def chainDist (i j : Fin M) : ℕ := max (i : ℕ) j - min (i : ℕ) j

theorem chainDist_self (i : Fin M) : chainDist i i = 0 := by simp [chainDist]

/-- Every shell of the chain has at most two positions. -/
theorem chain_shell_card (i₀ : Fin M) (s : Finset (Fin M)) (n : ℕ) :
    ((s.filter (fun u => chainDist u i₀ = n)).card : ℝ) ≤ 2 := by
  have hsub : (s.filter (fun u => chainDist u i₀ = n)).map Fin.valEmbedding ⊆ {(i₀ : ℕ) + n, (i₀ : ℕ) - n} := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := mem_map.1 ha
    have hd := (mem_filter.1 hu).2
    unfold chainDist at hd
    simp only [mem_insert, mem_singleton, Fin.valEmbedding_apply]
    omega
  have := card_le_card hsub
  rw [card_map] at this
  have h2 : ({(i₀ : ℕ) + n, (i₀ : ℕ) - n} : Finset ℕ).card ≤ 2 := card_le_two
  exact_mod_cast this.trans h2

theorem exp_half_le : Real.exp (1 / 2) ≤ 1.65 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem rho_le : (√2 - 1) ^ 3 ≤ (0.072 : ℝ) := by
  have hs : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 : 0 ≤ √2 - 1 := sqrt_two_sub_one_pos.le
  have : √2 - 1 ≤ 0.4143 := by linarith
  calc (√2 - 1) ^ 3 ≤ 0.4143 ^ 3 := pow_le_pow_left₀ h0 this 3
    _ ≤ 0.072 := by norm_num

/-- **The 1D numeric path sum** (one-site box, `d = 1`, `ρ = (√2 − 1)^3`, `λ = 1/2`, `γ = 1/2`), every chain length. -/
theorem chain_pathSumBelow (i₀ : Fin M) :
    PathSumBelow (chainDist (M := M)) (fun u => (chainDist u i₀ : ℝ)) {i₀} 1 ((√2 - 1) ^ 3) (1 / 2) (1 / 2) := by
  unfold PathSumBelow
  set ρ : ℝ := (√2 - 1) ^ 3 with hρ
  have hρ0 : 0 ≤ ρ := pow_nonneg sqrt_two_sub_one_pos.le 3
  have hρ1 : ρ ≤ 0.072 := rho_le
  set θ : ℝ := ρ * Real.exp (1 / 2) with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg hρ0 (Real.exp_pos _).le
  have hθ1 : θ ≤ 0.1188 := by
    have := mul_le_mul hρ1 exp_half_le (Real.exp_pos _).le (by norm_num); rw [hθ]; linarith
  -- each term is `θ^n/(1 − ρ)` with `n` the distance
  have hterm : ∀ u, (∑ v ∈ ({i₀} : Finset (Fin M)), tail ((1 : ℕ) * ρ) (chainDist u v)) *
      Real.exp (1 / 2 * (chainDist u i₀ : ℝ)) = θ ^ (chainDist u i₀) / (1 - ρ) := by
    intro u
    rw [sum_singleton, Nat.cast_one, one_mul, tail, hθ, mul_pow, show 1 / 2 * (chainDist u i₀ : ℝ) =
      (chainDist u i₀ : ℕ) * (1 / 2) by ring, Real.exp_nat_mul]
    ring
  simp_rw [hterm]
  set s := univ.filter (fun u : Fin M => u ∉ ({i₀} : Finset (Fin M)))
  have hR : ∀ u ∈ s, chainDist u i₀ < M + 1 := fun u _ => by unfold chainDist; omega
  have hpos : ∀ u ∈ s, chainDist u i₀ ≠ 0 := by
    intro u hu h0
    have hne : u ≠ i₀ := by simpa [s] using hu
    apply hne; unfold chainDist at h0; ext; omega
  have hS : ∀ n, ((s.filter (fun u => chainDist u i₀ = n)).card : ℝ) ≤ if n = 0 then 0 else 2 := by
    intro n
    split_ifs with hn
    · subst hn
      have : s.filter (fun u => chainDist u i₀ = 0) = ∅ :=
        filter_eq_empty_iff.2 fun u hu => hpos u hu
      simp [this]
    · exact chain_shell_card i₀ s n
  have h1ρ : 0 < 1 - ρ := by linarith
  have key := sum_le_shells s (fun u => chainDist u i₀) hR _ hS (fun n => θ ^ n / (1 - ρ))
    (fun n => div_nonneg (pow_nonneg hθ0 n) h1ρ.le)
  refine key.trans ?_
  -- `Σ_{1 ≤ n ≤ M} 2 θ^n/(1 − ρ) ≤ 2θ/((1 − θ)(1 − ρ)) ≤ 1/2`
  have hsplit : ∑ n ∈ range (M + 1), (if n = 0 then (0 : ℝ) else 2) * (θ ^ n / (1 - ρ)) =
      2 / (1 - ρ) * ∑ n ∈ Ico 1 (M + 1), θ ^ n := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (show 0 < M + 1 by omega)]
    rw [show ((if (0 : ℕ) = 0 then (0 : ℝ) else 2) * (θ ^ 0 / (1 - ρ))) = 0 by simp, zero_add, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : n ≠ 0 := by have := (mem_Ico.1 hn).1; omega
    simp only [hn1, if_false]; ring
  rw [hsplit]
  have hg : ∑ n ∈ Ico 1 (M + 1), θ ^ n ≤ θ ^ 1 / (1 - θ) := geom_sum_Ico_le_of_lt_one hθ0 (by linarith)
  have h1θ : 0 < 1 - θ := by linarith
  calc 2 / (1 - ρ) * ∑ n ∈ Ico 1 (M + 1), θ ^ n ≤ 2 / (1 - ρ) * (θ ^ 1 / (1 - θ)) :=
        mul_le_mul_of_nonneg_left hg (div_nonneg (by norm_num) h1ρ.le)
    _ ≤ 1 / 2 * ((({i₀} : Finset (Fin M)).card : ℕ) : ℝ) := by
        rw [card_singleton, Nat.cast_one, mul_one, pow_one, div_mul_div_comm, div_le_iff₀ (by positivity)]
        nlinarith

/-- **The 1D chain closes**: `HandoverSide` and influence by paths (`d = 1`) give D6's `OneBoxSum` for the one-site box
on a chain of any length, with `λ = 1/2`, `γ = 1/2`. -/
theorem chain_oneBoxSum_of_handoverSide {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod N) (Xf i)] {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) (i₀ : Fin M) {κ : Fin M → ℝ}
    (hI : InfluenceByPaths N Kh κ (chainDist (M := M)) {i₀} 1) :
    OneBoxSum κ (fun u => (chainDist u i₀ : ℝ)) {i₀} (1 / 2) (1 / 2) :=
  oneBoxSum_of_handoverSide hK hs h (by norm_num) hI (chain_pathSumBelow i₀)

end Chain

end V9YM
