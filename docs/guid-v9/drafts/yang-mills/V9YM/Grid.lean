/-
GUID v9 / Yang-Mills, part 7: the Z^4 grid and D6's `FineOneBox`.
Released under Apache 2.0.
-/
import V9YM.PathCount
import ProofPhase.OneBox.Fine

/-!
# From `HandoverSide` to D6's `FineOneBox`: what closes and the one grid lemma left

`FineOneBox T` (D6 III.5.9, `ProofPhase/OneBox/Fine.lean`, unchanged) asks, from some level on and in every volume, for
a box `Λ₀` of coarse sites, influence numbers `κ`, and a gauge-covariant block specification `P` of the *lifted SU(2)
Wilson measure of the tuning `T`*, with `IsInfluenceBoundOn … (P.spec t) z (κ …)` and the one-box sum `OneBoxSum κ
(boxReach Λ₀) Λ₀ λ γ`, `γ < 1`.

**Why `HandoverSide` alone cannot give it.** `HandoverSide N Kh` is a statement about an arbitrary family of finite
kernels `Kh`; nothing in it refers to `T` or to the Wilson measure. So any theorem concluding `FineOneBox T` must take
an *identification* linking the influence numbers of the Wilson block specification to the kernels. That link is
`FineStructureByPaths` below (named; **open**): it is `FineOneBox`'s structural part verbatim, for every admissible box,
with the one-box sum replaced by `InfluenceByPaths` (the influence numbers are path dominated at every uniform bound on
the slab ratios of `Kh`).

**What closes [Lean].**
* `fineOneBox_of_paths`: `HandoverSide` + `FineStructureByPaths` (`d = 7`) + `GridPathSum` ⇒ `FineOneBox T`.
* `not_pathSumBelow_single`: on `(ZMod M)^4`, `M ≥ 2`, the path bound at the hand-over rate (`d = 7`,
  `ρ = (√2 − 1)^3`, `7ρ ≥ 0.49`) **cannot** give the one-box sum for a one-site box: the two neighbours on two axes
  alone contribute `2·7ρ/(1 − 7ρ) > 1.9`. So the grid needs a box of more than one site; `GridPathSum` is not vacuous
  to ask and not automatic.

**What stays open.** `GridPathSum 7 D₀ nmax λ γ` (named; **open**, the remaining grid lemma): for every coarse volume
`j`, some box `Λ₀ ⊆ (ZMod (coarseSide j))^4` with `1 ≤ |Λ₀| ≤ n_max`, diameter `≤ D₀`, and
`Σ_{u ∉ Λ₀} (Σ_{v ∈ Λ₀} (7ρ)^{d(u,v)}/(1 − 7ρ)) e^{λ·reach(u)} ≤ γ |Λ₀|`, `ρ = (√2 − 1)^3`. Reading: true for a cube of
side `L` large with `λ ≈ 1/L`, since the left side grows like the surface `L^3` and the right like `L^4` **[reading]**;
the shell counts on the torus are not formalised. And `FineStructureByPaths` itself (**open**).
-/

open Finset ProofPhase ProofPhase.Unified ProofPhase.OneBox ProofPhase.V3 OneScale.LinkDist AreaLaw.Concrete OneScale

noncomputable section

namespace V9YM

/-- The hand-over rate per box. -/
abbrev ρ₀ : ℝ := (√2 - 1) ^ 3

/-- **The identification (named; open).** `FineOneBox`'s structural part, for every admissible box, with the one-box
sum replaced by influence by paths of the slabs `Kh` (`d` continuations). -/
def FineStructureByPaths (T : Tuning) (N : ℕ) [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod N) (Xf i)] (Kh : ∀ i, Xf i → Xf i → ℝ) (d : ℕ) (D₀ : ℝ) (nmax : ℕ) : Prop :=
  ∃ (cell : ∀ k j, LatticeLink 4 (T.side k j) → LatticeLink 4 (coarseSide j)) (c₀ c₁ : ℝ),
    CellGeometry T cell c₀ c₁ ∧ ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ j, ∀ Λ₀ : Finset (FinLatticeSites 4 (coarseSide j)),
      1 ≤ Λ₀.card → Λ₀.card ≤ nmax → (∀ u ∈ Λ₀, ∀ u' ∈ Λ₀, (siteDist u u' : ℝ) ≤ D₀) →
      ∃ (κ : FinLatticeSites 4 (coarseSide j) → ℝ)
        (P : BlockSpec ((T.ym k j).map (cellLift (cell k j) (1 : SU2))) (FinLatticeSites 4 (coarseSide j))),
        (∀ t, P.block t = boxBlock Λ₀ t) ∧
        (∀ t, SpecCovariant (liftAct (cell k j) (gaugeAct (T.side k j))) (P.spec t)) ∧
        (∀ t z, z ∉ P.block t →
          IsInfluenceBoundOn (ActAdm (liftAct (cell k j) (gaugeAct (T.side k j))) (P.block t)) (P.block t)
            (P.spec t) z (κ (z.site - t))) ∧
        InfluenceByPaths N Kh κ (fun u v => siteDist u v) Λ₀ d

/-- **The remaining grid lemma (named; open).** In every coarse volume, a box of bounded size and diameter whose
path sum at the hand-over rate is below `γ|Λ₀|`. -/
def GridPathSum (d : ℕ) (D₀ : ℝ) (nmax : ℕ) (lam γ : ℝ) : Prop :=
  ∀ j, ∃ Λ₀ : Finset (FinLatticeSites 4 (coarseSide j)), 1 ≤ Λ₀.card ∧ Λ₀.card ≤ nmax ∧
    (∀ u ∈ Λ₀, ∀ u' ∈ Λ₀, (siteDist u u' : ℝ) ≤ D₀) ∧
    PathSumBelow (fun u v => siteDist u v) (boxReach Λ₀) Λ₀ d ρ₀ lam γ

/-- **`HandoverSide` + the identification + the grid lemma ⇒ D6's `FineOneBox`** (`d = 7`, the non-backtracking count
of `Z^4`). -/
theorem fineOneBox_of_paths (T : Tuning) {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod N) (Xf i)] {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y)
    (hs : ∀ i, CentreSym N (Kh i)) (h : HandoverSide N Kh) {D₀ : ℝ} {nmax : ℕ}
    (hF : FineStructureByPaths T N Kh 7 D₀ nmax) {lam γ : ℝ} (hlam : 0 < lam) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hG : GridPathSum 7 D₀ nmax lam γ) : FineOneBox T := by
  obtain ⟨cell, c₀, c₁, hcell, k₀, hk⟩ := hF
  refine ⟨cell, c₀, c₁, hcell, lam, γ, D₀, nmax, hlam, hγ0, hγ1, k₀, fun k hk₀ j => ?_⟩
  obtain ⟨Λ₀, h1, hn, hD, hsum⟩ := hG j
  obtain ⟨κ, P, hb, hcov, hinf, hI⟩ := hk k hk₀ j Λ₀ h1 hn hD
  exact ⟨Λ₀, κ, P, h1, hn, hD, hb, hcov, hinf, oneBoxSum_of_handoverSide hK hs h (by norm_num) hI hsum⟩

/-! ## A one-site box cannot work on the grid -/

theorem rho_ge : (0.07 : ℝ) ≤ ρ₀ := by
  have hs : 1.4142 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have : (0.4142 : ℝ) ≤ √2 - 1 := by linarith
  calc (0.07 : ℝ) ≤ 0.4142 ^ 3 := by norm_num
    _ ≤ (√2 - 1) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3

section Single

variable {M : ℕ} [NeZero M]

theorem cyc_one_eq (hM : 2 ≤ M) : cyc (1 : ZMod M) = 1 := by
  have hv : (1 : ZMod M).val = 1 := by
    have : Fact (1 < M) := ⟨by omega⟩
    exact ZMod.val_one M
  exact le_antisymm cyc_one_le (le_cyc (by omega) (by omega))

theorem siteDist_single (hM : 2 ≤ M) (i : Fin 4) :
    siteDist (Pi.single i (1 : ZMod M) : FinLatticeSites 4 M) 0 = 1 := by
  apply le_antisymm
  · apply siteDist_le; intro k
    by_cases hk : k = i
    · subst hk; simpa using (cyc_one_le (N := M))
    · simp [hk, cyc_zero]
  · have := cyc_le_siteDist (Pi.single i (1 : ZMod M) : FinLatticeSites 4 M) 0 i
    simpa [cyc_one_eq hM] using this

/-- **No one-site box on the grid.** At the hand-over rate with `d = 7`, the path sum of a one-site box exceeds
`γ|Λ₀|` for every `γ < 1` and every `λ ≥ 0`, in every volume with `M ≥ 2`. -/
theorem not_pathSumBelow_single (hM : 2 ≤ M) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : γ < 1) :
    ¬ PathSumBelow (fun u v : FinLatticeSites 4 M => siteDist u v) (boxReach {0}) {0} 7 ρ₀ lam γ := by
  intro hP
  unfold PathSumBelow at hP
  rw [card_singleton, Nat.cast_one, mul_one] at hP
  set x : ℝ := (7 : ℕ) * ρ₀ with hx
  have hx0 : 0.49 ≤ x := by rw [hx]; push_cast; linarith [rho_ge]
  have hx1 : x < 1 := by rw [hx]; exact d_mul_rho_lt_one (by norm_num)
  set e₀ : FinLatticeSites 4 M := Pi.single 0 1
  set e₁ : FinLatticeSites 4 M := Pi.single 1 1
  have hne0 : e₀ ≠ 0 := fun h => by
    have := siteDist_single hM 0; rw [show (Pi.single 0 1 : FinLatticeSites 4 M) = 0 from h, siteDist_self] at this
    exact absurd this (by norm_num)
  have hne1 : e₁ ≠ 0 := fun h => by
    have := siteDist_single hM 1; rw [show (Pi.single 1 1 : FinLatticeSites 4 M) = 0 from h, siteDist_self] at this
    exact absurd this (by norm_num)
  have hne : e₀ ≠ e₁ := fun h => by
    have h10 : (1 : ZMod M) = 0 := by simpa [e₀, e₁] using congrFun h 0
    have h1 := cyc_one_eq hM; rw [h10, cyc_zero] at h1; exact absurd h1 (by norm_num)
  set f : FinLatticeSites 4 M → ℝ := fun u =>
    (∑ v ∈ ({0} : Finset (FinLatticeSites 4 M)), tail ((7 : ℕ) * ρ₀) (siteDist u v)) * Real.exp (lam * boxReach {0} u)
  have hf0 : ∀ u, 0 ≤ f u := fun u =>
    mul_nonneg (sum_nonneg fun v _ => tail_nonneg (by positivity) hx1 _) (Real.exp_pos _).le
  have hfe : ∀ i : Fin 4, tail x 1 ≤ f (Pi.single i 1) := by
    intro i
    simp only [f, sum_singleton, siteDist_single hM i, ← hx]
    have : 0 ≤ lam * boxReach {0} (Pi.single i 1 : FinLatticeSites 4 M) :=
      mul_nonneg hlam (by unfold boxReach; positivity)
    have := Real.one_le_exp this
    have ht := tail_nonneg (by linarith) hx1 1
    nlinarith
  have hsub : ({e₀, e₁} : Finset (FinLatticeSites 4 M)) ⊆ univ.filter (fun u => u ∉ ({0} : Finset _)) := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rcases hu with rfl | rfl
    · exact hne0
    · exact hne1
  have hpair : f e₀ + f e₁ ≤ ∑ u ∈ univ.filter (fun u => u ∉ ({0} : Finset _)), f u := by
    rw [← sum_pair hne]; exact sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hf0 u)
  have h2 : 2 * tail x 1 ≤ γ := by linarith [hfe 0, hfe 1]
  have : 1 < 2 * tail x 1 := by
    unfold tail; rw [pow_one, mul_div_assoc', lt_div_iff₀ (by linarith)]; linarith
  linarith

end Single

end V9YM
