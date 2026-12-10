/-
GUID v8 / D6 claim 0.9 under test (2026-12-10, council round 6). Released under Apache 2.0.

Claim discipline. Everything here is [Lean], standalone (imports only Mathlib), and about real sequences only. It says
nothing about the Riemann zeta function, the Yang-Mills measure, or any implication between GRH and O1.
`TransportStep` and `DecayStep` are verbatim copies [copy] from `docs/mass-gap/formal/ProofPhase/Unified/GRHToO1.lean`
(lines 454 and 457); `o1_ticks_kill_margin` / `uniform_margin_excludes_o1` of that file are the originals of X.11.

What it shows:
* §1 (quantitative X.11). A uniform product margin `m ≤ ∏_{n<N}(1 - c_n²)` for all `N` makes every factor positive
  (so `|c_n| < 1` is automatic) and bounds `Σ c_n² ≤ log(1/m)`, hence at most `log(1/m)/θ²` ticks have `|c_n| ≥ θ`.
* §2 (the two halves of row 0.9 use different predicates). Per-tick `TransportStep` and `DecayStep` are jointly
  satisfiable (the band of X.14 is non-empty): `f ≡ 1/(2μ)`. Whereas the product margin and `DecayStep` on the factors
  `1 - c_n²` exclude each other for `μ ≥ 1` (`no_margin_under_decay`), and for `μ < 1` they do not
  (`decay_allows_margin_below_one`).
-/
import Mathlib

open Finset Real

namespace D6Claim09

/-- [copy] The multiplicative transport of a margin: one positive lower bound on every per-tick factor. -/
def TransportStep (f : ℕ → ℝ) : Prop := ∃ q : ℝ, 0 < q ∧ ∀ n, q ≤ f n

/-- [copy] O1 in factor form: one upper bound `ρ < 1/μ` on every per-tick factor. -/
def DecayStep (f : ℕ → ℝ) (μ : ℝ) : Prop := ∃ ρ : ℝ, ρ * μ < 1 ∧ ∀ n, f n ≤ ρ

/-! ## 1. Quantitative X.11 -/

/-- A uniform product margin makes every factor `1 - c_n²` positive; in particular `|c_n| < 1` needs no separate hypothesis. -/
theorem factor_pos {c : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (hmar : ∀ N, m ≤ ∏ n ∈ range N, (1 - c n ^ 2)) :
    ∀ n, 0 < 1 - c n ^ 2 := by
  have hP : ∀ N, 0 < ∏ n ∈ range N, (1 - c n ^ 2) := fun N => lt_of_lt_of_le hm (hmar N)
  intro n
  have h1 := hP n
  have h2 := hP (n + 1)
  rw [prod_range_succ] at h2
  exact pos_of_mul_pos_right h2 h1.le

/-- **The carried margin bounds the energy**: `Σ_{n<N} c_n² ≤ log (1/m)`. -/
theorem sum_sq_le_log {c : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (hmar : ∀ N, m ≤ ∏ n ∈ range N, (1 - c n ^ 2)) (N : ℕ) :
    ∑ n ∈ range N, c n ^ 2 ≤ Real.log (1 / m) := by
  have hf := factor_pos hm hmar
  have hprod : ∏ n ∈ range N, (1 - c n ^ 2) ≤ Real.exp (-∑ n ∈ range N, c n ^ 2) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun n _ => (hf n).le) (fun n _ => ?_)
    have := Real.add_one_le_exp (-(c n ^ 2))
    linarith
  have h1 : m ≤ Real.exp (-∑ n ∈ range N, c n ^ 2) := (hmar N).trans hprod
  have h2 : Real.log m ≤ -∑ n ∈ range N, c n ^ 2 := by
    calc Real.log m ≤ Real.log (Real.exp (-∑ n ∈ range N, c n ^ 2)) := Real.log_le_log hm h1
      _ = -∑ n ∈ range N, c n ^ 2 := Real.log_exp _
  rw [one_div, Real.log_inv]
  linarith

/-- **At most `log(1/m)/θ²` ticks are at least `θ` from the lossless point**, uniformly in `N`:
`#{n < N : θ ≤ |c_n|} · θ² ≤ log(1/m)`. -/
theorem count_bound {c : ℕ → ℝ} {θ m : ℝ} (hθ : 0 < θ) (hm : 0 < m)
    (hmar : ∀ N, m ≤ ∏ n ∈ range N, (1 - c n ^ 2)) (N : ℕ) :
    ((range N).filter (fun n => θ ≤ |c n|)).card * θ ^ 2 ≤ Real.log (1 / m) := by
  refine le_trans ?_ (sum_sq_le_log hm hmar N)
  calc ((range N).filter (fun n => θ ≤ |c n|)).card * θ ^ 2
      = ∑ _n ∈ (range N).filter (fun n => θ ≤ |c n|), θ ^ 2 := by simp
    _ ≤ ∑ n ∈ (range N).filter (fun n => θ ≤ |c n|), c n ^ 2 := by
        refine sum_le_sum (fun n hn => ?_)
        have h := (mem_filter.mp hn).2
        calc θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
          _ ≤ |c n| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_pos hθ]; exact h) 2
          _ = c n ^ 2 := sq_abs _
    _ ≤ ∑ n ∈ range N, c n ^ 2 := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)

/-! ## 2. The two halves of row 0.9 use different predicates -/

/-- **Per-tick transport and O1 in factor form are jointly satisfiable** (the band of X.14 is non-empty):
the constant sequence `1/(2μ)`. -/
theorem transport_and_decay_compatible {μ : ℝ} (hμ : 0 < μ) :
    TransportStep (fun _ => 1 / (2 * μ)) ∧ DecayStep (fun _ => 1 / (2 * μ)) μ := by
  have h2 : 0 < 2 * μ := by positivity
  refine ⟨⟨1 / (2 * μ), by positivity, fun _ => le_rfl⟩, ⟨1 / (2 * μ), ?_, fun _ => le_rfl⟩⟩
  rw [div_mul_eq_mul_div, one_mul, div_lt_one h2]
  linarith

/-- **Under the factor form of O1 (`μ ≥ 1`), no uniform product margin**: if `f n = 1 - c_n²` satisfies `DecayStep`
then the product margin fails (the product is at most `ρ^N → 0`). -/
theorem no_margin_under_decay {c : ℕ → ℝ} {μ m : ℝ} (hμ : 1 ≤ μ) (hm : 0 < m)
    (hdec : DecayStep (fun n => 1 - c n ^ 2) μ) : ¬ ∀ N, m ≤ ∏ n ∈ range N, (1 - c n ^ 2) := by
  intro hmar
  obtain ⟨ρ, hρμ, hρ⟩ := hdec
  have hf := factor_pos hm hmar
  have hρ0 : 0 ≤ ρ := (hf 0).le.trans (hρ 0)
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hm hρ1
  have hle : ∏ n ∈ range N, (1 - c n ^ 2) ≤ ρ ^ N := by
    calc ∏ n ∈ range N, (1 - c n ^ 2) ≤ ∏ _n ∈ range N, ρ :=
          Finset.prod_le_prod₀ (fun n _ => (hf n).le) (fun n _ => hρ n)
      _ = ρ ^ N := by simp
  linarith [hmar N]

/-- **For `μ < 1` the factor form of O1 does not exclude a product margin**: `f ≡ 1` (`c ≡ 0`) satisfies `DecayStep`
(`ρ = 1`, `ρμ = μ < 1`) and carries margin `1`. So the exclusion of row 0.9 needs `μ ≥ 1` (in Yang-Mills `μ = 1 + √2`). -/
theorem decay_allows_margin_below_one {μ : ℝ} (hμ : μ < 1) :
    DecayStep (fun n => 1 - (fun _ : ℕ => (0 : ℝ)) n ^ 2) μ ∧
      ∀ N, (1 : ℝ) ≤ ∏ n ∈ range N, (1 - (fun _ : ℕ => (0 : ℝ)) n ^ 2) := by
  refine ⟨⟨1, by linarith, fun n => by simp⟩, fun N => by simp⟩

end D6Claim09

#print axioms D6Claim09.factor_pos
#print axioms D6Claim09.sum_sq_le_log
#print axioms D6Claim09.count_bound
#print axioms D6Claim09.transport_and_decay_compatible
#print axioms D6Claim09.no_margin_under_decay
#print axioms D6Claim09.decay_allows_margin_below_one
