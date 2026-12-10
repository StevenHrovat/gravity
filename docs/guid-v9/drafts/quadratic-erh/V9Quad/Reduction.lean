/-
Verbatim copy (statements and proofs) of the definitions and the reduction from the pinned V9GRH project
(`/workspace/guid-v9/grh`, Lean v4.34.0, Mathlib v4.34.0): `V9GRH/Statements.lean` (`IsDedekindZeta`,
`ExtendedRiemannHypothesis`, `DirichletLZerosOnLine`) and `V9GRH/Relations.lean` (`isPreconnected_compl_one`,
`isDedekindZeta_unique`, `DirichletFactorization`, `erh_of_factorization`). Copied because the V9GRH project is pinned to
an older Mathlib that lacks the quadratic-field files; the text is unchanged so that it re-checks on Mathlib master.
-/
import Mathlib

noncomputable section

open Complex

namespace V9GRH

/-- formal-conjectures `ERH.IsDedekindZeta`, word for word. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- formal-conjectures `ERH.ExtendedRiemannHypothesis`, word for word. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- Every zero of every Dirichlet `L`-function in the open strip is on the line (the external hypothesis `(H_D)`). -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem isPreconnected_compl_one : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected

theorem isDedekindZeta_unique {K : Type*} [Field K] [NumberField K] {Z₁ Z₂ : ℂ → ℂ}
    (h₁ : IsDedekindZeta K Z₁) (h₂ : IsDedekindZeta K Z₂) : Set.EqOn Z₁ Z₂ {1}ᶜ := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (h₁.1.analyticOnNhd isOpen_compl_singleton)
    (h₂.1.analyticOnNhd isOpen_compl_singleton) isPreconnected_compl_one (z₀ := 2) (by norm_num) ?_
  have : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [this] with s hs
  rw [h₁.2 s hs, h₂.2 s hs]

/-- **`ζ_K` is a finite product of Dirichlet `L`-functions on `Re s > 1`.** -/
def DirichletFactorization (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ (m : ℕ) (N : Fin m → ℕ) (hN : ∀ i, NeZero (N i)) (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K s = ∏ i, @DirichletCharacter.LFunction (N i) (hN i) (χ i) s

/-- **The reduction.** -/
theorem erh_of_factorization {K : Type*} [Field K] [NumberField K] (hD : DirichletLZerosOnLine)
    (hF : DirichletFactorization K) : ExtendedRiemannHypothesis K := by
  obtain ⟨m, N, hN, χ, hfac⟩ := hF
  intro Z hZ s h0 h1 hz
  have hP : IsDedekindZeta K (fun z => ∏ i, @DirichletCharacter.LFunction (N i) (hN i) (χ i) z) := by
    refine ⟨fun z hz' => ?_, fun z hz' => (hfac z hz').symm⟩
    refine (DifferentiableAt.fun_finsetProd fun i _ => ?_).differentiableWithinAt
    exact @DirichletCharacter.differentiableAt_LFunction (N i) (hN i) (χ i) z (.inl hz')
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  rw [isDedekindZeta_unique hZ hP hs1] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact @hD (N i) (hN i) (χ i) s h0 h1 hi

end V9GRH
