/-
GUID v9 / P vs NP, step 5b: the self-contained open statement implies the cutting-planes lower bound for random 3-CNF.
-/
import V9PNP.Protocol
import V9PNP.OpenStatement

/-!
# From `RandomThreeCNFTriangleHard` to cutting planes

`cnfOf φ` reads an indexed 3-CNF as a D6 `CNF`. A D6 triangle-dag for `cnfOf φ` is a self-contained `TriangleDag φ s` with the
same nodes (`toOpen`), so self-contained hardness is D6 hardness (`triangleHard_of_open`), hence a cutting-planes lower bound
(`cp_lower_of_open`), and the conjecture gives: with probability tending to `1`, a random 3-CNF with `Δ n` clauses is
unsatisfiable and every cutting-planes refutation of it has at least `2^{n^ε}` lines (`randomCP_of_N2`).
-/

namespace V9PNP.Bridge

open Finset Filter Topology ProofPhase.Proof ProofPhase.Proof.Edge ProofPhase.Proof.Lifting V9PNP.Protocol V9PNP.N2Open

variable {m n : ℕ}

/-- Clause `j` of `φ` as a D6 clause. -/
def clauseOf (φ : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) : Clause (Fin n) := univ.image (φ j)

/-- `φ` as a D6 CNF. -/
def cnfOf (φ : Fin m → Fin 3 → Fin n × Bool) : CNF (Fin n) := univ.image (clauseOf φ)

theorem falsifies_clauseOf {φ : Fin m → Fin 3 → Fin n × Bool} {z : Fin n → Bool} {j : Fin m} :
    Falsifies z (clauseOf φ j) ↔ FalsifiesClause φ z j := by
  simp [Falsifies, clauseOf, FalsifiesClause]

/-- A D6 triangle-dag for `cnfOf φ` is a self-contained triangle-dag for `φ`, with the same nodes. -/
def toOpen {φ : Fin m → Fin 3 → Fin n × Bool} {s : Fin n → Bool}
    (pr : DagProtocol (cnfOf φ) (Protocol.IsTriangle s)) : TriangleDag φ s where
  Node := pr.Node
  nodes := pr.nodes
  R := pr.R
  tri := fun v hv => pr.cls v hv
  root := pr.root
  root_mem := pr.root_mem
  root_univ := pr.root_univ
  rank := pr.rank
  step := fun v hv => (pr.step v hv).imp
    (fun ⟨C, hC, h⟩ => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hC
      exact ⟨j, fun z hz => falsifies_clauseOf.1 (h z hz)⟩) id

/-- Self-contained hardness is D6 hardness. -/
theorem triangleHard_of_open {φ : Fin m → Fin 3 → Fin n × Bool} {s : Fin n → Bool} {S : ℝ}
    (h : N2Open.TriangleHard φ s S) (pr : DagProtocol (cnfOf φ) (Protocol.IsTriangle s)) : S ≤ pr.size :=
  h (toOpen pr)

/-- **Self-contained hardness is a cutting-planes lower bound.** -/
theorem cp_lower_of_open {φ : Fin m → Fin 3 → Fin n × Bool} {s : Fin n → Bool} {S : ℝ}
    (h : N2Open.TriangleHard φ s S) {P : Finset (CPLine (Fin n))} (hP : CPRefutes (cnfOf φ) P) : S ≤ P.card := by
  obtain ⟨pr, hpr⟩ := cp_to_triangleDag s hP
  exact (triangleHard_of_open h pr).trans (by exact_mod_cast hpr)

/-- The event: `φ` is unsatisfiable and every cutting-planes refutation has at least `2^{n^ε}` lines. -/
def CPHard (ε : ℝ) (φ : Fin m → Fin 3 → Fin n × Bool) : Prop :=
  Unsat φ ∧ ∀ P : Finset (CPLine (Fin n)), CPRefutes (cnfOf φ) P → (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ P.card

theorem frac_mono {p q : (Fin m → Fin 3 → Fin n × Bool) → Prop} (hpq : ∀ φ, p φ → q φ) : frac m n p ≤ frac m n q := by
  classical
  unfold frac
  gcongr
  exact hpq _

theorem frac_le_one (q : (Fin m → Fin 3 → Fin n × Bool) → Prop) : frac m n q ≤ 1 := by
  classical
  unfold frac
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_univ _

/-- **The conjecture gives exponential cutting-planes lower bounds for random 3-CNF, with high probability.** -/
theorem randomCP_of_N2 (h : RandomThreeCNFTriangleHard) :
    ∃ Δ : ℕ, ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun n : ℕ => frac (Δ * n) n (CPHard ε)) atTop (𝓝 1) := by
  obtain ⟨Δ, ε, hε, ht⟩ := h
  refine ⟨Δ, ε, hε, tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds (fun n => frac_mono ?_)
    (fun n => frac_le_one _)⟩
  rintro φ ⟨hu, s, hs⟩
  exact ⟨hu, fun P hP => cp_lower_of_open hs hP⟩

end V9PNP.Bridge
