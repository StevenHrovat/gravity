/-
GUID v9 / P vs NP: the open step N2 as one self-contained statement (Mathlib only), in the style of
google-deepmind/formal-conjectures. Local draft; not proposed anywhere.
-/
import Mathlib

/-!
# Random 3-CNFs are hard for triangle-dags (N2)

A 3-CNF with `m` clauses on `n` variables is a map `φ : Fin m → Fin 3 → Fin n × Bool` (clause `j`, position `k`: variable and
sign; repetitions allowed, as in the standard random model). The *search problem* of `φ`: given `z : Fin n → Bool`, output a
clause index `j` that `z` falsifies. Fix a split `s : Fin n → Bool` (Alice: `s v = true`). A *triangle* is a set
`{z | a z < b z}` with `a` reading only Alice's bits and `b` only Bob's. A *triangle-dag* solving the search problem: finitely
many nodes with triangles, the root's triangle is everything, each node is a leaf labelled with a clause falsified on its whole
triangle, or is covered by the triangles of at most two children of smaller rank.

**Conjecture (N2).** There are `Δ : ℕ` and `ε > 0` such that, for `φ` uniform among 3-CNFs with `Δ n` clauses on `n`
variables, the probability that `φ` is unsatisfiable and that some split forces every triangle-dag to have at least
`2^{n^ε}` nodes tends to `1`.

Why it matters: a cutting-planes refutation with `S` lines is a triangle-dag with at most `S` nodes under every split
(Hrubeš-Pudlák 2017; Garg-Goeoes-Kamath-Sokolov 2018; machine-checked for D6's cutting planes in `V9PNP/Protocol.lean`,
`cp_to_triangleDag`), so the conjecture gives `2^{n^ε}` cutting-planes lower bounds for random 3-CNF. Known: true for random
`Θ(log n)`-CNF (Hrubeš-Pudlák 2017, Fleming-Pankratov-Pitassi-Robere 2017; Sokolov 2024: `2^{Ω(n)}`); open for width 3.
-/

namespace V9PNP.N2Open

open Filter Topology

/-- Assignment `z` falsifies clause `j` of `φ`. -/
def FalsifiesClause {m n : ℕ} (φ : Fin m → Fin 3 → Fin n × Bool) (z : Fin n → Bool) (j : Fin m) : Prop :=
  ∀ k, z (φ j k).1 ≠ (φ j k).2

/-- `φ` is unsatisfiable: every assignment falsifies some clause. -/
def Unsat {m n : ℕ} (φ : Fin m → Fin 3 → Fin n × Bool) : Prop := ∀ z, ∃ j, FalsifiesClause φ z j

/-- A triangle for the split `s`. -/
def IsTriangle {n : ℕ} (s : Fin n → Bool) (T : Set (Fin n → Bool)) : Prop :=
  ∃ a b : (Fin n → Bool) → ℚ,
    (∀ z z', (∀ v, s v = true → z v = z' v) → a z = a z') ∧
    (∀ z z', (∀ v, s v = false → z v = z' v) → b z = b z') ∧ T = {z | a z < b z}

/-- A triangle-dag solving the search problem of `φ` under the split `s`. -/
structure TriangleDag {m n : ℕ} (φ : Fin m → Fin 3 → Fin n × Bool) (s : Fin n → Bool) where
  Node : Type
  nodes : Finset Node
  R : Node → Set (Fin n → Bool)
  tri : ∀ v ∈ nodes, IsTriangle s (R v)
  root : Node
  root_mem : root ∈ nodes
  root_univ : R root = Set.univ
  rank : Node → ℕ
  step : ∀ v ∈ nodes, (∃ j, ∀ z ∈ R v, FalsifiesClause φ z j) ∨
    ∃ u ∈ nodes, ∃ w ∈ nodes, rank u < rank v ∧ rank w < rank v ∧ R v ⊆ R u ∪ R w

/-- Every triangle-dag for `φ` under `s` has at least `S` nodes. -/
def TriangleHard {m n : ℕ} (φ : Fin m → Fin 3 → Fin n × Bool) (s : Fin n → Bool) (S : ℝ) : Prop :=
  ∀ D : TriangleDag φ s, S ≤ D.nodes.card

open Classical in
/-- The fraction of 3-CNFs with `m` clauses on `n` variables that satisfy `p`. -/
noncomputable def frac (m n : ℕ) (p : (Fin m → Fin 3 → Fin n × Bool) → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ)

/-- **N2, as one statement.** Open. -/
def RandomThreeCNFTriangleHard : Prop :=
  ∃ Δ : ℕ, ∃ ε : ℝ, 0 < ε ∧
    Tendsto (fun n : ℕ => frac (Δ * n) n fun φ =>
      Unsat φ ∧ ∃ s : Fin n → Bool, TriangleHard φ s ((2 : ℝ) ^ ((n : ℝ) ^ ε))) atTop (𝓝 1)

end V9PNP.N2Open
