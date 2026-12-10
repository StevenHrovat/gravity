/-
GUID v9 / P vs NP, step 6: the reductio (D6's method). Assume not-N2 and push consequences link by link.
-/
import V9PNP.Bridge

/-!
# Reductio: what follows from "random 3-CNFs have short cutting-planes refutations"

D6's method: assume the negation of the open step, derive consequences one machine-checked link at a time, and stop at a
statement known false (a contradiction) or at the simplest statement provably equivalent to the open step.

Per instance `φ` and size `S`:
* `link0`  `ShortCP φ S` (a CP refutation with fewer than `S` lines) is exactly the failure of the size bound.
* `link1`  `ShortCP φ S → Unsat φ`  (soundness, through the protocol).
* `link2`  `ShortCP φ S → SmallTriDag φ S`: under *every* split there is a triangle-dag with fewer than `S` nodes.
* `link3`  `SmallTriDag φ S → ∀ s, ¬ TriangleHard φ s S`.

For the card and the random statement:
* `crossingCost_iff_size`, `n2_iff_size`: the card's `CrossingCost` (θ = 1/2) is *exactly* a size bound `2^b ≤ |P|`.
* `cpHard_iff`: the random event is `Unsat ∧ ¬ ShortCP`.
* `RandomCPHard` (N2 for cutting planes, random form); `notRandomCP_imp_notTri`: ¬N2(CP) → ¬N2(triangle-dags).

Where the chain stops: see `paper.md`, section 10. No link reaches a statement known false; the triangle-dag statement
is the end, and it is a sufficient condition for N2(CP), not known to be equivalent (semantic vs syntactic CP).
-/

noncomputable section

namespace V9PNP.Reductio

open Finset Filter Topology ProofPhase.Proof ProofPhase.Proof.Edge ProofPhase.Proof.Lifting ProofPhase.Unified
open V9PNP.Protocol V9PNP.N2Open V9PNP.Bridge

/-! ## The card's open step is exactly a size bound -/

theorem size_of_crossingCost {Line : Type*} {R : Finset Line → Prop} {b : ℕ} (h : CrossingCost R (1 / 2) b) :
    ∀ P, R P → 2 ^ b ≤ P.card := by
  intro P hP
  obtain ⟨Q, h0, hstep, hne⟩ := h P hP
  have key : ∀ i ≤ b, (2 : ℝ) ^ i * (Q i).card ≤ (Q 0).card := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := hstep i (by omega)
      have h2 := ih (by omega)
      calc (2 : ℝ) ^ (i + 1) * (Q (i + 1)).card ≤ (2 : ℝ) ^ (i + 1) * ((1 - 1 / 2) * (Q i).card) := by gcongr
        _ = (2 : ℝ) ^ i * (Q i).card := by ring
        _ ≤ _ := h2
  have hb : (1 : ℝ) ≤ (Q b).card := by exact_mod_cast hne.card_pos
  have : (2 : ℝ) ^ b ≤ P.card :=
    calc (2 : ℝ) ^ b ≤ (2 : ℝ) ^ b * (Q b).card := le_mul_of_one_le_right (by positivity) hb
      _ ≤ (Q 0).card := key b le_rfl
      _ ≤ P.card := by exact_mod_cast card_le_card h0
  exact_mod_cast this

/-- **`CrossingCost` with `θ = 1/2` is exactly the size bound `2^b ≤ |P|`.** -/
theorem crossingCost_iff_size {Line : Type*} {R : Finset Line → Prop} {b : ℕ} :
    CrossingCost R (1 / 2) b ↔ ∀ P, R P → 2 ^ b ≤ P.card :=
  ⟨size_of_crossingCost, crossingCost_of_size⟩

/-- **The card's N2 (θ = 1/2) is exactly: every CP refutation of `F n` has at least `2^{b n}` lines.** -/
theorem n2_iff_size {F : ∀ n, CNF (Fin n)} {b : ℕ → ℕ} :
    V9PNP.Card.N2 F (1 / 2) b ↔ ∀ n, ∀ P, CPRefutes (F n) P → 2 ^ b n ≤ P.card :=
  forall_congr' fun _ => crossingCost_iff_size

/-! ## The chain for one instance -/

variable {m n : ℕ}

/-- **¬N2 at one instance**: a cutting-planes refutation of `φ` with fewer than `S` lines. -/
def ShortCP (φ : Fin m → Fin 3 → Fin n × Bool) (S : ℝ) : Prop :=
  ∃ P : Finset (CPLine (Fin n)), CPRefutes (cnfOf φ) P ∧ (P.card : ℝ) < S

/-- Under every split, a triangle-dag for `φ` with fewer than `S` nodes. -/
def SmallTriDag (φ : Fin m → Fin 3 → Fin n × Bool) (S : ℝ) : Prop :=
  ∀ s : Fin n → Bool, ∃ D : TriangleDag φ s, (D.nodes.card : ℝ) < S

theorem link0 {φ : Fin m → Fin 3 → Fin n × Bool} {S : ℝ} :
    ShortCP φ S ↔ ¬ ∀ P : Finset (CPLine (Fin n)), CPRefutes (cnfOf φ) P → S ≤ P.card := by
  unfold ShortCP; simp only [not_forall, not_le, exists_prop]

theorem link1 {φ : Fin m → Fin 3 → Fin n × Bool} {S : ℝ} (h : ShortCP φ S) : Unsat φ := by
  obtain ⟨P, hP, -⟩ := h
  intro z
  obtain ⟨C, hC, hz⟩ := (cpProtocol (fun _ => true) hP).solves z
  obtain ⟨j, -, rfl⟩ := mem_image.1 hC
  exact ⟨j, falsifies_clauseOf.1 hz⟩

theorem link2 {φ : Fin m → Fin 3 → Fin n × Bool} {S : ℝ} (h : ShortCP φ S) : SmallTriDag φ S := by
  obtain ⟨P, hP, hS⟩ := h
  intro s
  obtain ⟨pr, hpr⟩ := cp_to_triangleDag s hP
  exact ⟨toOpen pr, lt_of_le_of_lt (by exact_mod_cast hpr) hS⟩

theorem link3 {φ : Fin m → Fin 3 → Fin n × Bool} {S : ℝ} (h : SmallTriDag φ S) (s : Fin n → Bool) :
    ¬ N2Open.TriangleHard φ s S := by
  obtain ⟨D, hD⟩ := h s
  exact fun hh => (hh D).not_gt hD

/-! ## The random level -/

/-- The random event of N2 for cutting planes is "unsatisfiable and no short refutation". -/
theorem cpHard_iff {ε : ℝ} {φ : Fin m → Fin 3 → Fin n × Bool} :
    CPHard ε φ ↔ Unsat φ ∧ ¬ ShortCP φ ((2 : ℝ) ^ ((n : ℝ) ^ ε)) := by
  unfold CPHard; rw [link0, not_not]

theorem frac_congr {p q : (Fin m → Fin 3 → Fin n × Bool) → Prop} (h : ∀ φ, p φ ↔ q φ) : frac m n p = frac m n q := by
  have : p = q := funext fun φ => propext (h φ)
  subst this; rfl

/-- **N2 for cutting planes, random form**: for some density `Δ` and `ε > 0`, w.h.p. a random 3-CNF with `Δ n` clauses is
unsatisfiable and every CP refutation of it has at least `2^{n^ε}` lines. -/
def RandomCPHard : Prop :=
  ∃ Δ : ℕ, ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun n : ℕ => frac (Δ * n) n (CPHard ε)) atTop (𝓝 1)

/-- The triangle-dag statement implies the CP statement (`randomCP_of_N2`). -/
theorem randomCP_of_tri : RandomThreeCNFTriangleHard → RandomCPHard := randomCP_of_N2

/-- **The reductio's last proved link**: ¬N2(CP) gives ¬N2(triangle-dags). -/
theorem notRandomCP_imp_notTri (h : ¬ RandomCPHard) : ¬ RandomThreeCNFTriangleHard :=
  fun ht => h (randomCP_of_tri ht)

/-- ¬N2(CP), unfolded: for every density and every `ε > 0`, the share of random 3-CNFs that are unsatisfiable without a
CP refutation of fewer than `2^{n^ε}` lines does not tend to `1`. -/
theorem notRandomCP_iff : ¬ RandomCPHard ↔ ∀ Δ : ℕ, ∀ ε : ℝ, 0 < ε →
    ¬ Tendsto (fun n : ℕ => frac (Δ * n) n fun φ => Unsat φ ∧ ¬ ShortCP φ ((2 : ℝ) ^ ((n : ℝ) ^ ε))) atTop (𝓝 1) := by
  unfold RandomCPHard
  simp only [not_exists, not_and]
  refine forall_congr' fun Δ => forall_congr' fun ε => imp_congr_right fun _ => ?_
  rw [show (fun n : ℕ => frac (Δ * n) n (CPHard ε)) = _ from funext fun n => frac_congr fun φ => cpHard_iff]

end V9PNP.Reductio
