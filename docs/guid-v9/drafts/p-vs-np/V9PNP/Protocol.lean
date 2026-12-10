/-
GUID v9 / P vs NP, step 5: from cutting-planes refutations to dag-like protocols (the transfer D6 V.6 leaves unstated).
-/
import V9PNP.Card

/-!
# Cutting planes refutations are triangle-dags of at most the same size

**The protocol model** (Razborov 1995, Sokolov 2017, Hrubeš-Pudlák 2017, Garg-Goeoes-Kamath-Sokolov 2018; recalled from GGKS and
Kamath's slides). A split `s : α → Bool` gives Alice the variables with `s v = true` and Bob the rest. A *triangle* for `s` is
a set `{z | a z < b z}` where `a` reads only Alice's bits and `b` only Bob's. A *dag-like protocol* for the search problem of
a CNF `F` ("find a clause of `F` falsified by `z`") with nodes in a class `𝒞` is a finite set of nodes, each with a set `R v`
in `𝒞`: the root's set is everything, every node is a leaf (one clause of `F` falsified on all of `R v`) or is covered by
the sets of at most two children of smaller rank. Its size is its number of nodes. `DagProtocol.solves`: such a protocol
answers the search problem at every input.

**The transfer** (`cp_to_triangleDag`, **[Lean]**): for every split `s`, a cutting-planes refutation `P` of `F` (D6's
`CPRefutes`, lines with integer coefficients) gives a triangle-dag for the search problem of `F` with **at most `|P|` nodes**.
Nodes are the derivable lines of `P`; a node's set is where its line fails at the 0/1 point; children are the premises of a
shortest derivation. Every line's failure set is a triangle for every split (`failSet_isTriangle`).

**N2 as protocol hardness** (`N2Protocol`, `cp_lower_of_protocol`, `n2_of_n2Protocol`): a lower bound on
triangle-dags for the search problem, under any one split, is a lower bound on cutting-planes refutations, and so the card's
open step. The clean open statement is `V9PNP.N2Open.RandomThreeCNFTriangleHard` (`OpenStatement.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace V9PNP.Protocol

open Finset ProofPhase.Proof ProofPhase.Proof.Edge ProofPhase.Proof.Lifting ProofPhase.Unified

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## 1. Triangles and dag-like protocols -/

/-- `z` and `z'` agree on the side `b` of the split `s`. -/
def AgreeOn (s : α → Bool) (b : Bool) (z z' : α → Bool) : Prop := ∀ v, s v = b → z v = z' v

/-- **A triangle** for the split `s`: `{z | a z < b z}` with `a` reading only Alice's bits and `b` only Bob's. -/
def IsTriangle (s : α → Bool) (T : Set (α → Bool)) : Prop :=
  ∃ a b : (α → Bool) → ℚ, (∀ z z', AgreeOn s true z z' → a z = a z') ∧ (∀ z z', AgreeOn s false z z' → b z = b z') ∧
    T = {z | a z < b z}

/-- **A dag-like protocol** for the search problem of `F` with node sets in the class `𝒞`. -/
structure DagProtocol (F : CNF α) (𝒞 : Set (α → Bool) → Prop) where
  Node : Type
  nodes : Finset Node
  R : Node → Set (α → Bool)
  cls : ∀ v ∈ nodes, 𝒞 (R v)
  root : Node
  root_mem : root ∈ nodes
  root_univ : R root = Set.univ
  rank : Node → ℕ
  step : ∀ v ∈ nodes, (∃ C ∈ F, ∀ z ∈ R v, Falsifies z C) ∨
    ∃ u ∈ nodes, ∃ w ∈ nodes, rank u < rank v ∧ rank w < rank v ∧ R v ⊆ R u ∪ R w

/-- The size of a protocol: its number of nodes. -/
def DagProtocol.size {F : CNF α} {𝒞 : Set (α → Bool) → Prop} (pr : DagProtocol F 𝒞) : ℕ := pr.nodes.card

/-- **A protocol answers the search problem**: from every node containing `z`, walking to a child containing `z` ends at a
leaf whose clause `z` falsifies. -/
theorem DagProtocol.solves {F : CNF α} {𝒞 : Set (α → Bool) → Prop} (pr : DagProtocol F 𝒞) (z : α → Bool) :
    ∃ C ∈ F, Falsifies z C := by
  have key : ∀ n, ∀ v ∈ pr.nodes, pr.rank v ≤ n → z ∈ pr.R v → ∃ C ∈ F, Falsifies z C := by
    intro n
    induction n with
    | zero =>
      intro v hv hr hz
      rcases pr.step v hv with ⟨C, hC, h⟩ | ⟨u, _, w, _, hu, _, _⟩
      · exact ⟨C, hC, h z hz⟩
      · omega
    | succ n ih =>
      intro v hv hr hz
      rcases pr.step v hv with ⟨C, hC, h⟩ | ⟨u, hu, w, hw, hru, hrw, hcov⟩
      · exact ⟨C, hC, h z hz⟩
      · rcases hcov hz with h | h
        · exact ih u hu (by omega) h
        · exact ih w hw (by omega) h
  exact key _ pr.root pr.root_mem le_rfl (by rw [pr.root_univ]; trivial)

/-! ## 2. Lines at 0/1 points -/

/-- The 0/1 point of an assignment. -/
def bp (z : α → Bool) : α → ℚ := fun v => if z v then 1 else 0

/-- Where a line fails. -/
def failSet (L : CPLine α) : Set (α → Bool) := {z | ¬ HoldsAt (univ : Finset α) (bp z) L}

/-- **Every failure set is a triangle, for every split.** -/
theorem failSet_isTriangle (s : α → Bool) (L : CPLine α) : IsTriangle s (failSet L) := by
  refine ⟨fun z => ∑ i ∈ univ.filter (fun i => s i = true), (L.1 i : ℚ) * bp z i,
    fun z => (L.2 : ℚ) - ∑ i ∈ univ.filter (fun i => ¬ s i = true), (L.1 i : ℚ) * bp z i, ?_, ?_, ?_⟩
  · intro z z' h
    refine sum_congr rfl fun i hi => ?_
    rw [mem_filter] at hi; simp only [bp, h i hi.2]
  · intro z z' h
    simp only [sub_right_inj]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_filter] at hi
    have : s i = false := by simpa using hi.2
    simp only [bp, h i this]
  · ext z
    simp only [failSet, HoldsAt, Set.mem_setOf_eq, not_le]
    rw [← sum_filter_add_sum_filter_not univ (fun i => s i = true)]
    constructor <;> intro h <;> linarith

/-- The line `0 ≥ 1` fails everywhere. -/
theorem failSet_false : failSet ((fun _ => 0, 1) : CPLine α) = Set.univ := by
  ext z; simp [failSet, HoldsAt]

/-- **A clause line fails exactly where … at least: failing implies the clause is falsified.** -/
theorem falsifies_of_fail {C : Clause α} {z : α → Bool} (h : z ∈ failSet (clauseLine C)) : Falsifies z C := by
  intro l hl he
  apply h
  rw [holds_clauseLine]
  unfold lpVal
  have hnn : ∀ l' ∈ C, (0 : ℚ) ≤ if l'.2 then bp z l'.1 else 1 - bp z l'.1 := by
    intro l' _; unfold bp; split_ifs <;> norm_num
  have h1 : (if l.2 then bp z l.1 else 1 - bp z l.1) = 1 := by
    unfold bp; rw [he]; cases l.2 <;> simp
  calc (1 : ℚ) = _ := h1.symm
    _ ≤ _ := single_le_sum hnn hl

/-- Sums at a 0/1 point are integers. -/
theorem sum_bp (V : Finset α) (c : α → ℤ) (z : α → Bool) :
    ∑ i ∈ V, (c i : ℚ) * bp z i = ((∑ i ∈ V, c i * (if z i then 1 else 0) : ℤ) : ℚ) := by
  push_cast; refine sum_congr rfl fun i _ => ?_; unfold bp; split_ifs <;> simp

/-- **Rounding is sound at 0/1 points.** -/
theorem holds_round_bp {L : CPLine α} {d : ℕ} (hd : 0 < d) (hdiv : ∀ i ∈ (univ : Finset α), (d : ℤ) ∣ L.1 i)
    {z : α → Bool} (h : HoldsAt univ (bp z) L) : HoldsAt univ (bp z) (roundL d L) := by
  unfold HoldsAt roundL at *
  rw [sum_bp] at h ⊢
  simp only at h ⊢
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  set S := ∑ i, L.1 i / (d : ℤ) * (if z i then 1 else 0) with hS
  have hmul : ∑ i, L.1 i * (if z i then 1 else 0) = d * S := by
    rw [hS, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Int.mul_ediv_cancel' (hdiv i (mem_univ _))]
  rw [hmul] at h
  have h' : L.2 ≤ d * S := by exact_mod_cast h
  have : -S ≤ (-L.2) / (d : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hd']; linarith
  exact_mod_cast (show -((-L.2) / (d : ℤ)) ≤ S by omega)

/-! ## 3. Derivations with a height -/

/-- `CPR` with a bound on the height of the derivation. -/
inductive CPRh (Ax : Set (CPLine α)) (P : Finset (CPLine α)) : ℕ → CPLine α → Prop
  | ax {n : ℕ} {L : CPLine α} : L ∈ Ax → L ∈ P → CPRh Ax P n L
  | add {n : ℕ} {L₁ L₂ : CPLine α} : CPRh Ax P n L₁ → CPRh Ax P n L₂ → addL L₁ L₂ ∈ P → CPRh Ax P (n + 1) (addL L₁ L₂)
  | scale {n : ℕ} {L : CPLine α} (c : ℕ) : 0 < c → CPRh Ax P n L → scaleL c L ∈ P → CPRh Ax P (n + 1) (scaleL c L)
  | round {n : ℕ} {L : CPLine α} (d : ℕ) : 0 < d → (∀ i ∈ (univ : Finset α), (d : ℤ) ∣ L.1 i) → CPRh Ax P n L →
      roundL d L ∈ P → CPRh Ax P (n + 1) (roundL d L)

theorem CPRh.mono {Ax : Set (CPLine α)} {P : Finset (CPLine α)} {n : ℕ} {L : CPLine α} (h : CPRh Ax P n L) :
    ∀ {m}, n ≤ m → CPRh Ax P m L := by
  induction h with
  | ax h1 h2 => exact fun _ => CPRh.ax h1 h2
  | add _ _ hP ih1 ih2 =>
    intro m hm; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact CPRh.add (ih1 (by omega)) (ih2 (by omega)) hP
  | scale c hc _ hP ih =>
    intro m hm; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact CPRh.scale c hc (ih (by omega)) hP
  | round d hd hdiv _ hP ih =>
    intro m hm; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact CPRh.round d hd hdiv (ih (by omega)) hP

theorem CPRh.of_CPR {Ax : Set (CPLine α)} {P : Finset (CPLine α)} {L : CPLine α} (h : CPR univ Ax P L) :
    ∃ n, CPRh Ax P n L := by
  induction h with
  | ax h1 h2 => exact ⟨0, CPRh.ax h1 h2⟩
  | add _ _ hP ih1 ih2 =>
    obtain ⟨a, ha⟩ := ih1; obtain ⟨b, hb⟩ := ih2
    exact ⟨max a b + 1, CPRh.add (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _)) hP⟩
  | scale c hc _ hP ih => obtain ⟨a, ha⟩ := ih; exact ⟨a + 1, CPRh.scale c hc ha hP⟩
  | round d hd hdiv _ hP ih => obtain ⟨a, ha⟩ := ih; exact ⟨a + 1, CPRh.round d hd hdiv ha hP⟩

theorem CPRh.mem {Ax : Set (CPLine α)} {P : Finset (CPLine α)} {n : ℕ} {L : CPLine α} (h : CPRh Ax P n L) : L ∈ P := by
  cases h <;> assumption

theorem CPRh.derivable {Ax : Set (CPLine α)} {P : Finset (CPLine α)} {n : ℕ} {L : CPLine α} (h : CPRh Ax P n L) :
    ∃ m, CPRh Ax P m L := ⟨n, h⟩

/-! ## 4. The transfer -/

open Classical in
/-- **The protocol of a cutting-planes refutation.** Nodes: the derivable lines of `P`; sets: where they fail; rank: the
height of a shortest derivation. -/
def cpProtocol (s : α → Bool) {F : CNF α} {P : Finset (CPLine α)} (hP : CPRefutes F P) :
    DagProtocol F (IsTriangle s) where
  Node := CPLine α
  nodes := P.filter fun L => ∃ n, CPRh (cnfAx F) P n L
  R := failSet
  cls _ _ := failSet_isTriangle s _
  root := (fun _ => 0, 1)
  root_mem := by
    obtain ⟨n, h⟩ := CPRh.of_CPR hP
    exact mem_filter.mpr ⟨h.mem, n, h⟩
  root_univ := failSet_false
  rank L := if h : ∃ n, CPRh (cnfAx F) P n L then Nat.find h else 0
  step := by
    intro L hL
    obtain ⟨_, hex⟩ := mem_filter.mp hL
    have hspec := Nat.find_spec hex
    rw [dif_pos hex]
    generalize hr : Nat.find hex = r at hspec
    have mem_of : ∀ {m L'}, CPRh (cnfAx F) P m L' →
        L' ∈ P.filter (fun L => ∃ n, CPRh (cnfAx F) P n L) := fun h => mem_filter.mpr ⟨h.mem, _, h⟩
    have rank_le : ∀ {m L'}, CPRh (cnfAx F) P m L' →
        (if h : ∃ n, CPRh (cnfAx F) P n L' then Nat.find h else 0) ≤ m := by
      intro m L' h
      rw [dif_pos ⟨m, h⟩]; exact Nat.find_min' _ h
    cases hspec with
    | ax hAx _ =>
      left
      obtain ⟨C, hC, _, rfl⟩ := hAx
      exact ⟨C, hC, fun z hz => falsifies_of_fail hz⟩
    | @add n L₁ L₂ h₁ h₂ _ =>
      right
      refine ⟨L₁, mem_of h₁, L₂, mem_of h₂, by have := rank_le h₁; omega, by have := rank_le h₂; omega, ?_⟩
      intro z hz
      by_contra hc
      simp only [Set.mem_union, failSet, Set.mem_setOf_eq, not_or, not_not] at hc
      exact hz (holds_add hc.1 hc.2)
    | @scale n L' c _ h₁ _ =>
      right
      refine ⟨L', mem_of h₁, L', mem_of h₁, by have := rank_le h₁; omega, by have := rank_le h₁; omega, ?_⟩
      intro z hz
      left
      intro hc
      exact hz (holds_scale c hc)
    | @round n L' d hd hdiv h₁ _ =>
      right
      refine ⟨L', mem_of h₁, L', mem_of h₁, by have := rank_le h₁; omega, by have := rank_le h₁; omega, ?_⟩
      intro z hz
      left
      intro hc
      exact hz (holds_round_bp hd hdiv hc)

/-- **The transfer, with its size relation**: for every split, a cutting-planes refutation with `|P|` lines gives a
triangle-dag for the search problem of `F` with at most `|P|` nodes. -/
theorem cp_to_triangleDag (s : α → Bool) {F : CNF α} {P : Finset (CPLine α)} (hP : CPRefutes F P) :
    ∃ pr : DagProtocol F (IsTriangle s), pr.size ≤ P.card :=
  ⟨cpProtocol s hP, by classical exact card_filter_le _ _⟩

/-! ## 5. N2 as protocol hardness -/

/-- **Triangle-dag hardness**: under the split `s`, every triangle-dag for the search problem of `F` has at least `S` nodes. -/
def TriangleHard (F : CNF α) (s : α → Bool) (S : ℕ) : Prop := ∀ pr : DagProtocol F (IsTriangle s), S ≤ pr.size

/-- **Protocol hardness under one split is a cutting-planes lower bound.** -/
theorem cp_lower_of_protocol {F : CNF α} {s : α → Bool} {S : ℕ} (h : TriangleHard F s S) {P : Finset (CPLine α)}
    (hP : CPRefutes F P) : S ≤ P.card := by
  obtain ⟨pr, hpr⟩ := cp_to_triangleDag s hP
  exact (h pr).trans hpr

/-- **And the card's open step**: hardness `2^b` under some split gives `CrossingCost` with `θ = 1/2` and `b` steps. -/
theorem crossingCost_of_triangleHard {F : CNF α} {s : α → Bool} {b : ℕ} (h : TriangleHard F s (2 ^ b)) :
    CrossingCost (CPRefutes F) (1 / 2) b :=
  crossingCost_of_size fun _ hP => cp_lower_of_protocol h hP

/-- **N2 as protocol hardness** for a family: at every `n` some split makes every triangle-dag for `F n` have at least
`2^{b n}` nodes. -/
def N2Protocol (F : ∀ n, CNF (Fin n)) (b : ℕ → ℕ) : Prop :=
  ∀ n, ∃ s : Fin n → Bool, TriangleHard (F n) s (2 ^ b n)

/-- **N2 as protocol hardness gives N2 in the card's form** (`θ = 1/2`), hence, with `b` superlogarithmic, cutting planes
is not polynomially bounded on the family. -/
theorem n2_of_n2Protocol {F : ∀ n, CNF (Fin n)} {b : ℕ → ℕ} (h : N2Protocol F b) : V9PNP.Card.N2 F (1 / 2) b :=
  fun n => by obtain ⟨s, hs⟩ := h n; exact crossingCost_of_triangleHard hs

theorem cp_not_polyBounded_of_protocol {F : ∀ n, CNF (Fin n)} {b : ℕ → ℕ}
    (hg : V9PNP.Card.SuperLog fun n => (1 / 2 : ℝ) * b n) (h : N2Protocol F b) :
    ¬ V9PNP.Card.PolyBounded (Line := fun n => CPLine (Fin n)) (fun n => CPRefutes (F n)) :=
  V9PNP.Card.cp_not_polyBounded hg (n2_of_n2Protocol h)

end V9PNP.Protocol
