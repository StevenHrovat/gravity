/-
GUID v9 / P vs NP, step 3: the NP vs coNP card in the D6 form-layer shape, with the named open step N2.
-/
import ProofPhase.API.NP

/-!
# NP vs coNP through proof complexity: the card

* **The direction** (`Skeleton`, `np_ne_conp_imp_p_ne_np`, `r12c_not_derivable`): on an abstract skeleton of the classes
  (complement involutive, `P` closed under complement, `P ⊆ NP`, `coNP` the complements of `NP`), `P = NP` gives
  `NP = coNP`, so `NP ≠ coNP` gives `P ≠ NP`; and `NP = coNP` does **not** give `P ≠ NP` (a model of the skeleton has both
  `NP = coNP` and `P = NP`), D6 R.12c. The skeleton is a Lean abstraction; the real classes are **[classical]**.
* **From sizes to "not polynomially bounded"** (`not_polyBounded_of_size`): if every refutation of the `n`-th formula has at
  least `e^{t n}` lines and `t` outgrows every multiple of `log (n+1) + 1`, no polynomial bounds the system on the family.
  By Cook-Reckhow (1979, **[classical]**, not formalised), "no propositional proof system is polynomially bounded" is
  `NP ≠ coNP`.
* **The card** (`problem`): input = a family and a proof system on it, a cost `θ` and step counts `b n` with `θ b n`
  superlogarithmic; open step = `CrossingCost` at every `n`; conclusion = the system is not polynomially bounded there.
* **Instances**: resolution (`resolution_not_polyBounded`, from D6's machine-checked Ben-Sasson-Wigderson, the width
  hypothesis named) and cutting planes on a 3-CNF family (`cpCard`, open step **N2** named, nothing proved about it).
-/

noncomputable section

namespace V9PNP.Card

open ProofPhase.API ProofPhase.Unified ProofPhase.Proof ProofPhase.Proof.Edge ProofPhase.Proof.Lifting

/-! ## 1. The direction, on a skeleton of the classes -/

/-- **An abstract skeleton of P, NP and coNP**: languages with an involutive complement; `P ⊆ NP`; `P` closed under complement. -/
structure Skeleton where
  Lang : Type
  compl : Lang → Lang
  compl_compl : ∀ L, compl (compl L) = L
  P : Set Lang
  NP : Set Lang
  P_sub_NP : P ⊆ NP
  P_compl : ∀ L ∈ P, compl L ∈ P

/-- `coNP`: the languages whose complement is in `NP`. -/
def Skeleton.coNP (S : Skeleton) : Set S.Lang := {L | S.compl L ∈ S.NP}

/-- **`P = NP` gives `NP = coNP`.** -/
theorem p_eq_np_imp_np_eq_conp (S : Skeleton) (h : S.P = S.NP) : S.NP = S.coNP := by
  ext L
  show L ∈ S.NP ↔ S.compl L ∈ S.NP
  rw [← h]
  constructor
  · exact S.P_compl L
  · intro hc; have := S.P_compl _ hc; rwa [S.compl_compl] at this

/-- **`NP ≠ coNP` gives `P ≠ NP`**: the target direction of this paper. -/
theorem np_ne_conp_imp_p_ne_np (S : Skeleton) (h : S.NP ≠ S.coNP) : S.P ≠ S.NP :=
  fun e => h (p_eq_np_imp_np_eq_conp S e)

/-- The one-language model: everything in `P`. -/
def trivialModel : Skeleton where
  Lang := Unit
  compl := id
  compl_compl _ := rfl
  P := Set.univ
  NP := Set.univ
  P_sub_NP := le_rfl
  P_compl _ _ := Set.mem_univ _

/-- **D6 R.12c, the non-implication**: a model of the skeleton has `NP = coNP` and `P = NP`. So `NP = coNP → P ≠ NP` is not
derivable from the skeleton (and is false if `P = NP` holds of the real classes). -/
theorem r12c_not_derivable : ∃ S : Skeleton, S.NP = S.coNP ∧ S.P = S.NP :=
  ⟨trivialModel, Set.ext fun _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩, rfl⟩

/-! ## 2. From size bounds to "not polynomially bounded" -/

/-- **Polynomially bounded on a family**: some refutation of the `n`-th formula has at most `c (n+1)^d` lines. -/
def PolyBounded {Line : ℕ → Type*} (Refutes : ∀ n, Finset (Line n) → Prop) : Prop :=
  ∃ c d : ℕ, ∀ n, ∃ P, Refutes n P ∧ (P.card : ℝ) ≤ c * ((n : ℝ) + 1) ^ d

/-- **Superlogarithmic**: `t` outgrows every multiple of `log (n+1) + 1`, at some `n`. -/
def SuperLog (t : ℕ → ℝ) : Prop := ∀ C : ℝ, ∃ n : ℕ, C * (Real.log ((n : ℝ) + 1) + 1) < t n

theorem poly_le_exp (c d n : ℕ) :
    (c : ℝ) * ((n : ℝ) + 1) ^ d ≤ Real.exp (((c : ℝ) + d) * (Real.log ((n : ℝ) + 1) + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h1 : (c : ℝ) ≤ Real.exp ((c : ℝ) * (Real.log ((n : ℝ) + 1) + 1)) := by
    have := Real.add_one_le_exp (c : ℝ)
    have h2 : Real.exp (c : ℝ) ≤ Real.exp ((c : ℝ) * (Real.log ((n : ℝ) + 1) + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)])
    linarith
  have h3 : ((n : ℝ) + 1) ^ d ≤ Real.exp ((d : ℝ) * (Real.log ((n : ℝ) + 1) + 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn]
    exact Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  calc (c : ℝ) * ((n : ℝ) + 1) ^ d
      ≤ Real.exp ((c : ℝ) * (Real.log ((n : ℝ) + 1) + 1)) * Real.exp ((d : ℝ) * (Real.log ((n : ℝ) + 1) + 1)) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Exponential sizes with a superlogarithmic exponent rule out every polynomial bound.** -/
theorem not_polyBounded_of_size {Line : ℕ → Type*} {Refutes : ∀ n, Finset (Line n) → Prop} {t : ℕ → ℝ}
    (hsize : ∀ n P, Refutes n P → Real.exp (t n) ≤ P.card) (ht : SuperLog t) : ¬ PolyBounded Refutes := by
  rintro ⟨c, d, hb⟩
  obtain ⟨n, hn⟩ := ht ((c : ℝ) + d)
  obtain ⟨P, hP, hle⟩ := hb n
  have h1 := hsize n P hP
  have h2 := poly_le_exp c d n
  have h3 : Real.exp (((c : ℝ) + d) * (Real.log ((n : ℝ) + 1) + 1)) < Real.exp (t n) := Real.exp_lt_exp.mpr hn
  linarith

/-! ## 3. The card -/

/-- **The input**: a family of formulas given through its proof system (`Refutes n`, finite sets of lines), a cost `θ`,
step counts `b n` with `θ b n` superlogarithmic. -/
structure Input where
  Line : ℕ → Type
  Refutes : ∀ n, Finset (Line n) → Prop
  θ : ℝ
  b : ℕ → ℕ
  grows : SuperLog fun n => θ * b n

/-- **NP vs coNP as a problem card** (D6 form layer). Open step: `CrossingCost` at every `n`. Conclusion: the system is not
polynomially bounded on the family; by Cook-Reckhow **[classical]** this for every system is `NP ≠ coNP`. -/
def problem : Problem where
  name := "NP vs coNP: crossing costs at every size rule out polynomially bounded refutations"
  Input := Input
  Open i := OpenStep "CrossingCost at every n" (∀ n, CrossingCost (i.Refutes n) i.θ (i.b n))
  Concl i := ¬ PolyBounded i.Refutes
  sources := ["Cook-Reckhow 1979 (polynomially bounded systems iff NP = coNP), read only, not used in a proof"]
  proved i h := not_polyBounded_of_size (fun n _ hP => np_instance (h n) hP) i.grows

/-! ## 4. Instances -/

/-- **Resolution** (closed up to the width hypothesis): D6's Ben-Sasson-Wigderson bound at every `n`, with a superlogarithmic
exponent, rules out polynomially bounded resolution refutations of the family. The width hypothesis `hW` is the named input
(for Tseitin on expanders D6 proves it under two stated hypotheses, V.3.5). -/
theorem resolution_not_polyBounded {α : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)] {F : ∀ n, CNF (α n)}
    {w d b : ℕ → ℕ} (hw : ∀ n, ∀ A ∈ F n, A.card ≤ w n) (hTM : ∀ n, w n + d n + 1 ≤ 2 * Fintype.card (α n))
    (hW : ∀ n, ¬ WD (F n) (w n + d n + b n) ∅)
    (ht : SuperLog fun n => (((w n + d n + 1 : ℕ) : ℝ) / ((2 * Fintype.card (α n) : ℕ) : ℝ)) * b n) :
    ¬ PolyBounded (Line := fun n => Clause (α n)) (fun n P => RD (F n) P ∅) :=
  not_polyBounded_of_size (fun n _ hP => resolution_meets_form (hw n) (hTM n) hP (hW n)) ht

/-- **The open step N2**, in the card's terms: for the 3-CNF family `F` (intended: random 3-CNF with `Δ n` clauses on `n`
variables, one typical draw per `n`), every cutting-planes refutation of `F n` admits `b n` restriction steps of share
`1 - θ`. D6 V.4.10 states N2 as interface hardness at width 3 (dag-like protocols for the falsified-clause search under a
balanced split); that N2 gives this is **[classical]** + **[open]** (the transfer is not stated in Lean, D6 V.6). -/
def N2 (F : ∀ n, CNF (Fin n)) (θ : ℝ) (b : ℕ → ℕ) : Prop :=
  OpenStep "N2: interface hardness at width 3 for cutting planes on random 3-CNF"
    (∀ n, CrossingCost (CPRefutes (F n)) θ (b n))

/-- **The cutting-planes card**: on a 3-CNF family, with `θ b n` superlogarithmic, N2 rules out polynomially bounded CP. -/
def cpCard (F : ∀ n, CNF (Fin n)) (θ : ℝ) (b : ℕ → ℕ) (hg : SuperLog fun n => θ * b n) : problem.Input :=
  ⟨fun n => CPLine (Fin n), fun n => CPRefutes (F n), θ, b, hg⟩

theorem cp_not_polyBounded {F : ∀ n, CNF (Fin n)} {θ : ℝ} {b : ℕ → ℕ} (hg : SuperLog fun n => θ * b n)
    (h : N2 F θ b) : ¬ PolyBounded (Line := fun n => CPLine (Fin n)) (fun n => CPRefutes (F n)) :=
  problem.holds (cpCard F θ b hg) h

/-- **The open step is a size bound, no easier** (D6 `crossingCost_of_size`, `size_of_crossingCost_half`): with `θ = 1/2`,
`CrossingCost` at `b` follows from `2^b ≤ |P|` and gives `e^{b/2} ≤ |P|`. -/
theorem open_step_is_size {Line : Type*} {Refutes : Finset Line → Prop} {b : ℕ} :
    ((∀ P, Refutes P → 2 ^ b ≤ P.card) → CrossingCost Refutes (1 / 2) b) ∧
      (CrossingCost Refutes (1 / 2) b → ∀ P, Refutes P → Real.exp (b / 2) ≤ P.card) :=
  ⟨crossingCost_of_size, fun h _ hP => size_of_crossingCost_half h hP⟩

end V9PNP.Card
