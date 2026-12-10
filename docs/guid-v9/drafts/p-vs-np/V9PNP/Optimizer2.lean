/-
GUID v9 / P vs NP, step 1: the break test of IM's optimizer, and the fixes, on Lean's kernel alone.
Works on an unchanged copy of IM `arsenal/core/ArsenalCore/{Matrix,Optimizer}.lean` (IM `6b37eb2`).
-/
import ArsenalCore.Optimizer

/-!
# What the optimizer is, what it is not, and what was missing

* **Least, not only minimal** (`reduce_least`, `reduce_card_le`): on a DAG, the reduction is contained in *every* DAG table with
  the same reach, so it has the fewest uses of all of them. D6 E.0.2c marks this count **[classical]** and says the Lean does not
  prove it; it is proved here.
* **Reach is not inference** (`resEx_*`): on a valid resolution refutation the optimizer keeps the reach (`close_reduce`) but
  removes a premise the inference needs, so the reduced table is no longer a refutation. "Every derivation survives" (IM docstring,
  D6 E.0.2a) is true for chains of uses and false for proof steps. The number of parts (lines) never changes (`reduce` keeps every
  part), so the optimizer says nothing about refutation size.
* **The cone** (`cone`, `cone_*`): the operation that does shorten a refutation without breaking it: keep exactly the lines the
  empty clause reaches. It keeps every inference of a kept line intact and keeps the sink's reach.
* **A fast reach that is provably the same** (`rowsOf`, `fastClose_eq_close`): IM's `close` re-explores every chain
  (exponential in the depth on dense tables, measured in `probe/lean-close-timing.txt`). `fastClose` computes each row once, as a
  bitset built from the rows below, and is proved equal to `close` on every DAG.
-/

namespace V9PNP.Opt

open ArsenalCore.Matrix

/-! ## 1. The reduction is the least table with the original's reach -/

/-- **Least**: on a DAG, every use the optimizer keeps is a use of every DAG table that reaches the same parts. -/
theorem reduce_least {k : Nat} {A B : Table} (hA : Earlier k A) (hB : Earlier k B)
    (hc : ∀ i, i < k → ∀ j, close k B i j = close k A i j) {i j : Nat} (hi : i < k) (hj : j < k)
    (h : reduce k A i j = true) : B i j = true := by
  have u := reduce_le h
  have cB : close k B i j = true := by rw [hc i hi j]; exact close_of_use hA hi hj u
  obtain ⟨l, hl, v, p⟩ := close_cases cB
  rcases p with e | p
  · subst e; exact v
  · exfalso
    have clj : close k A l j = true := by rw [← hc l hl j]; exact path_bound hB hl p
    have cil : close k A i l = true := by rw [← hc i hi l]; exact close_of_use hB hi hl v
    obtain ⟨m, hm, w, q⟩ := close_cases cil
    have cmj : close k A m j = true := by
      rcases q with e | q
      · subst e; exact clj
      · exact close_trans hA hm (path_bound hA hm q) clj
    have : redundant k A i j = true := redundant_iff.mpr ⟨m, hm, w, cmj⟩
    rw [(reduce_iff.mp h).2] at this
    exact Bool.false_ne_true this

/-- Number of uses among the first `k` parts. -/
def uses (k : Nat) (A : Table) : Nat := ((List.range k).map fun i => ((List.range k).filter fun j => A i j).length).sum

theorem filter_length_le {p q : Nat → Bool} :
    ∀ l : List Nat, (∀ x, x ∈ l → p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | a :: t, h => by
    have ih := filter_length_le t (fun x hx => h x (by simp [hx]))
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> try omega
    exact absurd (h a (by simp) hp) (by simp [hq])

theorem sum_map_le {f g : Nat → Nat} : ∀ l : List Nat, (∀ x, x ∈ l → f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp); have := sum_map_le t (fun x hx => h x (by simp [hx])); omega

/-- **The fewest uses** (the count D6 E.0.2c leaves to Aho-Garey-Ullman): on a DAG, no DAG table with the same reach has fewer
uses than the reduction. -/
theorem reduce_card_le {k : Nat} {A B : Table} (hA : Earlier k A) (hB : Earlier k B)
    (hc : ∀ i, i < k → ∀ j, close k B i j = close k A i j) : uses k (reduce k A) ≤ uses k B :=
  sum_map_le _ fun i hi => filter_length_le _ fun j hj h =>
    reduce_least hA hB hc (List.mem_range.mp hi) (List.mem_range.mp hj) h

/-! ## 2. Reach is not inference: a resolution refutation the optimizer breaks -/

/-- Same literals, as sets. -/
def setEq (a b : List Int) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- `E` is a resolvent of `C` and `D` on some pivot `x ∈ C`, `-x ∈ D`. -/
def resolves (C D E : List Int) : Bool :=
  C.any fun x => D.contains (-x) && setEq E (C.filter (· != x) ++ D.filter (· != -x))

/-- The premises of line `i` in a table. -/
def premises (k : Nat) (A : Table) (i : Nat) : List Nat := (List.range k).filter (A i ·)

/-- **A valid resolution refutation** on lines `0 … k-1` with clauses `cl`: every line is a leaf (an axiom) or has exactly two
premises of which it is a resolvent, and the last line is the empty clause. -/
def validRef (k : Nat) (cl : Nat → List Int) (A : Table) : Bool :=
  (List.range k).all (fun i => match premises k A i with
    | [] => true
    | [p, q] => resolves (cl p) (cl q) (cl i) || resolves (cl q) (cl p) (cl i)
    | _ => false) && (cl (k - 1)).isEmpty

/-- Axioms `x`, `¬x ∨ y`, `¬x ∨ ¬y`; then `y`, `¬x`, `⊥`. -/
def resCl : Nat → List Int
  | 0 => [1] | 1 => [-1, 2] | 2 => [-1, -2] | 3 => [2] | 4 => [-1] | _ => []

/-- Line 3 from 0, 1; line 4 from 3, 2; line 5 (the empty clause) from 4 and 0. -/
def resEx : Table := fun i j =>
  match i, j with
  | 3, 0 | 3, 1 | 4, 3 | 4, 2 | 5, 4 | 5, 0 => true
  | _, _ => false

theorem resEx_dag : Earlier 6 resEx := by decide

/-- **The refutation is valid.** -/
theorem resEx_valid : validRef 6 resCl resEx = true := by decide

/-- **The optimizer drops the premise `x` of the last step**: `⊥` already reaches `x` through `¬x`, which reaches `y`, which
uses `x`. -/
theorem resEx_drops_premise : resEx 5 0 = true ∧ reduce 6 resEx 5 0 = false := by decide

/-- **Reach is kept** (`close_reduce`) ... -/
theorem resEx_reach_kept : ∀ i, i < 6 → ∀ j, close 6 (reduce 6 resEx) i j = close 6 resEx i j :=
  fun _ hi _ => close_reduce resEx_dag hi

/-- ... **but the reduced table is no longer a refutation**: the last line has one premise. -/
theorem resEx_reduced_invalid : validRef 6 resCl (reduce 6 resEx) = false ∧ premises 6 (reduce 6 resEx) 5 = [4] := by
  decide

/-- **The optimizer never removes a line**: on a DAG the lines the sink reaches are the same before and after, so the size of
the refutation (its line count, and the line count of its cone) is unchanged. -/
theorem reduce_keeps_lines {k : Nat} {A : Table} (hA : Earlier k A) {s : Nat} (hs : s < k) (j : Nat) :
    close k (reduce k A) s j = close k A s j := close_reduce hA hs

/-! ## 3. The cone: the size-reducing pass that keeps every inference -/

/-- Lines kept: the sink and everything it reaches. -/
def cone (k : Nat) (A : Table) (s : Nat) : Nat → Bool := fun j => j == s || close k A s j

/-- The trimmed table: kept lines with all their premises; dropped lines with none. -/
def trim (k : Nat) (A : Table) (s : Nat) : Table := fun i j => cone k A s i && A i j

/-- **Closed under premises**: a premise of a kept line is kept. -/
theorem cone_closed {k : Nat} {A : Table} (hA : Earlier k A) {s i j : Nat} (hs : s < k) (hi : i < k) (hj : j < k)
    (hk : cone k A s i = true) (u : A i j = true) : cone k A s j = true := by
  unfold cone at *
  rw [Bool.or_eq_true] at hk ⊢
  right
  rcases hk with e | c
  · rw [beq_iff_eq] at e; subst e; exact close_of_use hA hs hj u
  · exact close_trans hA hs c (close_of_use hA hi hj u)

/-- **Every inference of a kept line is intact.** -/
theorem trim_premises {k : Nat} {A : Table} {s i : Nat} (hk : cone k A s i = true) :
    premises k (trim k A s) i = premises k A i := by
  unfold premises trim; rw [hk]; rfl

/-- **Every kept line is needed by the sink** (it is the sink or the sink reaches it). -/
theorem cone_needed {k : Nat} {A : Table} {s j : Nat} (hk : cone k A s j = true) (hne : j ≠ s) : close k A s j = true := by
  unfold cone at hk; rw [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with e | c
  · exact absurd e hne
  · exact c

/-! ## 4. A fast reach, proved equal to `close` -/

/-- Row `i` as a bitset: every used `l` and everything row `l` reaches (`prev` holds the rows below `i`). -/
def rowBits (A : Table) (prev : List Nat) (i : Nat) : Nat :=
  (List.range i).foldl (fun acc l => if A i l then acc ||| (1 <<< l) ||| prev.getD l 0 else acc) 0

/-- All rows below `n`, each computed once. -/
def rowsOf (A : Table) : Nat → List Nat
  | 0 => []
  | n + 1 => let r := rowsOf A n; r ++ [rowBits A r n]

/-- The fast reach. -/
def fastClose (k : Nat) (A : Table) : Table := let R := rowsOf A k; fun i j => (R.getD i 0).testBit j

/-- The fast optimizer: the same rule as `reduce`, with the reach computed once. -/
def fastReduce (k : Nat) (A : Table) : Table :=
  let C := fastClose k A
  fun i j => A i j && !((List.range k).any fun l => A i l && C l j)

theorem testBit_foldl (A : Table) (prev : List Nat) (i j : Nat) : ∀ (L : List Nat) (acc : Nat),
    (L.foldl (fun acc l => if A i l then acc ||| (1 <<< l) ||| prev.getD l 0 else acc) acc).testBit j =
      (acc.testBit j || L.any fun l => A i l && (l == j || (prev.getD l 0).testBit j))
  | [], acc => by simp
  | l :: t, acc => by
    rw [List.foldl_cons, testBit_foldl A prev i j t, List.any_cons]
    cases h : A i l
    · simp
    · simp only [ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.true_and]
      generalize (t.any fun l => A i l && (l == j || (prev.getD l 0).testBit j)) = T
      generalize acc.testBit j = a
      generalize (prev.getD l 0).testBit j = b
      cases a <;> cases b <;> cases T <;> by_cases e : l = j <;> simp [e]

theorem length_rowsOf (A : Table) : ∀ n, (rowsOf A n).length = n
  | 0 => rfl
  | n + 1 => by simp [rowsOf, length_rowsOf A n]

theorem getD_rowsOf (A : Table) : ∀ {n i : Nat}, i < n → (rowsOf A n).getD i 0 = rowBits A (rowsOf A i) i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [rowsOf]
    by_cases hi : i < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_rowsOf]; exact hi),
        ← List.getD_eq_getElem?_getD]; exact getD_rowsOf A hi
    · have : i = n := by omega
      subst this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_rowsOf]; exact Nat.le_refl _), length_rowsOf,
        Nat.sub_self]
      rfl

/-- **The fast reach is the reach**, on every DAG. -/
theorem fastClose_eq_close {k : Nat} {A : Table} (hA : Earlier k A) : ∀ i, i < k → ∀ j, fastClose k A i j = close k A i j := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi j
  show ((rowsOf A k).getD i 0).testBit j = close k A i j
  rw [getD_rowsOf A hi, rowBits, testBit_foldl, Nat.zero_testBit, Bool.false_or]
  cases hc : close k A i j
  · rw [Bool.eq_false_iff]; intro h
    rw [List.any_eq_true] at h
    obtain ⟨l, hl, h⟩ := h
    have hl' := List.mem_range.mp hl
    rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hlk : l < k := by omega
    have key : close k A i j = true := by
      refine close_intro (by omega) hlk h.1 ?_
      rcases h.2 with e | t
      · exact Or.inl e
      · right
        rw [getD_rowsOf A hl'] at t
        have t' : fastClose k A l j = true := by
          show ((rowsOf A k).getD l 0).testBit j = true
          rw [getD_rowsOf A hlk]; exact t
        rw [ih l hl' hlk j] at t'
        exact path_mono (by omega) t'
    rw [hc] at key; exact Bool.false_ne_true key
  · obtain ⟨l, hl, u, h⟩ := close_cases hc
    have hli := hA i hi l hl u
    rw [List.any_eq_true]
    refine ⟨l, List.mem_range.mpr hli, ?_⟩
    rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨u, ?_⟩
    rcases h with e | p
    · exact Or.inl e
    · right
      have c := path_bound hA hl p
      rw [← ih l hli hl j] at c
      rw [getD_rowsOf A hli]
      have : ((rowsOf A k).getD l 0).testBit j = true := c
      rwa [getD_rowsOf A hl] at this

/-- **The fast optimizer is the optimizer**, on every DAG. -/
theorem fastReduce_eq_reduce {k : Nat} {A : Table} (hA : Earlier k A) : ∀ i j, fastReduce k A i j = reduce k A i j := by
  intro i j
  show (A i j && !((List.range k).any fun l => A i l && fastClose k A l j)) = (A i j && !redundant k A i j)
  have : ((List.range k).any fun l => A i l && fastClose k A l j) = redundant k A i j := by
    unfold redundant
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [← fastClose_eq_close hA l (List.mem_range.mp hl) j]; exact h⟩
    · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [fastClose_eq_close hA l (List.mem_range.mp hl) j]; exact h⟩
  rw [this]

end V9PNP.Opt
