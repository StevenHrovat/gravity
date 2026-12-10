/-
GUID v9 / P vs NP, step 1b: the break test of D6 `Native/Method.lean` (unchanged copy from gravity `d0593d0`).
-/
import ProofPhase.Native.Method
import ArsenalCore.Optimizer

/-!
# What `Native/Method.lean` proves, against what the notes say

* **`fixed_after` assumes the decrease; it does not prove it for any pass.** `NATIVE-METHOD.md` 0.2 lists "every pass that changes
  a proof lowers a natural-number measure" under "proved in Lean". The Lean proves: *if* a map lowers `μ` whenever it moves, it
  stops. D6 V.5 marks the decrease **[paper]**, which is right. Here it is discharged for the one concrete pass in the file:
  pointer jumping lowers the layer count whenever it moves (`pairUp_lowers`), so `fixed_after` applies to it
  (`pairUp_stops`).
* **Reaching the floor is not stopping** (`floor_not_fixed`): a map can meet the contraction hypothesis of `reaches_floor`,
  reach the floor and keep moving.
* **Merged layers are not layers** (`pairUp_merges_a_use`): the notes define layer `k` by longest chains (`NATIVE-METHOD.md`
  0.1). Pointer jumping on the four-part chain puts a use inside one group, and the longest chain still has three uses, so
  `iterate_clog_pairUp` halves the number of groups, not the depth of the dependency DAG.
-/

namespace V9PNP.Method

open ProofPhase.Native

/-- **Pointer jumping lowers the layer count whenever it changes the list.** -/
theorem pairUp_lowers {β : Type*} (op : β → β → β) (l : List β) (h : pairUp op l ≠ l) :
    (pairUp op l).length < l.length := by
  rw [length_pairUp]
  match l, h with
  | [], h => exact absurd rfl h
  | [_], h => exact absurd rfl h
  | _ :: _ :: t, _ => simp; omega

/-- **So `fixed_after` applies to it**: after at most `length` passes pointer jumping is a fixed point. -/
theorem pairUp_stops {β : Type*} (op : β → β → β) (l : List β) :
    pairUp op ((pairUp op)^[l.length] l) = (pairUp op)^[l.length] l :=
  fixed_after (pairUp op) List.length (pairUp_lowers op) l

/-- A map that meets `reaches_floor`'s hypothesis and never stops: the measure is at its floor `0`, the bit flips. -/
def flipper : ℕ × Bool → ℕ × Bool := fun x => (0, !x.2)

theorem floor_not_fixed : (∀ x, 0 ≤ (x : ℕ × Bool).1) ∧ (∀ x, 2 * ((flipper x).1 - 0) ≤ x.1 - 0) ∧
    (∀ n x, (flipper^[n + 1] x).1 = 0) ∧ ∀ x, flipper x ≠ x := by
  refine ⟨fun _ => Nat.zero_le _, fun _ => by simp [flipper], fun n x => ?_, fun x h => ?_⟩
  · rw [Function.iterate_succ_apply']; rfl
  · have := congrArg Prod.snd h; simp [flipper] at this

open ArsenalCore.Matrix in
/-- **Merged layers are not layers.** The chain `3 → 2 → 1 → 0` (`draftUses`): pointer jumping groups `[0, 1]` and `[2, 3]`,
the first group contains the use `1 → 0`, and the longest chain still has three uses (`path … 3` reaches `0`, `path … 2` does
not). -/
theorem pairUp_merges_a_use :
    pairUp (· ++ ·) [[0], [1], [2], [3]] = [[0, 1], [2, 3]] ∧ draftUses 1 0 = true ∧
      path 4 draftUses 3 3 0 = true ∧ path 4 draftUses 2 3 0 = false := by decide

end V9PNP.Method
