/- [measured] IM `close` against `fastClose` on the dense DAG with an isolated part 0: `A i j = (1 ≤ j < i)`.
   Query `close k A (k-1) 0` (false): `close` explores every chain. Run: lake env lean scripts/CloseTiming.lean -/
import V9PNP.Optimizer2
open ArsenalCore.Matrix V9PNP.Opt

def dense : Table := fun i j => decide (1 ≤ j) && decide (j < i)

@[noinline] def timeIt (f : Unit → Bool) : IO (Bool × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

#eval show IO Unit from do
  IO.println "k\tclose_ms\tfastClose_ms\tagree"
  for k in [8, 10, 12, 14, 16, 18, 20, 22] do
    let (a, ta) ← timeIt fun _ => close k dense (k - 1) 0
    let (b, tb) ← timeIt fun _ => fastClose k dense (k - 1) 0
    IO.println s!"{k}\t{ta}\t{tb}\t{a == b}"
  for k in [200, 400] do
    let (b, tb) ← timeIt fun _ => fastClose k dense (k - 1) 0
    IO.println s!"{k}\t-\t{tb}\t(fast only, {b})"
