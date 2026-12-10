# GUID v9 / Yang-Mills (local working copy)

* `paper.md`: the draft.
* `V9YM/`: new Lean (Relations, Bridge, Toy, Card, PathCount, Grid, GridSum, Cells, Shell, ShellBox, Twist, DepMap). `ProofPhase/`, `AreaLaw/`, `Attempts/`,
  `Positivity/`, `Influence/`, `OneScale/`: the D6 modules the new files need (incl. ProofPhase/OneBox2 since rev. 4), copied unchanged from `StevenHrovat/gravity@d0593d0`, `docs/mass-gap/formal`.
* `check.sh`: full rebuild + `depmap.log` + `dag/` (DAG export, transitive reduction, `dag/CHAIN.md`).
* Lean `v4.34.0`, Mathlib `v4.34.0`. Not pushed anywhere.
* `numerics/shell_influence.py`, `run_shell_influence.sh`, `analyse_shell_influence.py` ([numerics], paper.md section 5c): single-link influence versus distance, SU(2) beta 2.3 and a U(1) control. Not a proof; cannot separate massive from massless at these sizes.
* `numerics/grid_cube.py`: the [numerical] estimate for the grid lemma (cube box). The lemma itself is proved in
  `V9YM/GridSum.lean` (`gridPathSum_closed`, cube side 10^8).
