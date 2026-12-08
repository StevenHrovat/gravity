# The vBox: conditional certification via Goedel completeness

Paper: [`docs/guid-v9/guid-v9-vbox.pdf`](../guid-v9/guid-v9-vbox.pdf) (source `guid-v9-vbox.tex`).
Lean: [`lean/`](lean/), a separate Lake package `VBox`.

A vBox is a conditional box: theory `T` plus a named open step `H` yields `X`, i.e. `insert H T ⊢ X`
(equivalently `T ⊢ H 🡒 X`). The box never certifies `H`; it keeps `H` on the label.

| Theorem | Lean | Content |
|---|---|---|
| 1 Model guarantee | `vbox_sound`, `model_guarantee`, `vbox_of_models`, `vbox_iff_models` | box iff `X` true in every model of `T ∪ {H}`; a model exists if `T ∪ {H}` is consistent |
| 2 Collapse | `collapse`, `collapse_iff`, `collapse_iff_no_model`, `collapse_of_refutable`, `collapse_falsum`, `informative_of_consistent` | inconsistent `T ∪ {H}` iff the box holds every sentence iff no model |
| 3 Independence | `independent_iff_consistent_both`, `independent_models_disagree`, `open_step_stays_open` | independent iff both sides consistent; models disagree on `H`; `H` stays open |
| Example | `pa_con_independent`, `pa_con_models_disagree`, `pa_con_stays_open` | `H = Con(PA)` over `PA` (second incompleteness) |

Goedel completeness, soundness, the deduction theorem and the second incompleteness theorem are used, not re-proved, from
[FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) at commit
`1a233b4f9b1ca44146563c55fa36c5567dd9fab9` (Lean v4.36.0, Mathlib v4.36.0). The package has its own toolchain because the
evidence chain in `evidence/` is pinned to Lean v4.34.0. No `sorry`, no new axiom; `lean/AXIOMS.txt` is the `#print axioms`
report (only `propext`, `Classical.choice`, `Quot.sound`).

Build (from `lean/`): `lake exe cache get && lake build && lake env lean Check.lean`. Building the needed part of Foundation
from source takes about half an hour on a laptop. Not part of CI.
