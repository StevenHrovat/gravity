# GUID v9 / Poincaré + SU(N) topological rigidity (paper 7 of 7)

See `paper.md`. The 3-manifold Poincaré conjecture is Perelman's theorem (external anchor, stated not
reproved, no Clay claim). The "SU(N) extension" is a **topological-rigidity** statement about the Lie
groups as manifolds (their structure sets in surgery theory), NOT an extension of the 3-manifold
conjecture.

Build / verify: `./check.sh`. Lean/Mathlib `v4.34.0` (shares the sibling folders' Mathlib build via
`.lake/packages`). Lean sources: `V9POINCARE/` (Rigidity, Statements, Card, DepMap); copied D6 core
form-layer in `ProofPhase/` (gravity `d0593d0`, unchanged). No `sorry`, standard axioms only.
