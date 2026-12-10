# GUID v9 / Hodge

Local working copy. Lean 4.34.0 / Mathlib v4.34.0 (shared from `../yang-mills/.lake/packages`).

- `paper.md` — the paper (honest marks; no Clay claim).
- `V9Hodge/` — the v9 Lean (Statements, Relations, Card, DepMap).
- `ProofPhase/` — D6 modules copied unchanged (form-layer core + `Unified/Hodge{Linear,API}`, gravity `d0593d0`).
- `./check.sh` — rebuild, dependency map, DAG, sorry/axiom grep. ~15 s once Mathlib is built.

Headline: the Hodge conjecture can be stated in current Lean only as an abstract submodule inclusion
`hodge ≤ alg`; Mathlib has no cycle class map / Hodge decomposition to tie it to a variety, and
formal-conjectures has no Hodge entry. The card around it is a proved tautology; the genuinely proved
content is classical linear algebra and the known low-codimension cases. Standard axioms only, no `sorry`.
