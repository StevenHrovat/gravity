# DMP.Hodge floor: scope-and-design findings (scratch, not part of the card)

Pin: Mathlib `v4.34.0` (`git describe` = v4.34.0, commit 5ed29652…), Lean v4.34.0.
Probes: `Probe0.lean` (presence/absence; contains ONE deliberate `sorry` as the failing branch of a
`Module ℚ (AlgebraicCycle X ℚ)` test), `Probe1.lean`, `Probe2.lean`, `Probe3.lean` (all compile,
standard axioms only). Compile: `lake env lean scratch-scope/ProbeN.lean` from `guid-v9/hodge`.
No tracked file touched. See the parent report for the full write-up.
