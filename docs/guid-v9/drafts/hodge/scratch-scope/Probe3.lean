import Mathlib
open AlgebraicGeometry CategoryTheory
-- Satisfiability witness for the hypotheses used in Probe1/2: X = Spec K, π = 𝟙.
example (K : Type) [Field K] : CompactSpace (Spec (CommRingCat.of K)) := inferInstance
example (K : Type) [Field K] : QuasiCompact (𝟙 (Spec (CommRingCat.of K))) := inferInstance
example (K : Type) [Field K] : Nonempty (Spec (CommRingCat.of K)) := inferInstance
example (K : Type) [Field K] (x : Spec (CommRingCat.of K)) :
    Scheme.Hom.residueDegree (𝟙 (Spec (CommRingCat.of K))) x ≠ 0 := by simp
