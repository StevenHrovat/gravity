import Mathlib
open AlgebraicGeometry
#check @AlgebraicGeometry.AlgebraicCycle
#check @AlgebraicGeometry.AlgebraicCycle.map
#check @AlgebraicGeometry.AlgebraicCycle.map_id
#check @AlgebraicGeometry.Scheme.EllAdicCohomology
#check @AlgebraicGeometry.Scheme.ord
#check @AlgebraicGeometry.Scheme.Hom.residueDegree
#check @AlgebraicGeometry.Smooth
#check @AlgebraicGeometry.IsProper
#check @CategoryTheory.Filtration
#check @Function.locallyFinsupp.single
example (X : Scheme) : AddCommGroup (AlgebraicCycle X ℚ) := inferInstance
-- is there a ℚ-module structure on cycles?
example (X : Scheme) : Module ℚ (AlgebraicCycle X ℚ) := by first | exact inferInstance | sorry
-- absence checks (each should fail to elaborate)
open Lean Elab Command in
#eval show CommandElabM Unit from do
  for n in [`AlgebraicGeometry.ChowGroup, `AlgebraicGeometry.AlgebraicCycle.cycleClass,
            `AlgebraicGeometry.RationalEquivalence, `AlgebraicGeometry.Scheme.ChowGroup,
            `HodgeStructure, `AlgebraicGeometry.WeilDivisor, `AlgebraicGeometry.Scheme.Pic,
            `AlgebraicGeometry.AlgebraicCycle.pullback, `AlgebraicGeometry.AlgebraicCycle.intersect,
            `AlgebraicGeometry.Scheme.div, `deRhamCohomology, `KahlerManifold] do
    let ok := (← getEnv).contains n
    logInfo m!"{n}: {ok}"
-- count declarations mentioning Hodge / cycle-class in the whole environment
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let hits := env.constants.toList.filterMap fun (n, _) =>
    let s := n.toString
    if (s.splitOn "Hodge").length > 1 || (s.splitOn "Chow").length > 1 || (s.splitOn "Kahler").length > 1
       || (s.splitOn "cycleClass").length > 1 || (s.splitOn "AlgebraicCycle").length > 1 then some s else none
  logInfo m!"{hits.length} hits: {hits.take 60}"
