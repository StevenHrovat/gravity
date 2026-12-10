/-
GUID v9 / P vs NP: the dependency map. Which named hypothesis does each conclusion rest on?
Released under Apache 2.0.
-/
import V9PNP.Card
import V9PNP.Optimizer2
import V9PNP.MethodBreaks
import V9PNP.Reductio
import Lean

/-!
# Dependency map

Two checks per declaration, both run at build time, output in `depmap.log`:

* **`restsOn`** (adapted from google-deepmind/formal-conjectures PR #8340, as in `pnp-work/LMeta000`): every `sorry`'d
  declaration reached, plus `native` and every axiom beyond `propext`, `Classical.choice`, `Quot.sound`. In this project
  it must be empty everywhere: nothing is closed by `sorry` or an axiom.
* **`hypsOn`** (new here): the D6 form layer keeps open steps as *hypotheses*, so `restsOn` cannot see them. `hypsOn d`
  lists the named hypotheses (from the registry `named`) that occur in the binder types of `d`'s statement, i.e. exactly
  what a caller must supply. The registry is the open steps and quantitative inputs of D6 Part V for NP vs coNP.
-/

namespace V9PNP.DepMap
open Lean Meta

/-- Drop compiler auxiliaries. -/
def userFacingName (n : Name) : Name := Id.run do
  let mut n := privateToUserName n
  while n.isInternal && !n.isAnonymous do
    n := n.getPrefix
  return n

partial def openSteps (declName : Name) : CoreM (Array Name) := do
  let env := (← getEnv).setExporting false
  let rec visit (c : Name) (s : NameSet × NameSet) : CoreM (NameSet × NameSet) := do
    let (seen, found) := s
    if seen.contains c || c == ``sorryAx then return s
    let seen := seen.insert c
    unless (← collectAxioms c).contains ``sorryAx do return (seen, found)
    let some info := env.find? c | return (seen, found)
    let value? := info.value? (allowOpaque := true)
    let found :=
      if c != declName && (info.type.hasSorry || value?.any (·.hasSorry)) then found.insert (userFacingName c)
      else found
    let mut s := (seen, found)
    for d in info.type.getUsedConstants ++ (value?.map (·.getUsedConstants)).getD #[] do
      s ← visit d s
    return s
  let (_, found) ← visit declName ({}, {})
  return (found.erase (userFacingName declName)).toArray.qsort Name.lt

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def restsOn (declName : Name) : CoreM (Array String) := do
  let axioms := (← collectAxioms declName).filter fun a => a != ``sorryAx && !standardAxioms.contains a
  let isNative (a : Name) := a.components.contains `_native
  let native := if axioms.any isNative then #["native"] else #[]
  let others := (axioms.filter (!isNative ·)).map Name.toString
  return (← openSteps declName).map Name.toString ++ native ++ others

/-- The named hypotheses of D6 Part V (NP vs coNP), with their status. -/
def named : List (Name × String) :=
  [(``ProofPhase.Unified.CrossingCost, "open: the card's open step (V.6, II.4.1)"),
   (``V9PNP.Card.N2, "open: N2, interface hardness at width 3 for CP on random 3-CNF (V.4.10)"),
   (``V9PNP.Card.SuperLog, "growth of θ·b(n): a property of the chosen step counts, not an open step"),
   (``ProofPhase.Proof.WD, "width hypothesis (¬ WD): proved by D6 for Tseitin under two stated hypotheses (V.3.5)"),
   (``ProofPhase.Proof.Lifting.LiftCP, "external: GGKS lifting theorem, read for CP (V.4.11)"),
   (``ProofPhase.Proof.Lifting.LiftCPConst, "open: lifting with a constant gadget (V.4.11)"),
   (``V9PNP.Protocol.TriangleHard, "open (per family): triangle-dag hardness under a split; implies CP lower bounds (cp_to_triangleDag)"),
   (``V9PNP.Protocol.N2Protocol, "open: N2 as protocol hardness for a family; implies the card's N2 (n2_of_n2Protocol)"),
   (``V9PNP.N2Open.RandomThreeCNFTriangleHard, "open: the self-contained N2 statement (random 3-CNF, triangle-dags)"),
   (``V9PNP.N2Open.TriangleHard, "open (per instance): self-contained triangle-dag hardness"),
   (``V9PNP.Reductio.RandomCPHard, "open: N2 for cutting planes, random form (implied by RandomThreeCNFTriangleHard)"),
   (``ProofPhase.API.OpenStep, "open-step label"),
   (``ProofPhase.API.External, "external-input label")]

/-- The named hypotheses in the binder types of `declName`'s statement. -/
def hypsOn (declName : Name) : MetaM (Array Name) := do
  let some info := (← getEnv).find? declName | return #[]
  forallTelescope info.type fun xs _ => do
    let mut out : Array Name := #[]
    for x in xs do
      let t ← inferType x
      for (n, _) in named do
        if t.getUsedConstants.contains n && !out.contains n then out := out.push n
    return out

end V9PNP.DepMap

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let decls := (env.constants.toList.filterMap fun (n, i) =>
    if (`V9PNP).isPrefixOf n && !(`V9PNP.DepMap).isPrefixOf n && !n.isInternal &&
      (match i with | .thmInfo _ => true | .defnInfo _ => true | _ => false) &&
      (env.getModuleIdxFor? n).isSome then some n else none).toArray.qsort Name.lt
  for d in decls do
    let axs := (← collectAxioms d).qsort Name.lt
    let r ← V9PNP.DepMap.restsOn d
    let h ← V9PNP.DepMap.hypsOn d
    IO.println s!"{d}\n  axioms:  {axs}\n  restsOn: {r}\n  hypsOn:  {h}"
