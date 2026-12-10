/-
GUID v9 / Hodge: the dependency map. Which named hypothesis does each conclusion rest on?
Released under Apache 2.0.
-/
import V9Hodge.Card
import Lean

/-!
# Dependency map

Two checks per declaration, both run at build time, output in `depmap.log`:

* **`restsOn`** (adapted from google-deepmind/formal-conjectures PR #8340): every `sorry`'d
  declaration reached, plus `native` and every axiom beyond `propext`, `Classical.choice`,
  `Quot.sound`. It must be empty everywhere here.
* **`hypsOn`**: the named hypotheses (registry `named`) in the binder types of a declaration's
  statement. The open steps and external theorems of the Hodge card enter only this way, never as
  axioms.
-/

namespace V9Hodge.DepMap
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

/-- The named hypotheses of this paper, with their status. -/
def named : List (Name × String) :=
  [(``ProofPhase.API.Hodge.HodgeConjecture, "open: the card's open step (every rational (p,p) class is algebraic); open for p >= 2"),
   (``V9Hodge.HodgeInclusion, "open: = HodgeConjecture (hodge <= alg)"),
   (``ProofPhase.API.Hodge.StandardHodge, "open: Hodge standard conjecture over F_q (Grothendieck 1969); theorem for surfaces"),
   (``ProofPhase.API.Hodge.IntegralHodge, "false: the integral Hodge conjecture (Atiyah-Hirzebruch 1962)"),
   (``ProofPhase.Hodge.HodgeIndex, "classical/open: the Hodge index property (theorem over C and for surfaces)"),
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

end V9Hodge.DepMap

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let decls := (env.constants.toList.filterMap fun (n, i) =>
    if (`V9Hodge).isPrefixOf n && !(`V9Hodge.DepMap).isPrefixOf n && !n.isInternal &&
      (match i with | .thmInfo _ => true | .defnInfo _ => true | _ => false) &&
      (env.getModuleIdxFor? n).isSome then some n else none).toArray.qsort Name.lt
  for d in decls do
    let axs := (← collectAxioms d).qsort Name.lt
    let r ← V9Hodge.DepMap.restsOn d
    let h ← V9Hodge.DepMap.hypsOn d
    IO.println s!"{d}\n  axioms:  {axs}\n  restsOn: {r}\n  hypsOn:  {h}"
