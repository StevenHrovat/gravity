/-
GUID v9 / Poincare-SU(N): the dependency map. Which named hypothesis does each conclusion rest on?
Released under Apache 2.0.
-/
import V9POINCARE.Card
import Lean

/-!
# Dependency map

Two checks per declaration, both at build time, output to `depmap.log`:

* **`restsOn`** (adapted from google-deepmind/formal-conjectures PR #8340): every `sorry`'d declaration
  reached, plus `native` and every axiom beyond `propext`, `Classical.choice`, `Quot.sound`. Must be
  empty everywhere.
* **`hypsOn`**: the named hypotheses (registry `named`) in a declaration's binder types -- exactly what a
  caller must supply. The open steps and external theorems enter only this way, never as axioms.
-/

namespace V9POINCARE.DepMap
open Lean Meta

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
  [(``V9POINCARE.RigidityData.Rigid, "the rigidity claim; the card's open step = its conclusion (card_open_iff_concl)"),
   (``V9POINCARE.Card.G2Rigidity, "open: A.5r, G2 is rigid (whether its normal invariant is onto Z/2)"),
   (``V9POINCARE.Card.SUNOddGe5Open, "open: A.3j/A.3k, the surgery obstruction in L = Z for odd N >= 5"),
   (``V9POINCARE.Card.G2Surgery, "external: Kreck-Lueck Thm 1.1 with |S^top(G2)| = 2 (A.5p); surgery, not in Mathlib"),
   (``V9POINCARE.Card.SUNRigidLe3, "external: Wang 1810.08478 Cor 1.2 (N=3); Perelman+TOP=DIFF (N=2)"),
   (``V9POINCARE.Card.SUNNotRigidEvenGe4, "external: surgery, H^8(SU(N);Q) != 0 (A.3j), even N >= 4"),
   (``V9POINCARE.Card.Sp2StronglyRigid, "external: A.5j, Sp(2)=Spin(5) strongly rigid (|S^top| = 1)"),
   (``V9POINCARE.Perelman, "external: Perelman 2002-2003, the 3-manifold Poincare conjecture (anchor)"),
   (``V9POINCARE.PoincareStatement, "Perelman's theorem (the statement); accepted, not formalised"),
   (``V9POINCARE.Box.SharedGate, "the one assumption (X.64): the gate is shared across scales"),
   (``ProofPhase.API.OpenStep, "open-step label"),
   (``ProofPhase.API.External, "external-input label")]

def hypsOn (declName : Name) : MetaM (Array Name) := do
  let some info := (← getEnv).find? declName | return #[]
  forallTelescope info.type fun xs _ => do
    let mut out : Array Name := #[]
    for x in xs do
      let t ← inferType x
      for (n, _) in named do
        if t.getUsedConstants.contains n && !out.contains n then out := out.push n
    return out

end V9POINCARE.DepMap

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let decls := (env.constants.toList.filterMap fun (n, i) =>
    if (`V9POINCARE).isPrefixOf n && !(`V9POINCARE.DepMap).isPrefixOf n && !n.isInternal &&
      (match i with | .thmInfo _ => true | .defnInfo _ => true | _ => false) &&
      (env.getModuleIdxFor? n).isSome then some n else none).toArray.qsort Name.lt
  for d in decls do
    let axs := (← collectAxioms d).qsort Name.lt
    let r ← V9POINCARE.DepMap.restsOn d
    let h ← V9POINCARE.DepMap.hypsOn d
    IO.println s!"{d}\n  axioms:  {axs}\n  restsOn: {r}\n  hypsOn:  {h}"
