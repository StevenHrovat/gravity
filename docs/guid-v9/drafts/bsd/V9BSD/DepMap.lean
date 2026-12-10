/-
GUID v9 / BSD: the dependency map. Which named hypothesis does each conclusion rest on?
Released under Apache 2.0.
-/
import V9BSD.Faithful
import V9BSD.LedgerBreak
import V9BSD.Card
import V9BSD.Curves
import Lean

/-!
# Dependency map

Two checks per declaration, both run at build time, output in `depmap.log`:

* **`restsOn`** (adapted from google-deepmind/formal-conjectures PR #8340, as in `pnp-work/LMeta000`): every `sorry`'d
  declaration reached, plus `native` and every axiom beyond `propext`, `Classical.choice`, `Quot.sound`. In this project
  it must be empty everywhere: nothing is closed by `sorry` or an axiom.
* **`hypsOn`** (new here): the D6 form layer keeps open steps as *hypotheses*, so `restsOn` cannot see them. `hypsOn d`
  lists the named hypotheses (from the registry `named`) that occur in the binder types of `d`'s statement, i.e. exactly
  what a caller must supply. The registry is the open steps and external inputs of the BSD card and of D6 Part VII.
-/

namespace V9BSD.DepMap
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

/-- The named hypotheses of the BSD card and of D6 Part VII used here, with their status. -/
def named : List (Name × String) :=
  [(``V9BSD.Card.HighOrderBSD, "open: the card's open step (order n >= 2 gives rank n)"),
   (``V9BSD.Card.RankLeOrderHigh, "open: half 1, rank <= order for order >= 2"),
   (``V9BSD.Card.PointsFromZero, "open: half 2, n independent points from a zero of order n >= 2"),
   (``Arsenal.BSD.BSDStatement, "open: BSD (rank part) itself, IM/D6 form (VII.3.5a, VII.5.1)"),
   (``V9BSD.FC.WeakBSD, "open: formal-conjectures' weak BSD (copied definition)"),
   (``V9BSD.Card.GrossZagierKolyvagin, "external: Gross-Zagier 1986 + Kolyvagin 1988-90 + modularity"),
   (``Arsenal.BSD.IsContinuation, "external over Q: modularity (continuation to re s > a, a < 1)"),
   (``V9BSD.EntireContinuation, "external over Q: modularity (entire continuation); open over other number fields"),
   (``V9BSD.MordellWeil, "external: Mordell-Weil (not in Mathlib)"),
   (``Arsenal.BSD.Hasse, "external: Hasse's bound at every prime (not in Mathlib)"),
   (``Arsenal.BSD.FunctionalEquation, "external over Q: functional equation (modularity + Hecke)"),
   (``ProofPhase.API.BSD.EulerData, "prime data; Hasse for them is an External field"),
   (``ProofPhase.API.BSD.LedgerInput, "D6's ledger input; its Goldfeld slot is not tied to the curve (see LedgerBreak)"),
   (``V9BSD.Card.Input, "the v9 card's input: carries the external slots cont (modularity), hasse, gzk"),
   (``V9BSD.Ledger.TiedLedgerInput, "the fixed ledger input: carries modularity, Hasse and Goldfeld for the curve's own counts"),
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

end V9BSD.DepMap

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let decls := (env.constants.toList.filterMap fun (n, i) =>
    if (`V9BSD).isPrefixOf n && !(`V9BSD.DepMap).isPrefixOf n && !n.isInternal &&
      (match i with | .thmInfo _ => true | .defnInfo _ => true | _ => false) &&
      (env.getModuleIdxFor? n).isSome then some n else none).toArray.qsort Name.lt
  for d in decls do
    let axs := (← collectAxioms d).qsort Name.lt
    let r ← V9BSD.DepMap.restsOn d
    let h ← V9BSD.DepMap.hypsOn d
    IO.println s!"{d}\n  axioms:  {axs}\n  restsOn: {r}\n  hypsOn:  {h}"
