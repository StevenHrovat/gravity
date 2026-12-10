/- Export the theorem/definition dependency DAG of the project, reachable from the v9 declarations.
   Run: lake env lean scripts/ExportDAG.lean   (writes dag/edges.tsv and dag/nodes.tsv) -/
import V9BSD
open Lean

def projectRoots : List Name := [`V9BSD, `ProofPhase, `Arsenal, `ArsenalCore]

/-- Compiler/elaborator helpers hang off their parent: `foo.match_1`, `foo.proof_2`, `foo.eq_3`, `foo._private...`. -/
def isAuxComponent (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" || s.startsWith "_"
  | _ => false

def userFacing (n : Name) : Name := Id.run do
  let mut n := privateToUserName n
  while (n.isInternal || isAuxComponent n) && !n.isAnonymous do
    n := n.getPrefix
  return n

def inProject (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    projectRoots.any (·.isPrefixOf m) && !(`V9BSD.DepMap).isPrefixOf m
  | none => false

/-- Direct project dependencies of `c`, looking through compiler auxiliaries (which are not nodes). -/
partial def directDeps (env : Environment) (c : Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[]
  if let some info := env.find? c then
    stack := info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  while !stack.isEmpty do
    let d := stack.back!
    stack := stack.pop
    if seen.contains d then continue
    seen := seen.insert d
    if !inProject env d then continue
    let u := userFacing d
    if u != d || d.isInternal || isAuxComponent d then
      -- auxiliary: look through it
      if let some info := env.find? d then
        stack := stack ++ info.type.getUsedConstants ++
          ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      if u != userFacing c && inProject env u then out := out.insert u
    else if d != c then out := out.insert d
  return out

#eval show CoreM Unit from do
  let env ← getEnv
  let starts := env.constants.toList.filterMap fun (n, _) =>
    if (`V9BSD).isPrefixOf n && inProject env n && userFacing n == n && !n.isInternal && !isAuxComponent n then some n else none
  let mut seen : NameSet := {}
  let mut stack := starts.toArray
  let mut edges : Array (Name × Name) := #[]
  let mut nodes : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    nodes := nodes.push c
    for d in (directDeps env c).toList do
      edges := edges.push (c, d)
      unless seen.contains d do stack := stack.push d
  let kind (c : Name) : String :=
    match env.find? c with
    | some (.thmInfo _) => "theorem" | some (.defnInfo _) => "def" | some (.inductInfo _) => "inductive"
    | some (.ctorInfo _) => "ctor" | some (.recInfo _) => "rec" | some (.opaqueInfo _) => "opaque"
    | some (.axiomInfo _) => "AXIOM" | _ => "other"
  let modOf (c : Name) : String := match env.getModuleIdxFor? c with
    | some i => toString env.header.moduleNames[i.toNat]! | none => "?"
  IO.FS.writeFile "dag/nodes.tsv" (String.intercalate "\n" (nodes.toList.map fun c => s!"{c}\t{kind c}\t{modOf c}") ++ "\n")
  IO.FS.writeFile "dag/edges.tsv" (String.intercalate "\n" (edges.toList.map fun (a, b) => s!"{a}\t{b}") ++ "\n")
  IO.println s!"nodes {nodes.size}, edges {edges.size}"
