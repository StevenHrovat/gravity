/-
GUID v9 / Yang-Mills, part 5: the dependency map. Which named hypothesis does each conclusion rest on?
Released under Apache 2.0.
-/
import V9YM.Card
import V9YM.Grid
import V9YM.GridSum
import V9YM.ShellBox
import V9YM.Twist
import V9YM.Toy
import V9YM.Relations
import ProofPhase.Unified.JoinLoss
import Lean

/-!
# Dependency map

Two checks per declaration, both run at build time, output in `depmap.log`:

* **`restsOn`** (adapted from google-deepmind/formal-conjectures PR #8340, as in `pnp-work/LMeta000`): every `sorry`'d
  declaration reached, plus `native` and every axiom beyond `propext`, `Classical.choice`, `Quot.sound`. In this project
  it must be empty everywhere: nothing is closed by `sorry` or an axiom.
* **`hypsOn`** (new here): the D6 form layer keeps open steps as *hypotheses*, so `restsOn` cannot see them. `hypsOn d`
  lists the named hypotheses (from the registry `named`) that occur in the binder types of `d`'s statement, i.e. exactly
  what a caller must supply. The registry is the open steps and quantitative inputs of D6 Part III/X for Yang-Mills.
-/

namespace V9YM.DepMap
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

/-- The named hypotheses of D6 Part III/X for Yang-Mills, with their status in D6. -/
def named : List (Name × String) :=
  [(``ProofPhase.Unified.HandoverSide, "open (X.57)"),
   (``ProofPhase.Unified.HandoverSideRunning, "open (X.57)"),
   (``ProofPhase.Unified.RemnantMass, "open uniformly in the cutoff (X.57b)"),
   (``ProofPhase.Unified.SeamDefect, "proved only under a per-configuration floor (strong coupling)"),
   (``ProofPhase.Unified.YMOneBox, "open (O1, III.5.6), the D6 card's slot"),
   (``V9YM.PathDominated, "identification for the Wilson measure, open (v9.21)"),
   (``V9YM.InfluenceByPaths, "identification for the Wilson measure, open (v9.21)"),
   (``V9YM.PathSumBelow, "numeric path sum (closed in 1D; grid via GridPathSum)"),
   (``V9YM.FineStructureByPaths, "identification, FineOneBox's structural part, open (v9.24)"),
   (``V9YM.GridPathSum, "the grid lemma, closed at explicit constants (gridPathSum_closed, v9.28)"),
   (``V9YM.WilsonShellBound, "shell influence bound on the actual Wilson box law, open (v9.35)"),
   (``V9YM.WilsonShellByPaths, "shell influence by paths, cubes, open (v9.36)"),
   (``V9YM.WilsonShellByPathsAll, "shell part of FineStructureByPaths, all boxes, open (v9.34)"),
   (``ProofPhase.OneBox2.WilsonOneBox, "open (D6 OneBox2, FineOneBox with the actual box law)"),
   (``ProofPhase.OneBox.FineOneBox, "open (O1 in D6's Lean form, III.5.9)"),
   (``ProofPhase.Unified.ElectricSide, "open (JoinLoss split)"),
   (``ProofPhase.Unified.JoinLoss, "open (JoinLoss split)"),
   (``ProofPhase.API.OpenStep, "open-step label")]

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

end V9YM.DepMap

open Lean Meta in
#eval show MetaM Unit from do
  let decls : Array Name := #[
    ``V9YM.handoverSideRunning_univ_iff, ``V9YM.handoverSide_iff_forall_running,
    ``V9YM.handoverSideRunning_anti, ``V9YM.handoverSideRunning_empty, ``V9YM.handoverSide_mono_factor,
    ``V9YM.handoverSide_cutoff_restrict,
    ``V9YM.ratio_le_of_cert, ``V9YM.cert_of_ratio_le, ``V9YM.exp_neg_three_log, ``V9YM.log_lt_three_log,
    ``V9YM.three_boxes_seam_num', ``V9YM.slabRatio_le, ``V9YM.card_open_of_handoverSide,
    ``V9YM.card_concl_of_handoverSide, ``V9YM.boxRatio_le, ``V9YM.card_open_of_handoverSide_seam,
    ``V9YM.card_concl_of_handoverSide_seam,
    ``V9YM.sec0N_ordered, ``V9YM.secN_ordered, ``V9YM.norm_secN_ordered, ``V9YM.cert_ordered_iff,
    ``V9YM.threshold_eq, ``V9YM.handoverSide_ordered_iff, ``V9YM.handoverSide_uniform, ``V9YM.frozen_separates,
    ``V9YM.card, ``V9YM.card_holds,
    ``V9YM.hasSum_tail, ``V9YM.tail_mono, ``V9YM.oneBoxSum_of_paths, ``V9YM.sum_le_shells,
    ``V9YM.d_mul_rho_lt_one, ``V9YM.pathDominated_of_handoverSide, ``V9YM.oneBoxSum_of_handoverSide,
    ``V9YM.chain_shell_card, ``V9YM.exp_half_le, ``V9YM.rho_le, ``V9YM.chain_pathSumBelow,
    ``V9YM.chain_oneBoxSum_of_handoverSide, ``V9YM.fineOneBox_of_paths, ``V9YM.cube_pathSum_le, ``V9YM.depth_le, ``V9YM.boxReach_cube_le,
    ``V9YM.sum_cyc_le, ``V9YM.hy_num, ``V9YM.cube_pathSumBelow, ``V9YM.univ_pathSumBelow, ``V9YM.box_exists,
    ``V9YM.gridPathSum_closed, ``V9YM.fineOneBox_of_handoverSide_identification, ``V9YM.rho_ge, ``V9YM.cyc_one_eq,
    ``V9YM.siteDist_single, ``V9YM.not_pathSumBelow_single,
    ``V9YM.cyc_le_natAbs, ``V9YM.mul_cyc_block_le, ``V9YM.cyc_le_mul_cyc_block, ``V9YM.cellGeometry_blockCell,
    ``V9YM.gaugeSpec_congr, ``V9YM.wilsonBoxSpec_influence_zero, ``V9YM.blockCell_influence_zero,
    ``V9YM.fineStructureByPaths_of_shell, ``V9YM.shell_sub_cubeX, ``V9YM.cube_shell_oneBoxSum,
    ``V9YM.fineOneBox_of_shellBound, ``V9YM.fineOneBox_of_shellBound_linear, ``V9YM.isInfluenceBoundOn_mono, ``V9YM.sum_tail_le, ``V9YM.shellBound_of_paths,
    ``V9YM.fineOneBox_of_handoverSide_shellPaths, ``V9YM.secN_two, ``V9YM.sec0N_two, ``V9YM.twistMean_influence,
    ``V9YM.chain_twistMean_influence,
    ``ProofPhase.OneBox2.wilsonBoxSpec_covariant, ``ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox,
    ``ProofPhase.Unified.handoverSide_iff, ``ProofPhase.Unified.handoverSideRunning_of_handoverSide,
    ``ProofPhase.Unified.O1_slab_of_handover, ``ProofPhase.Unified.O1_box_of_handover_seam,
    ``ProofPhase.Unified.O1_box_of_floors, ``ProofPhase.Unified.O1_slab_running,
    ``ProofPhase.Unified.O1_box_running, ``ProofPhase.Unified.ymOneBox_of_split,
    ``ProofPhase.API.YangMills.problem]
  for d in decls do
    let axs := (← collectAxioms d).qsort Name.lt
    let r ← V9YM.DepMap.restsOn d
    let h ← V9YM.DepMap.hypsOn d
    IO.println s!"{d}\n  axioms:  {axs}\n  restsOn: {r}\n  hypsOn:  {h}"
