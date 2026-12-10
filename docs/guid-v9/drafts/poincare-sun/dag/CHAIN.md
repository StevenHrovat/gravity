# Dependency chain of the GUID v9 Poincare-SU(N) project (theorem layer)

Nodes: 51 (theorems and hand-written definitions reachable from `V9POINCARE`, compiler-generated structure machinery contracted). Direct edges: 142. After transitive reduction: 73. Edges implied by a longer path: 69 (networkx agrees).

An edge `a -> b` means the statement or proof of `a` mentions `b` directly. A redundant edge is a direct mention also reached through a longer chain; it is a candidate shortcut to inspect, not proof that the mention can be deleted (the longer chain may pass through statements that do not supply what the direct mention supplies).

## Reduced chain (every edge not implied by a longer path)

```
V9POINCARE.Box.Hom -> V9POINCARE.Box
V9POINCARE.Box.Hom.fac_eq -> V9POINCARE.Box.Hom
V9POINCARE.Box.Hom.iterate_comm -> V9POINCARE.Box.Hom.step_comm
V9POINCARE.Box.Hom.step_comm -> V9POINCARE.Box.Hom
V9POINCARE.Box.correct_hom -> V9POINCARE.Box.Hom.fac_eq
V9POINCARE.Box.correct_hom -> V9POINCARE.Marker
V9POINCARE.Box.dmpComplete_hom -> V9POINCARE.Box.Hom.iterate_comm
V9POINCARE.Box.dmpComplete_hom -> V9POINCARE.Box.correct_hom
V9POINCARE.Box.onebox_certificate -> V9POINCARE.Box
V9POINCARE.Box.onebox_certificate -> V9POINCARE.Marker
V9POINCARE.Box.scale_certificate -> ProofPhase.API.OpenStep
V9POINCARE.Box.scale_certificate -> V9POINCARE.Box.dmpComplete_hom
V9POINCARE.Box.selfMarked_complete -> V9POINCARE.Box
V9POINCARE.Box.selfMarked_complete -> V9POINCARE.Marker
V9POINCARE.Box.sharedGate_self -> V9POINCARE.Box.Hom
V9POINCARE.Box.sharedGate_self -> V9POINCARE.Marker
V9POINCARE.Card.G2Rigidity -> ProofPhase.API.OpenStep
V9POINCARE.Card.G2Surgery -> ProofPhase.API.External
V9POINCARE.Card.SUNNotRigidEvenGe4 -> ProofPhase.API.External
V9POINCARE.Card.SUNNotRigidEvenGe4 -> V9POINCARE.RigidityData
V9POINCARE.Card.SUNOddGe5Open -> ProofPhase.API.OpenStep
V9POINCARE.Card.SUNOddGe5Open -> V9POINCARE.RigidityData
V9POINCARE.Card.SUNRigidLe3 -> ProofPhase.API.External
V9POINCARE.Card.SUNRigidLe3 -> V9POINCARE.RigidityData
V9POINCARE.Card.Sp2StronglyRigid -> ProofPhase.API.External
V9POINCARE.Card.Sp2StronglyRigid -> V9POINCARE.RigidityData
V9POINCARE.Card.card_open_iff_concl -> V9POINCARE.Card.problem
V9POINCARE.Card.card_sharing_iff_rigid -> V9POINCARE.RigidityData.sharing_iff_rigid_selfBox
V9POINCARE.Card.g2Data -> V9POINCARE.twoPoint
V9POINCARE.Card.g2_not_shared_of_not_rigid -> V9POINCARE.Card.g2_rigid_of_one_assumption
V9POINCARE.Card.g2_rigid_iff_complete -> V9POINCARE.Card.G2Surgery
V9POINCARE.Card.g2_rigid_iff_complete -> V9POINCARE.Card.g2Data
V9POINCARE.Card.g2_rigid_iff_complete -> V9POINCARE.RigidityData.box_complete_iff
V9POINCARE.Card.g2_rigid_iff_complete -> V9POINCARE.twoPoint_rigid_iff
V9POINCARE.Card.g2_rigid_of_one_assumption -> V9POINCARE.Card.G2Surgery
V9POINCARE.Card.g2_rigid_of_one_assumption -> V9POINCARE.Card.g2Data
V9POINCARE.Card.g2_rigid_of_one_assumption -> V9POINCARE.RigidityData.rigid_of_shared
V9POINCARE.Card.g2_rigid_of_one_assumption -> V9POINCARE.twoPoint_rigid_iff
V9POINCARE.Card.g2_rigid_of_openStep -> V9POINCARE.Card.G2Rigidity
V9POINCARE.Card.g2_rigid_of_openStep -> V9POINCARE.Card.G2Surgery
V9POINCARE.Card.problem -> ProofPhase.API.Problem
V9POINCARE.Card.problem -> V9POINCARE.RigidityData.box_complete_iff
V9POINCARE.Card.rigid_of_subsingleton -> V9POINCARE.RigidityData
V9POINCARE.Card.sp2_rigid -> V9POINCARE.Card.Sp2StronglyRigid
V9POINCARE.Card.sp2_rigid -> V9POINCARE.Card.rigid_of_subsingleton
V9POINCARE.Card.suN_dichotomy -> V9POINCARE.Card.SUNNotRigidEvenGe4
V9POINCARE.Card.suN_dichotomy -> V9POINCARE.Card.SUNRigidLe3
V9POINCARE.Marker.inside.elim -> V9POINCARE.Marker
V9POINCARE.Marker.ofNat_ctorIdx -> V9POINCARE.Marker
V9POINCARE.Marker.outside.elim -> V9POINCARE.Marker
V9POINCARE.Perelman -> ProofPhase.API.External
V9POINCARE.Perelman -> V9POINCARE.PoincareStatement
V9POINCARE.RigidityData.box_complete_iff -> V9POINCARE.RigidityData.box_correct_iff
V9POINCARE.RigidityData.box_complete_iff -> V9POINCARE.RigidityData.box_iterate
V9POINCARE.RigidityData.box_complete_iff -> V9POINCARE.RigidityData.enum_surjective
V9POINCARE.RigidityData.box_correct_iff -> V9POINCARE.Box
V9POINCARE.RigidityData.box_correct_iff -> V9POINCARE.Marker
V9POINCARE.RigidityData.box_correct_iff -> V9POINCARE.RigidityData
V9POINCARE.RigidityData.box_iterate -> V9POINCARE.Box
V9POINCARE.RigidityData.box_iterate -> V9POINCARE.Marker
V9POINCARE.RigidityData.box_iterate -> V9POINCARE.RigidityData
V9POINCARE.RigidityData.enum_surjective -> V9POINCARE.RigidityData
V9POINCARE.RigidityData.not_shared_of_not_rigid -> V9POINCARE.RigidityData.rigid_of_shared
V9POINCARE.RigidityData.rigid_of_shared -> V9POINCARE.Box.scale_certificate
V9POINCARE.RigidityData.rigid_of_shared -> V9POINCARE.RigidityData.box_complete_iff
V9POINCARE.RigidityData.sharing_iff_rigid_selfBox -> V9POINCARE.Box.sharedGate_self
V9POINCARE.RigidityData.sharing_iff_rigid_selfBox -> V9POINCARE.RigidityData.sharing_implies_rigid
V9POINCARE.RigidityData.sharing_implies_rigid -> V9POINCARE.RigidityData.rigid_of_shared
V9POINCARE.exists_not_rigid -> V9POINCARE.twoPoint_rigid_iff
V9POINCARE.instDecidableEqMarker -> V9POINCARE.Marker.ofNat_ctorIdx
V9POINCARE.poincare_of_perelman -> V9POINCARE.Perelman
V9POINCARE.twoPoint -> V9POINCARE.RigidityData
V9POINCARE.twoPoint_rigid_iff -> V9POINCARE.twoPoint
```

## Redundant direct edges starting in V9POINCARE

| from | to | implied via |
|---|---|---|
| `V9POINCARE.Box.Hom.fac_eq` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Box.Hom.iterate_comm` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Box.Hom.iterate_comm` | `V9POINCARE.Box.Hom` | `V9POINCARE.Box.Hom.step_comm` |
| `V9POINCARE.Box.Hom.step_comm` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Box.correct_hom` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Box.correct_hom` | `V9POINCARE.Box.Hom` | `V9POINCARE.Box.Hom.fac_eq` |
| `V9POINCARE.Box.dmpComplete_hom` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Box.dmpComplete_hom` | `V9POINCARE.Box.Hom` | `V9POINCARE.Box.Hom.iterate_comm` |
| `V9POINCARE.Box.dmpComplete_hom` | `V9POINCARE.Marker` | `V9POINCARE.Box.correct_hom` |
| `V9POINCARE.Box.scale_certificate` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Box.scale_certificate` | `V9POINCARE.Box.Hom` | `V9POINCARE.Box.dmpComplete_hom` |
| `V9POINCARE.Box.scale_certificate` | `V9POINCARE.Marker` | `V9POINCARE.Box.dmpComplete_hom` |
| `V9POINCARE.Box.sharedGate_self` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Card.card_open_iff_concl` | `ProofPhase.API.Problem` | `V9POINCARE.Card.problem` |
| `V9POINCARE.Card.card_open_iff_concl` | `V9POINCARE.Box` | `V9POINCARE.Card.problem` |
| `V9POINCARE.Card.card_open_iff_concl` | `V9POINCARE.Marker` | `V9POINCARE.Card.problem` |
| `V9POINCARE.Card.card_open_iff_concl` | `V9POINCARE.RigidityData` | `V9POINCARE.Card.problem` |
| `V9POINCARE.Card.card_open_iff_concl` | `V9POINCARE.RigidityData.box_complete_iff` | `V9POINCARE.Card.problem` |
| `V9POINCARE.Card.card_sharing_iff_rigid` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Card.card_sharing_iff_rigid` | `V9POINCARE.Box.Hom` | `V9POINCARE.RigidityData.sharing_iff_rigid_selfBox` |
| `V9POINCARE.Card.card_sharing_iff_rigid` | `V9POINCARE.Marker` | `V9POINCARE.RigidityData.sharing_iff_rigid_selfBox` |
| `V9POINCARE.Card.card_sharing_iff_rigid` | `V9POINCARE.RigidityData` | `V9POINCARE.RigidityData.sharing_iff_rigid_selfBox` |
| `V9POINCARE.Card.g2Data` | `V9POINCARE.RigidityData` | `V9POINCARE.twoPoint` |
| `V9POINCARE.Card.g2_not_shared_of_not_rigid` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Card.g2_not_shared_of_not_rigid` | `V9POINCARE.Box.Hom` | `V9POINCARE.Card.g2_rigid_of_one_assumption` |
| `V9POINCARE.Card.g2_not_shared_of_not_rigid` | `V9POINCARE.Card.G2Surgery` | `V9POINCARE.Card.g2_rigid_of_one_assumption` |
| `V9POINCARE.Card.g2_not_shared_of_not_rigid` | `V9POINCARE.Card.g2Data` | `V9POINCARE.Card.g2_rigid_of_one_assumption` |
| `V9POINCARE.Card.g2_not_shared_of_not_rigid` | `V9POINCARE.Marker` | `V9POINCARE.Card.g2_rigid_of_one_assumption` |
| `V9POINCARE.Card.g2_not_shared_of_not_rigid` | `V9POINCARE.RigidityData` | `V9POINCARE.Card.g2Data` |
| `V9POINCARE.Card.g2_rigid_iff_complete` | `V9POINCARE.Box` | `V9POINCARE.RigidityData.box_complete_iff` |
| `V9POINCARE.Card.g2_rigid_iff_complete` | `V9POINCARE.Marker` | `V9POINCARE.RigidityData.box_complete_iff` |
| `V9POINCARE.Card.g2_rigid_iff_complete` | `V9POINCARE.RigidityData` | `V9POINCARE.Card.g2Data` |
| `V9POINCARE.Card.g2_rigid_iff_complete` | `V9POINCARE.twoPoint` | `V9POINCARE.Card.g2Data` |
| `V9POINCARE.Card.g2_rigid_of_one_assumption` | `ProofPhase.API.OpenStep` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.Card.g2_rigid_of_one_assumption` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.Card.g2_rigid_of_one_assumption` | `V9POINCARE.Box.Hom` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.Card.g2_rigid_of_one_assumption` | `V9POINCARE.Marker` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.Card.g2_rigid_of_one_assumption` | `V9POINCARE.RigidityData` | `V9POINCARE.Card.g2Data` |
| `V9POINCARE.Card.g2_rigid_of_one_assumption` | `V9POINCARE.twoPoint` | `V9POINCARE.Card.g2Data` |
| `V9POINCARE.Card.problem` | `V9POINCARE.Box` | `V9POINCARE.RigidityData.box_complete_iff` |
| `V9POINCARE.Card.problem` | `V9POINCARE.Marker` | `V9POINCARE.RigidityData.box_complete_iff` |
| `V9POINCARE.Card.problem` | `V9POINCARE.RigidityData` | `V9POINCARE.RigidityData.box_complete_iff` |
| `V9POINCARE.Card.sp2_rigid` | `V9POINCARE.RigidityData` | `V9POINCARE.Card.Sp2StronglyRigid` |
| `V9POINCARE.Card.suN_dichotomy` | `V9POINCARE.RigidityData` | `V9POINCARE.Card.SUNNotRigidEvenGe4` |
| `V9POINCARE.RigidityData.box_complete_iff` | `V9POINCARE.Box` | `V9POINCARE.RigidityData.box_correct_iff` |
| `V9POINCARE.RigidityData.box_complete_iff` | `V9POINCARE.Marker` | `V9POINCARE.RigidityData.box_correct_iff` |
| `V9POINCARE.RigidityData.box_complete_iff` | `V9POINCARE.RigidityData` | `V9POINCARE.RigidityData.box_correct_iff` |
| `V9POINCARE.RigidityData.not_shared_of_not_rigid` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.RigidityData.not_shared_of_not_rigid` | `V9POINCARE.Box.Hom` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.RigidityData.not_shared_of_not_rigid` | `V9POINCARE.Marker` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.RigidityData.not_shared_of_not_rigid` | `V9POINCARE.RigidityData` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.RigidityData.rigid_of_shared` | `ProofPhase.API.OpenStep` | `V9POINCARE.Box.scale_certificate` |
| `V9POINCARE.RigidityData.rigid_of_shared` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.RigidityData.rigid_of_shared` | `V9POINCARE.Box.Hom` | `V9POINCARE.Box.scale_certificate` |
| `V9POINCARE.RigidityData.rigid_of_shared` | `V9POINCARE.Marker` | `V9POINCARE.Box.scale_certificate` |
| `V9POINCARE.RigidityData.rigid_of_shared` | `V9POINCARE.RigidityData` | `V9POINCARE.RigidityData.box_complete_iff` |
| `V9POINCARE.RigidityData.sharing_iff_rigid_selfBox` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.RigidityData.sharing_iff_rigid_selfBox` | `V9POINCARE.Box.Hom` | `V9POINCARE.Box.sharedGate_self` |
| `V9POINCARE.RigidityData.sharing_iff_rigid_selfBox` | `V9POINCARE.Marker` | `V9POINCARE.Box.sharedGate_self` |
| `V9POINCARE.RigidityData.sharing_iff_rigid_selfBox` | `V9POINCARE.RigidityData` | `V9POINCARE.RigidityData.sharing_implies_rigid` |
| `V9POINCARE.RigidityData.sharing_implies_rigid` | `V9POINCARE.Box` | `V9POINCARE.Box.Hom` |
| `V9POINCARE.RigidityData.sharing_implies_rigid` | `V9POINCARE.Box.Hom` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.RigidityData.sharing_implies_rigid` | `V9POINCARE.Marker` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.RigidityData.sharing_implies_rigid` | `V9POINCARE.RigidityData` | `V9POINCARE.RigidityData.rigid_of_shared` |
| `V9POINCARE.exists_not_rigid` | `V9POINCARE.RigidityData` | `V9POINCARE.twoPoint` |
| `V9POINCARE.exists_not_rigid` | `V9POINCARE.twoPoint` | `V9POINCARE.twoPoint_rigid_iff` |
| `V9POINCARE.instDecidableEqMarker` | `V9POINCARE.Marker` | `V9POINCARE.Marker.ofNat_ctorIdx` |
| `V9POINCARE.poincare_of_perelman` | `V9POINCARE.PoincareStatement` | `V9POINCARE.Perelman` |
| `V9POINCARE.twoPoint_rigid_iff` | `V9POINCARE.RigidityData` | `V9POINCARE.twoPoint` |

All 69 redundant edges (including the copied D6 modules): `dag/layer-redundant.tsv`.
