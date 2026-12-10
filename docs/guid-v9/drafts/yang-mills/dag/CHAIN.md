# Dependency chain of the GUID v9 Yang-Mills project (theorem layer)

Nodes: 431 (theorems and hand-written definitions reachable from `V9YM`, compiler-generated structure machinery contracted). Direct edges: 1919. After transitive reduction: 906. Edges implied by a longer path: 1013 (networkx agrees).

An edge `a -> b` means the statement or proof of `a` mentions `b` directly. A redundant edge is a direct mention also reached through a longer chain; it is a candidate shortcut to inspect, not proof that the mention can be deleted (the longer chain may pass through statements that do not supply what the direct mention supplies).

## Reduced chain (every edge not implied by a longer path)

```
AreaLaw.Concrete.continuous_gaugeReTr -> gaugeReTr
AreaLaw.Concrete.haarProbability -> AreaLaw.Concrete.isProbabilityMeasure_haarMeasure_top
AreaLaw.Concrete.haarProbability -> HasHaarProbability
AreaLaw.Concrete.instCompactSpaceSU2 -> AreaLaw.Concrete.SU2
AreaLaw.Concrete.instCompactSpaceSU2 -> AreaLaw.Concrete.isCompact_SU2
AreaLaw.Concrete.instFintypeLatticeLink -> AreaLaw.Concrete.linkEquiv
AreaLaw.Concrete.instFintypeLatticePlaquette -> AreaLaw.Concrete.plaqEquiv
AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat -> AreaLaw.Concrete.SU2
AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat -> HasGaugeTrace
AreaLaw.Concrete.instHasHaarProbabilitySU2 -> AreaLaw.Concrete.haarProbability
AreaLaw.Concrete.instHasHaarProbabilitySU2 -> AreaLaw.Concrete.instCompactSpaceSU2
AreaLaw.Concrete.instHasHaarProbabilitySU2 -> AreaLaw.Concrete.instIsTopologicalGroupSU2
AreaLaw.Concrete.instIsMulLeftInvariantSU2HaarG -> AreaLaw.Concrete.instHasHaarProbabilitySU2
AreaLaw.Concrete.instIsMulLeftInvariantSU2HaarG -> haarG
AreaLaw.Concrete.instIsTopologicalGroupSU2 -> AreaLaw.Concrete.SU2
AreaLaw.Concrete.instSecondCountableTopologySU2 -> AreaLaw.Concrete.SU2
AreaLaw.Concrete.instSecondCountableTopologySU2 -> AreaLaw.Concrete.instSecondCountableMatrix
AreaLaw.Concrete.isCompact_SU2 -> AreaLaw.Concrete.isCompact_unitaryGroup
AreaLaw.Concrete.linkEquiv -> FinLatticeSites
AreaLaw.Concrete.linkEquiv -> LatticeLink
AreaLaw.Concrete.measurable_xp -> AreaLaw.Concrete.continuous_gaugeReTr
AreaLaw.Concrete.measurable_xp -> xp
AreaLaw.Concrete.plaqEquiv -> FinLatticeSites
AreaLaw.Concrete.plaqEquiv -> LatticePlaquette.h_lt
GaugeConnection -> LatticeLink
GaugeTransform -> FinLatticeSites
HasHaarProbability.isProb -> HasHaarProbability
LatticePlaquette.h_lt -> LatticePlaquette
LinkDep -> GaugeConnection
OneScale.BM.bdd -> OneScale.BM
OneScale.BM.integrable -> OneScale.BM.bdd
OneScale.BM.integrable -> OneScale.BM.meas
OneScale.BM.meas -> OneScale.BM
OneScale.BM.mul -> OneScale.BM.bdd
OneScale.BM.mul -> OneScale.BM.meas
OneScale.BlockSpec.dlr -> OneScale.BM
OneScale.BlockSpec.dlr -> OneScale.BlockSpec
OneScale.BlockSpec.dlr -> OneScale.blockAvg
OneScale.BlockSpec.isProb -> OneScale.BlockSpec
OneScale.Gauge.PosWeight.lower -> OneScale.Gauge.PosWeight
OneScale.Gauge.PosWeight.meas -> OneScale.Gauge.PosWeight
OneScale.Gauge.PosWeight.upper -> OneScale.Gauge.PosWeight
OneScale.Gauge.abs_xp_le -> AreaLaw.Concrete.abs_re_trace_le_of_unitary
OneScale.Gauge.abs_xp_le -> HasHaarProbability
OneScale.Gauge.abs_xp_le -> xp
OneScale.Gauge.gaugeBlockSpec -> OneScale.Gauge.gaugeMeasure
OneScale.Gauge.gaugeBlockSpec -> OneScale.Gauge.plaqProd_pos
OneScale.Gauge.gaugeBlockSpec -> OneScale.Gauge.plaqProd_univ_eq
OneScale.Gauge.gaugeBlockSpec -> OneScale.Gauge.xp_splice_of_not_touching
OneScale.Gauge.gaugeBlockSpec -> OneScale.productBlockSpec
OneScale.Gauge.gaugeMeasure -> AreaLaw.Concrete.instFintypeLatticeLink
OneScale.Gauge.gaugeMeasure -> AreaLaw.Concrete.instFintypeLatticePlaquette
OneScale.Gauge.gaugeMeasure -> OneScale.Gauge.plaqProd
OneScale.Gauge.gaugeMeasure -> OneScale.weightMeasure
OneScale.Gauge.gaugeMeasure -> instIsProbabilityMeasureHaarG
OneScale.Gauge.gaugeSpec -> AreaLaw.Concrete.instFintypeLatticeLink
OneScale.Gauge.gaugeSpec -> OneScale.Gauge.plaqProd
OneScale.Gauge.gaugeSpec -> OneScale.Gauge.touching
OneScale.Gauge.gaugeSpec -> OneScale.locSpec
OneScale.Gauge.gaugeSpec -> haarG
OneScale.Gauge.isProbabilityMeasure_gaugeMeasure -> OneScale.Gauge.gaugeMeasure
OneScale.Gauge.isProbabilityMeasure_gaugeMeasure -> OneScale.Gauge.localWeight_plaqProd
OneScale.Gauge.isProbabilityMeasure_gaugeMeasure -> OneScale.LocalWeight.bm
OneScale.Gauge.isProbabilityMeasure_gaugeMeasure -> OneScale.isProbabilityMeasure_weightMeasure
OneScale.Gauge.isProbabilityMeasure_gaugeMeasure -> instDecidableEqLatticeLink
OneScale.Gauge.localWeight_plaqProd -> AreaLaw.Concrete.measurable_xp
OneScale.Gauge.localWeight_plaqProd -> OneScale.Gauge.PosWeight.lower
OneScale.Gauge.localWeight_plaqProd -> OneScale.Gauge.PosWeight.meas
OneScale.Gauge.localWeight_plaqProd -> OneScale.Gauge.PosWeight.upper
OneScale.Gauge.localWeight_plaqProd -> OneScale.Gauge.abs_xp_le
OneScale.Gauge.localWeight_plaqProd -> OneScale.Gauge.plaqProd
OneScale.Gauge.localWeight_plaqProd -> OneScale.LocalWeight
OneScale.Gauge.notTouching -> AreaLaw.Concrete.instFintypeLatticePlaquette
OneScale.Gauge.notTouching -> instDecidableEqLatticeLink
OneScale.Gauge.notTouching -> plaqLinks
OneScale.Gauge.plaqProd -> xp
OneScale.Gauge.plaqProd_pos -> AreaLaw.Concrete.instFintypeLatticeLink
OneScale.Gauge.plaqProd_pos -> OneScale.Gauge.localWeight_plaqProd
OneScale.Gauge.plaqProd_pos -> OneScale.LocalWeight.pos
OneScale.Gauge.plaqProd_pos -> instDecidableEqLatticeLink
OneScale.Gauge.plaqProd_univ_eq -> HasHaarProbability
OneScale.Gauge.plaqProd_univ_eq -> OneScale.Gauge.notTouching
OneScale.Gauge.plaqProd_univ_eq -> OneScale.Gauge.plaqProd
OneScale.Gauge.plaqProd_univ_eq -> OneScale.Gauge.touching
OneScale.Gauge.posWeight_exp -> OneScale.Gauge.PosWeight
OneScale.Gauge.touching -> AreaLaw.Concrete.instFintypeLatticePlaquette
OneScale.Gauge.touching -> instDecidableEqLatticeLink
OneScale.Gauge.touching -> plaqLinks
OneScale.Gauge.xp_splice_of_not_touching -> OneScale.splice_of_not_mem
OneScale.Gauge.xp_splice_of_not_touching -> instDecidableEqLatticeLink
OneScale.Gauge.xp_splice_of_not_touching -> plaquetteHolonomy_dependsOn
OneScale.Gauge.xp_splice_of_not_touching -> xp
OneScale.LinkDist.boundaryLinks_site -> LatticeLink
OneScale.LinkDist.boundaryLinks_site -> LatticePlaquette
OneScale.LinkDist.boundaryLinks_site -> LatticePlaquette.boundaryLinks.match_1
OneScale.LinkDist.boundaryLinks_site -> siteShift
OneScale.LinkDist.cyc_add_le -> OneScale.LinkDist.cyc
OneScale.LinkDist.cyc_eq_min -> OneScale.LinkDist.cyc
OneScale.LinkDist.cyc_le_siteDist -> OneScale.LinkDist.siteDist
OneScale.LinkDist.cyc_le_val -> OneScale.LinkDist.cyc_eq_min
OneScale.LinkDist.cyc_neg -> OneScale.LinkDist.cyc
OneScale.LinkDist.cyc_one_le -> OneScale.LinkDist.cyc_le_val
OneScale.LinkDist.cyc_sub_comm -> OneScale.LinkDist.cyc_neg
OneScale.LinkDist.cyc_sub_le_of_val_le -> OneScale.LinkDist.cyc_le_val
OneScale.LinkDist.cyc_sub_le_of_val_le -> OneScale.LinkDist.cyc_sub_comm
OneScale.LinkDist.cyc_sub_le_one_of_mem -> OneScale.LinkDist.cyc_neg
OneScale.LinkDist.cyc_sub_le_one_of_mem -> OneScale.LinkDist.cyc_one_le
OneScale.LinkDist.cyc_sub_le_one_of_mem -> OneScale.LinkDist.cyc_zero
OneScale.LinkDist.cyc_zero -> OneScale.LinkDist.cyc
OneScale.LinkDist.le_cyc -> OneScale.LinkDist.cyc_eq_min
OneScale.LinkDist.linkDist -> LatticeLink
OneScale.LinkDist.linkDist -> OneScale.LinkDist.siteDist
OneScale.LinkDist.linkDist_le_one_of_plaq -> OneScale.LinkDist.boundaryLinks_site
OneScale.LinkDist.linkDist_le_one_of_plaq -> OneScale.LinkDist.cyc_sub_le_one_of_mem
OneScale.LinkDist.linkDist_le_one_of_plaq -> OneScale.LinkDist.linkDist
OneScale.LinkDist.linkDist_le_one_of_plaq -> OneScale.LinkDist.siteDist_le
OneScale.LinkDist.linkDist_le_one_of_plaq -> instDecidableEqLatticeLink
OneScale.LinkDist.linkDist_le_one_of_plaq -> plaqLinks
OneScale.LinkDist.siteDist -> FinLatticeSites
OneScale.LinkDist.siteDist -> OneScale.LinkDist.cyc
OneScale.LinkDist.siteDist_le -> OneScale.LinkDist.siteDist
OneScale.LinkDist.siteDist_self -> OneScale.LinkDist.cyc_zero
OneScale.LinkDist.siteDist_self -> OneScale.LinkDist.siteDist_le
OneScale.LinkDist.siteDist_triangle -> OneScale.LinkDist.cyc_add_le
OneScale.LinkDist.siteDist_triangle -> OneScale.LinkDist.cyc_le_siteDist
OneScale.LinkDist.siteDist_triangle -> OneScale.LinkDist.siteDist_le
OneScale.LocalWeight.blockAvg_locSpec -> OneScale.LocalWeight.integral_locSpec
OneScale.LocalWeight.blockAvg_locSpec -> OneScale.blockAvg
OneScale.LocalWeight.bm -> OneScale.BM
OneScale.LocalWeight.bm -> OneScale.LocalWeight.meas
OneScale.LocalWeight.bm -> OneScale.LocalWeight.pos
OneScale.LocalWeight.bm -> OneScale.LocalWeight.upper
OneScale.LocalWeight.integral_locSpec -> OneScale.LocalWeight.locZ_pos
OneScale.LocalWeight.integral_locSpec -> OneScale.locSpec
OneScale.LocalWeight.isProbabilityMeasure_locSpec -> OneScale.LocalWeight.locZ_pos
OneScale.LocalWeight.isProbabilityMeasure_locSpec -> OneScale.locSpec
OneScale.LocalWeight.locSpec_congr -> OneScale.LocalWeight
OneScale.LocalWeight.locSpec_congr -> OneScale.locSpec
OneScale.LocalWeight.locSpec_congr -> OneScale.splice_congr_left
OneScale.LocalWeight.locZ_mul_blockAvg -> OneScale.LocalWeight.blockAvg_locSpec
OneScale.LocalWeight.locZ_pos -> OneScale.LocalWeight.bm
OneScale.LocalWeight.locZ_pos -> OneScale.integrable_comp_splice
OneScale.LocalWeight.locZ_pos -> OneScale.locZ
OneScale.LocalWeight.lower -> OneScale.LocalWeight
OneScale.LocalWeight.meas -> OneScale.LocalWeight
OneScale.LocalWeight.measurable_blockAvg_locSpec -> OneScale.LocalWeight.blockAvg_locSpec
OneScale.LocalWeight.measurable_blockAvg_locSpec -> OneScale.LocalWeight.measurable_locZ
OneScale.LocalWeight.measurable_locZ -> OneScale.LocalWeight.meas
OneScale.LocalWeight.measurable_locZ -> OneScale.locZ
OneScale.LocalWeight.measurable_locZ -> OneScale.measurable_splice
OneScale.LocalWeight.pos -> OneScale.LocalWeight.lower
OneScale.LocalWeight.upper -> OneScale.LocalWeight
OneScale.abs_blockAvg_le -> OneScale.blockAvg
OneScale.blockAvg -> OneScale.splice
OneScale.blockAvg_splice -> OneScale.blockAvg
OneScale.blockAvg_splice -> OneScale.splice_eq_off
OneScale.blockAvg_splice -> OneScale.splice_splice_left
OneScale.dlr_locSpec -> OneScale.BM.integrable
OneScale.dlr_locSpec -> OneScale.BM.mul
OneScale.dlr_locSpec -> OneScale.LocalWeight.isProbabilityMeasure_locSpec
OneScale.dlr_locSpec -> OneScale.LocalWeight.locSpec_congr
OneScale.dlr_locSpec -> OneScale.LocalWeight.locZ_mul_blockAvg
OneScale.dlr_locSpec -> OneScale.LocalWeight.measurable_blockAvg_locSpec
OneScale.dlr_locSpec -> OneScale.abs_blockAvg_le
OneScale.dlr_locSpec -> OneScale.blockAvg_splice
OneScale.dlr_locSpec -> OneScale.integral_splice
OneScale.dlr_locSpec -> OneScale.integral_weightMeasure
OneScale.integrable_comp_splice -> OneScale.BM.bdd
OneScale.integrable_comp_splice -> OneScale.BM.meas
OneScale.integrable_comp_splice -> OneScale.measurable_splice_right
OneScale.integral_splice -> OneScale.measurePreserving_splice
OneScale.integral_weightMeasure -> OneScale.BM.meas
OneScale.integral_weightMeasure -> OneScale.weightMeasure
OneScale.isProbabilityMeasure_weightMeasure -> OneScale.BM.integrable
OneScale.isProbabilityMeasure_weightMeasure -> OneScale.weightMeasure
OneScale.locSpec -> OneScale.locZ
OneScale.locZ -> OneScale.prodMeasure
OneScale.locZ -> OneScale.splice
OneScale.measurable_splice -> OneScale.splice
OneScale.measurable_splice_right -> OneScale.splice
OneScale.measurePreserving_splice -> OneScale.measurable_splice
OneScale.measurePreserving_splice -> OneScale.prodMeasure
OneScale.productBlockSpec -> OneScale.BlockSpec
OneScale.productBlockSpec -> OneScale.dlr_locSpec
OneScale.splice_congr_left -> OneScale.splice
OneScale.splice_eq_off -> OneScale.splice_of_not_mem
OneScale.splice_of_not_mem -> OneScale.splice
OneScale.splice_splice_left -> OneScale.splice
OneScale.weightMeasure -> OneScale.prodMeasure
Positivity.instIsMulRightInvariantSU2HaarG_positivity -> AreaLaw.Concrete.instHasHaarProbabilitySU2
Positivity.instIsMulRightInvariantSU2HaarG_positivity -> Positivity.isMulRightInvariant_of_compact
Positivity.instIsMulRightInvariantSU2HaarG_positivity -> haarG
ProofPhase.API.Chain.M_nonneg -> ProofPhase.API.Chain
ProofPhase.API.Chain.decay -> ProofPhase.API.Chain.M_nonneg
ProofPhase.API.Chain.decay -> ProofPhase.API.Chain.pays
ProofPhase.API.Chain.decay -> ProofPhase.Unified.decay
ProofPhase.API.Chain.pays -> ProofPhase.API.Chain.step
ProofPhase.API.Chain.pays -> ProofPhase.Unified.Pays
ProofPhase.API.Chain.step -> ProofPhase.API.Chain
ProofPhase.API.Chain.summable -> ProofPhase.API.Chain.M_nonneg
ProofPhase.API.Chain.summable -> ProofPhase.API.Chain.pays
ProofPhase.API.Chain.summable -> ProofPhase.Unified.summable_of_gap
ProofPhase.API.Problem.holds -> ProofPhase.API.Problem.proved
ProofPhase.API.Problem.proved -> ProofPhase.API.Problem
ProofPhase.API.YangMills.Input.d_pos -> ProofPhase.API.YangMills.Input
ProofPhase.API.YangMills.Input.w_le -> ProofPhase.API.YangMills.Input
ProofPhase.API.YangMills.Input.w_nonneg -> ProofPhase.API.YangMills.Input
ProofPhase.API.YangMills.chain -> ProofPhase.API.Chain
ProofPhase.API.YangMills.chain -> ProofPhase.API.YangMills.Input.w_le
ProofPhase.API.YangMills.chain -> ProofPhase.API.YangMills.Input.w_nonneg
ProofPhase.API.YangMills.chain -> ProofPhase.API.YangMills.instNonemptyFinD
ProofPhase.API.YangMills.chain -> ProofPhase.Unified.pathSum_pays
ProofPhase.API.YangMills.instNonemptyFinD -> ProofPhase.API.YangMills.Input.d_pos
ProofPhase.API.YangMills.problem -> ProofPhase.API.Chain.decay
ProofPhase.API.YangMills.problem -> ProofPhase.API.Chain.summable
ProofPhase.API.YangMills.problem -> ProofPhase.API.OpenStep
ProofPhase.API.YangMills.problem -> ProofPhase.API.Problem
ProofPhase.API.YangMills.problem -> ProofPhase.API.YangMills.chain
ProofPhase.API.YangMills.problem -> ProofPhase.Unified.YMOneBox
ProofPhase.API.YangMills.problem -> ProofPhase.Unified.pathSum_zero
ProofPhase.OneBox.ActAdm -> ProofPhase.OneBox.act
ProofPhase.OneBox.FineOneBox -> AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat
ProofPhase.OneBox.FineOneBox -> AreaLaw.Concrete.instHasHaarProbabilitySU2
ProofPhase.OneBox.FineOneBox -> AreaLaw.Concrete.instSecondCountableTopologySU2
ProofPhase.OneBox.FineOneBox -> OneScale.BlockSpec
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.ActAdm
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.IsInfluenceBoundOn
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.OneBoxSum
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.SpecCovariant
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.boxBlock
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.boxReach
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.gaugeAct
ProofPhase.OneBox.FineOneBox -> ProofPhase.OneBox.liftAct
ProofPhase.OneBox.FineOneBox -> ProofPhase.Tuning.instNeZeroNatSide
ProofPhase.OneBox.FineOneBox -> ProofPhase.V3.CellGeometry
ProofPhase.OneBox.FineOneBox -> ProofPhase.V3.cellLift
ProofPhase.OneBox.FineOneBox -> ProofPhase.instNeZeroNatCoarseSide
ProofPhase.OneBox.FineOneBox -> ProofPhase.wilsonMeasure
ProofPhase.OneBox.FineOneBox -> instDecidableEqLatticeLink
ProofPhase.OneBox.IsInfluenceBoundOn -> OneScale.BM
ProofPhase.OneBox.IsInfluenceBoundOn -> OneScale.DepOn
ProofPhase.OneBox.IsInfluenceBoundOn.congr_simp -> ProofPhase.OneBox.IsInfluenceBoundOn
ProofPhase.OneBox.SpecCovariant -> ProofPhase.OneBox.act
ProofPhase.OneBox.boxBlock -> AreaLaw.Concrete.instFintypeLatticeLink
ProofPhase.OneBox.boxReach -> OneScale.LinkDist.siteDist
ProofPhase.OneBox.cellProj_act -> ProofPhase.OneBox.act
ProofPhase.OneBox.cellProj_act -> ProofPhase.OneBox.liftAct
ProofPhase.OneBox.cellProj_act -> ProofPhase.V3.cellProj
ProofPhase.OneBox.gaugeAct -> AreaLaw.Concrete.SU2
ProofPhase.OneBox.gaugeAct -> GaugeTransform
ProofPhase.OneBox.gaugeAct -> LatticeLink
ProofPhase.OneBox.gaugeAct -> siteShift
ProofPhase.OneBox.measurable_act -> ProofPhase.OneBox.act
ProofPhase.OneBox.measurable_gaugeAct -> ProofPhase.OneBox.gaugeAct
ProofPhase.OneBox.measurable_liftAct -> ProofPhase.OneBox.liftAct
ProofPhase.OneBox.splice_act -> OneScale.splice
ProofPhase.OneBox.splice_act -> ProofPhase.OneBox.act
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox.ActAdm
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox.IsInfluenceBoundOn
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox.OneBoxSum
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox.boxBlock
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox.boxReach
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox.gaugeAct
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox.liftAct
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.OneBox2.wilsonBoxSpec
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.Tuning.instNeZeroNatSide
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.V3.CellGeometry
ProofPhase.OneBox2.WilsonOneBox -> ProofPhase.instNeZeroNatCoarseSide
ProofPhase.OneBox2.act_act_inv -> GaugeConnection
ProofPhase.OneBox2.act_act_inv -> ProofPhase.OneBox.act
ProofPhase.OneBox2.act_act_inv -> ProofPhase.OneBox.gaugeAct
ProofPhase.OneBox2.act_inv_act -> GaugeConnection
ProofPhase.OneBox2.act_inv_act -> ProofPhase.OneBox.act
ProofPhase.OneBox2.act_inv_act -> ProofPhase.OneBox.gaugeAct
ProofPhase.OneBox2.blockAvg_liftSpec -> OneScale.BM.meas
ProofPhase.OneBox2.blockAvg_liftSpec -> OneScale.blockAvg
ProofPhase.OneBox2.blockAvg_liftSpec -> ProofPhase.OneBox2.liftSpec
ProofPhase.OneBox2.blockAvg_liftSpec -> ProofPhase.OneBox2.measurable_liftMap
ProofPhase.OneBox2.blockAvg_liftSpec -> ProofPhase.OneBox2.splice_splice_right
ProofPhase.OneBox2.cellLift_act -> ProofPhase.OneBox.act
ProofPhase.OneBox2.cellLift_act -> ProofPhase.OneBox.liftAct
ProofPhase.OneBox2.cellLift_act -> ProofPhase.V3.cellLift
ProofPhase.OneBox2.cellPre -> AreaLaw.Concrete.instFintypeLatticeLink
ProofPhase.OneBox2.cellPre -> instDecidableEqLatticeLink
ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox -> ProofPhase.OneBox.FineOneBox
ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox -> ProofPhase.OneBox2.WilsonOneBox
ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox -> ProofPhase.OneBox2.wilsonBlockSpec
ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox -> ProofPhase.OneBox2.wilsonBoxSpec_covariant
ProofPhase.OneBox2.gaugeEquiv -> AreaLaw.Concrete.instFintypeLatticeLink
ProofPhase.OneBox2.gaugeEquiv -> ProofPhase.OneBox.measurable_act
ProofPhase.OneBox2.gaugeEquiv -> ProofPhase.OneBox.measurable_gaugeAct
ProofPhase.OneBox2.gaugeEquiv -> ProofPhase.OneBox2.act_act_inv
ProofPhase.OneBox2.gaugeEquiv -> ProofPhase.OneBox2.act_inv_act
ProofPhase.OneBox2.gaugeEquiv -> instDecidableEqLatticeLink
ProofPhase.OneBox2.gaugeSpec_covariant -> OneScale.Gauge.gaugeSpec
ProofPhase.OneBox2.gaugeSpec_covariant -> OneScale.Gauge.localWeight_plaqProd
ProofPhase.OneBox2.gaugeSpec_covariant -> ProofPhase.OneBox2.locSpec_covariant
ProofPhase.OneBox2.gaugeSpec_covariant -> ProofPhase.OneBox2.plaqProd_gauge
ProofPhase.OneBox2.gaugeSpec_covariant -> ProofPhase.OneBox2.posWeight_wilson'
ProofPhase.OneBox2.gaugeSpec_covariant -> ProofPhase.OneBox2.su2_hU'
ProofPhase.OneBox2.gaugeSpec_covariant -> ProofPhase.OneBox2.su2_hc'
ProofPhase.OneBox2.gaugeTrace_conj -> AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat
ProofPhase.OneBox2.gaugeTrace_conj -> gaugeTrace
ProofPhase.OneBox2.haar_map_conj -> AreaLaw.Concrete.instIsMulLeftInvariantSU2HaarG
ProofPhase.OneBox2.haar_map_conj -> Positivity.instIsMulRightInvariantSU2HaarG_positivity
ProofPhase.OneBox2.liftBlockSpec -> OneScale.BM.bdd
ProofPhase.OneBox2.liftBlockSpec -> OneScale.BlockSpec.dlr
ProofPhase.OneBox2.liftBlockSpec -> OneScale.BlockSpec.isProb
ProofPhase.OneBox2.liftBlockSpec -> OneScale.splice_congr_left
ProofPhase.OneBox2.liftBlockSpec -> ProofPhase.OneBox2.lift_splice_eq
ProofPhase.OneBox2.liftBlockSpec -> ProofPhase.OneBox2.measurable_blockAvg_liftSpec
ProofPhase.OneBox2.liftBlockSpec -> ProofPhase.V3.cellProj_cellLift
ProofPhase.OneBox2.liftMap -> OneScale.splice
ProofPhase.OneBox2.liftMap -> ProofPhase.V3.cellLift
ProofPhase.OneBox2.liftMap_eq_full -> ProofPhase.OneBox2.liftMap
ProofPhase.OneBox2.liftSpec -> ProofPhase.OneBox2.liftMap
ProofPhase.OneBox2.liftSpec -> ProofPhase.V3.cellProj
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox.SpecCovariant
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox.cellProj_act
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox.measurable_act
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox.measurable_liftAct
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox.splice_act
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox2.cellLift_act
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox2.liftMap_eq_full
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox2.liftSpec
ProofPhase.OneBox2.liftSpec_covariant -> ProofPhase.OneBox2.measurable_liftMap
ProofPhase.OneBox2.lift_splice_eq -> OneScale.splice
ProofPhase.OneBox2.lift_splice_eq -> ProofPhase.V3.cellLift
ProofPhase.OneBox2.locSpec_covariant -> OneScale.LocalWeight.meas
ProofPhase.OneBox2.locSpec_covariant -> OneScale.locSpec
ProofPhase.OneBox2.locSpec_covariant -> OneScale.measurable_splice_right
ProofPhase.OneBox2.locSpec_covariant -> ProofPhase.OneBox.SpecCovariant
ProofPhase.OneBox2.locSpec_covariant -> ProofPhase.OneBox.splice_act
ProofPhase.OneBox2.locSpec_covariant -> ProofPhase.OneBox2.gaugeEquiv
ProofPhase.OneBox2.locSpec_covariant -> ProofPhase.OneBox2.map_withDensity_equiv
ProofPhase.OneBox2.locSpec_covariant -> ProofPhase.OneBox2.prod_map_act
ProofPhase.OneBox2.measurable_blockAvg_liftSpec -> ProofPhase.OneBox2.blockAvg_liftSpec
ProofPhase.OneBox2.measurable_blockAvg_liftSpec -> ProofPhase.OneBox2.measurable_integral_spec
ProofPhase.OneBox2.measurable_blockAvg_liftSpec -> ProofPhase.V3.measurable_cellProj
ProofPhase.OneBox2.measurable_gaugeSpec -> AreaLaw.Concrete.instHasHaarProbabilitySU2
ProofPhase.OneBox2.measurable_gaugeSpec -> AreaLaw.Concrete.instSecondCountableTopologySU2
ProofPhase.OneBox2.measurable_gaugeSpec -> OneScale.Gauge.gaugeSpec
ProofPhase.OneBox2.measurable_gaugeSpec -> OneScale.Gauge.localWeight_plaqProd
ProofPhase.OneBox2.measurable_gaugeSpec -> ProofPhase.OneBox2.measurable_locSpec
ProofPhase.OneBox2.measurable_gaugeSpec -> ProofPhase.OneBox2.posWeight_wilson'
ProofPhase.OneBox2.measurable_gaugeSpec -> ProofPhase.OneBox2.su2_hU'
ProofPhase.OneBox2.measurable_gaugeSpec -> ProofPhase.OneBox2.su2_hc'
ProofPhase.OneBox2.measurable_gaugeSpec -> instIsProbabilityMeasureHaarG
ProofPhase.OneBox2.measurable_liftMap -> ProofPhase.OneBox2.measurable_liftMap_prod
ProofPhase.OneBox2.measurable_liftMap_prod -> OneScale.measurable_splice
ProofPhase.OneBox2.measurable_liftMap_prod -> OneScale.measurable_splice_right
ProofPhase.OneBox2.measurable_liftMap_prod -> ProofPhase.OneBox2.liftMap
ProofPhase.OneBox2.measurable_liftMap_prod -> ProofPhase.V3.measurable_cellLift
ProofPhase.OneBox2.measurable_locSpec -> OneScale.LocalWeight.measurable_locZ
ProofPhase.OneBox2.measurable_locSpec -> OneScale.locSpec
ProofPhase.OneBox2.mem_cellPre -> ProofPhase.OneBox2.cellPre
ProofPhase.OneBox2.plaqProd_gauge -> OneScale.Gauge.plaqProd
ProofPhase.OneBox2.plaqProd_gauge -> ProofPhase.OneBox2.xp_gauge
ProofPhase.OneBox2.plaquetteHolonomy_gauge -> AreaLaw.Concrete.SU2
ProofPhase.OneBox2.plaquetteHolonomy_gauge -> LatticePlaquette.h_lt
ProofPhase.OneBox2.plaquetteHolonomy_gauge -> gaugeTransformConnection
ProofPhase.OneBox2.plaquetteHolonomy_gauge -> plaquetteHolonomy
ProofPhase.OneBox2.plaquetteHolonomy_gauge -> siteShift_comm
ProofPhase.OneBox2.posWeight_wilson' -> OneScale.Gauge.posWeight_exp
ProofPhase.OneBox2.prod_map_act -> AreaLaw.Concrete.instFintypeLatticeLink
ProofPhase.OneBox2.prod_map_act -> AreaLaw.Concrete.instSecondCountableTopologySU2
ProofPhase.OneBox2.prod_map_act -> OneScale.prodMeasure
ProofPhase.OneBox2.prod_map_act -> ProofPhase.OneBox.act
ProofPhase.OneBox2.prod_map_act -> ProofPhase.OneBox.measurable_gaugeAct
ProofPhase.OneBox2.prod_map_act -> ProofPhase.OneBox2.haar_map_conj
ProofPhase.OneBox2.prod_map_act -> instIsProbabilityMeasureHaarG
ProofPhase.OneBox2.splice_splice_right -> OneScale.splice
ProofPhase.OneBox2.su2_hU' -> AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat
ProofPhase.OneBox2.su2_hc' -> AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat
ProofPhase.OneBox2.wilsonBlockSpec -> OneScale.Gauge.gaugeBlockSpec
ProofPhase.OneBox2.wilsonBlockSpec -> OneScale.Gauge.isProbabilityMeasure_gaugeMeasure
ProofPhase.OneBox2.wilsonBlockSpec -> ProofPhase.OneBox.boxBlock
ProofPhase.OneBox2.wilsonBlockSpec -> ProofPhase.OneBox2.liftBlockSpec
ProofPhase.OneBox2.wilsonBlockSpec -> ProofPhase.OneBox2.measurable_gaugeSpec
ProofPhase.OneBox2.wilsonBlockSpec -> ProofPhase.OneBox2.mem_cellPre
ProofPhase.OneBox2.wilsonBlockSpec -> ProofPhase.posWeight_wilson
ProofPhase.OneBox2.wilsonBlockSpec -> ProofPhase.wilsonMeasure
ProofPhase.OneBox2.wilsonBoxSpec -> AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat
ProofPhase.OneBox2.wilsonBoxSpec -> AreaLaw.Concrete.instHasHaarProbabilitySU2
ProofPhase.OneBox2.wilsonBoxSpec -> OneScale.Gauge.gaugeSpec
ProofPhase.OneBox2.wilsonBoxSpec -> ProofPhase.OneBox2.cellPre
ProofPhase.OneBox2.wilsonBoxSpec -> ProofPhase.OneBox2.liftSpec
ProofPhase.OneBox2.wilsonBoxSpec -> ProofPhase.wilsonWeight
ProofPhase.OneBox2.wilsonBoxSpec_covariant -> ProofPhase.OneBox2.gaugeSpec_covariant
ProofPhase.OneBox2.wilsonBoxSpec_covariant -> ProofPhase.OneBox2.liftSpec_covariant
ProofPhase.OneBox2.wilsonBoxSpec_covariant -> ProofPhase.OneBox2.mem_cellPre
ProofPhase.OneBox2.wilsonBoxSpec_covariant -> ProofPhase.OneBox2.wilsonBoxSpec
ProofPhase.OneBox2.xp_gauge -> ProofPhase.OneBox2.gaugeTrace_conj
ProofPhase.OneBox2.xp_gauge -> ProofPhase.OneBox2.plaquetteHolonomy_gauge
ProofPhase.OneBox2.xp_gauge -> xp
ProofPhase.Tuning.L₁_pos -> ProofPhase.Tuning
ProofPhase.Tuning.instNeZeroNatSide -> ProofPhase.Tuning.ℓ_pos
ProofPhase.Tuning.ℓ_pos -> ProofPhase.Tuning
ProofPhase.Unified.HandoverSide -> ProofPhase.Unified.twistCertN
ProofPhase.Unified.HandoverSideRunning -> ProofPhase.Unified.twistCertOn
ProofPhase.Unified.YMOneBox -> ProofPhase.Unified.CostAboveFloor
ProofPhase.Unified.carries_of_pays -> ProofPhase.Unified.Carries
ProofPhase.Unified.carries_of_pays -> ProofPhase.Unified.Pays
ProofPhase.Unified.carry -> ProofPhase.Unified.Carries
ProofPhase.Unified.centreSym_ksym -> ProofPhase.Unified.CentreSym
ProofPhase.Unified.centreSym_ksym -> ProofPhase.Unified.ksym
ProofPhase.Unified.decay -> ProofPhase.Unified.ledger
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.centreSym_ksym
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.elecN_submul
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.kjoin_nonneg
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.kjoin_sub_le
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.ksym_le
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.norm_secN_sub_le
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.sec0N_kjoin_le
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.sec0N_nonneg
ProofPhase.Unified.elecN_seam -> ProofPhase.Unified.twistCertN_ksym
ProofPhase.Unified.elecN_submul -> ProofPhase.Unified.kjoin_sec0N
ProofPhase.Unified.elecN_submul -> ProofPhase.Unified.twistCertN
ProofPhase.Unified.inner_shift -> ProofPhase.Unified.CentreSym
ProofPhase.Unified.inner_shift -> ProofPhase.Unified.kjoin
ProofPhase.Unified.inner_shift -> ProofPhase.Unified.vaddPerm
ProofPhase.Unified.kchain -> ProofPhase.Unified.kchain.match_1
ProofPhase.Unified.kchain -> ProofPhase.Unified.kcomp
ProofPhase.Unified.kchainN_elec -> ProofPhase.Unified.elecN_submul
ProofPhase.Unified.kchainN_elec -> ProofPhase.Unified.kchain
ProofPhase.Unified.kchain_nonneg -> ProofPhase.Unified.kchain
ProofPhase.Unified.kjoin_nonneg -> ProofPhase.Unified.kjoin
ProofPhase.Unified.kjoin_sec0N -> ProofPhase.Unified.kjoin_secN
ProofPhase.Unified.kjoin_sec0N -> ProofPhase.Unified.secN_zero
ProofPhase.Unified.kjoin_secN -> ProofPhase.Unified.inner_shift
ProofPhase.Unified.kjoin_secN -> ProofPhase.Unified.secN
ProofPhase.Unified.kjoin_sub_le -> ProofPhase.Unified.kjoin
ProofPhase.Unified.kpow -> ProofPhase.Unified.kchain
ProofPhase.Unified.kpow_nonneg -> ProofPhase.Unified.kchain_nonneg
ProofPhase.Unified.kpow_nonneg -> ProofPhase.Unified.kpow
ProofPhase.Unified.ksym_le -> ProofPhase.Unified.ksym_sub_le
ProofPhase.Unified.ksym_sub_le -> ProofPhase.Unified.SeamDefect
ProofPhase.Unified.ksym_sub_le -> ProofPhase.Unified.ksym
ProofPhase.Unified.ledger -> ProofPhase.Unified.carries_of_pays
ProofPhase.Unified.ledger -> ProofPhase.Unified.carry
ProofPhase.Unified.ledger -> ProofPhase.Unified.prod_exp_cost
ProofPhase.Unified.norm_secN_sub_le -> ProofPhase.Unified.sec0N
ProofPhase.Unified.norm_secN_sub_le -> ProofPhase.Unified.secN
ProofPhase.Unified.pathSum_eq -> ProofPhase.Unified.pathSum
ProofPhase.Unified.pathSum_nonneg -> ProofPhase.Unified.pathSum_eq
ProofPhase.Unified.pathSum_pays -> ProofPhase.Unified.Pays
ProofPhase.Unified.pathSum_pays -> ProofPhase.Unified.pathSum_nonneg
ProofPhase.Unified.pathSum_zero -> ProofPhase.Unified.pathSum_eq
ProofPhase.Unified.sec0N_kjoin_le -> ProofPhase.Unified.kjoin
ProofPhase.Unified.sec0N_kjoin_le -> ProofPhase.Unified.sec0N
ProofPhase.Unified.sec0N_ksym -> ProofPhase.Unified.ksym
ProofPhase.Unified.sec0N_ksym -> ProofPhase.Unified.sec0N
ProofPhase.Unified.sec0N_nonneg -> ProofPhase.Unified.sec0N
ProofPhase.Unified.secN_ksym -> ProofPhase.Unified.ksym
ProofPhase.Unified.secN_ksym -> ProofPhase.Unified.secN
ProofPhase.Unified.secN_zero -> ProofPhase.Unified.sec0N
ProofPhase.Unified.secN_zero -> ProofPhase.Unified.secN
ProofPhase.Unified.sum_stdAddChar_neg_mul -> ProofPhase.General.sum_char_mul
ProofPhase.Unified.summable_of_gap -> ProofPhase.Unified.decay
ProofPhase.Unified.three_boxes_seam -> ProofPhase.Unified.elecN_seam
ProofPhase.Unified.three_boxes_seam -> ProofPhase.Unified.threeBox
ProofPhase.Unified.twistCertN -> ProofPhase.Unified.sec0N
ProofPhase.Unified.twistCertN -> ProofPhase.Unified.secN
ProofPhase.Unified.twistCertN_kpow -> ProofPhase.Unified.kchainN_elec
ProofPhase.Unified.twistCertN_kpow -> ProofPhase.Unified.kpow
ProofPhase.Unified.twistCertN_ksym -> ProofPhase.Unified.sec0N_ksym
ProofPhase.Unified.twistCertN_ksym -> ProofPhase.Unified.secN_ksym
ProofPhase.Unified.twistCertN_ksym -> ProofPhase.Unified.twistCertN
ProofPhase.Unified.twistCertN_mono -> ProofPhase.Unified.sec0N_nonneg
ProofPhase.Unified.twistCertN_mono -> ProofPhase.Unified.twistCertN
ProofPhase.Unified.twistCertOn -> ProofPhase.Unified.sec0N
ProofPhase.Unified.twistCertOn -> ProofPhase.Unified.secN
ProofPhase.V3.CellGeometry -> OneScale.LinkDist.linkDist
ProofPhase.V3.CellGeometry -> ProofPhase.Tuning
ProofPhase.V3.CellGeometry -> ProofPhase.coarseSide
ProofPhase.V3.cellProj_cellLift -> ProofPhase.V3.cellLift
ProofPhase.V3.cellProj_cellLift -> ProofPhase.V3.cellProj
ProofPhase.V3.measurable_cellLift -> ProofPhase.V3.cellLift
ProofPhase.V3.measurable_cellProj -> ProofPhase.V3.cellProj
ProofPhase.instNeZeroNatCoarseSide -> ProofPhase.coarseSide
ProofPhase.posWeight_wilson -> OneScale.Gauge.posWeight_exp
ProofPhase.posWeight_wilson -> ProofPhase.wilsonWeight
ProofPhase.wilsonMeasure -> OneScale.Gauge.gaugeMeasure
ProofPhase.wilsonMeasure -> ProofPhase.wilsonWeight
V9YM.Concl -> ProofPhase.Unified.pathSum
V9YM.Concl -> V9YM.Input.hN
V9YM.Concl -> V9YM.slabRatio
V9YM.FineStructureByPaths -> AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat
V9YM.FineStructureByPaths -> AreaLaw.Concrete.instHasHaarProbabilitySU2
V9YM.FineStructureByPaths -> AreaLaw.Concrete.instSecondCountableTopologySU2
V9YM.FineStructureByPaths -> OneScale.BlockSpec
V9YM.FineStructureByPaths -> ProofPhase.OneBox.ActAdm
V9YM.FineStructureByPaths -> ProofPhase.OneBox.IsInfluenceBoundOn
V9YM.FineStructureByPaths -> ProofPhase.OneBox.SpecCovariant
V9YM.FineStructureByPaths -> ProofPhase.OneBox.boxBlock
V9YM.FineStructureByPaths -> ProofPhase.OneBox.gaugeAct
V9YM.FineStructureByPaths -> ProofPhase.OneBox.liftAct
V9YM.FineStructureByPaths -> ProofPhase.Tuning.instNeZeroNatSide
V9YM.FineStructureByPaths -> ProofPhase.V3.CellGeometry
V9YM.FineStructureByPaths -> ProofPhase.V3.cellLift
V9YM.FineStructureByPaths -> ProofPhase.instNeZeroNatCoarseSide
V9YM.FineStructureByPaths -> ProofPhase.wilsonMeasure
V9YM.FineStructureByPaths -> V9YM.InfluenceByPaths
V9YM.FineStructureByPaths -> instDecidableEqLatticeLink
V9YM.GridPathSum -> ProofPhase.OneBox.boxReach
V9YM.GridPathSum -> ProofPhase.instNeZeroNatCoarseSide
V9YM.GridPathSum -> V9YM.PathSumBelow
V9YM.GridPathSum -> V9YM.ρ₀
V9YM.InShell -> OneScale.LinkDist.siteDist
V9YM.InfluenceByPaths -> V9YM.PathDominated
V9YM.InfluenceByPaths -> V9YM.slabRatio
V9YM.Input.Kh_nonneg -> V9YM.Input
V9YM.Input.Kh_sym -> ProofPhase.Unified.CentreSym
V9YM.Input.Kh_sym -> V9YM.Input
V9YM.Input.d_le -> V9YM.Input
V9YM.Input.d_pos -> V9YM.Input
V9YM.Input.hN -> V9YM.Input
V9YM.PathDominated -> V9YM.tail
V9YM.PathSumBelow -> V9YM.tail
V9YM.WilsonShellBound -> ProofPhase.OneBox.ActAdm
V9YM.WilsonShellBound -> ProofPhase.OneBox.IsInfluenceBoundOn
V9YM.WilsonShellBound -> ProofPhase.OneBox.boxBlock
V9YM.WilsonShellBound -> ProofPhase.OneBox.gaugeAct
V9YM.WilsonShellBound -> ProofPhase.OneBox.liftAct
V9YM.WilsonShellBound -> ProofPhase.OneBox2.wilsonBoxSpec
V9YM.WilsonShellBound -> ProofPhase.Tuning.instNeZeroNatSide
V9YM.WilsonShellBound -> ProofPhase.instNeZeroNatCoarseSide
V9YM.WilsonShellBound -> V9YM.InShell
V9YM.WilsonShellBound -> V9YM.blockCell
V9YM.WilsonShellBound -> V9YM.cube
V9YM.WilsonShellByPaths -> ProofPhase.OneBox.ActAdm
V9YM.WilsonShellByPaths -> ProofPhase.OneBox.IsInfluenceBoundOn
V9YM.WilsonShellByPaths -> ProofPhase.OneBox.boxBlock
V9YM.WilsonShellByPaths -> ProofPhase.OneBox.gaugeAct
V9YM.WilsonShellByPaths -> ProofPhase.OneBox.liftAct
V9YM.WilsonShellByPaths -> ProofPhase.OneBox2.wilsonBoxSpec
V9YM.WilsonShellByPaths -> ProofPhase.Tuning.instNeZeroNatSide
V9YM.WilsonShellByPaths -> ProofPhase.instNeZeroNatCoarseSide
V9YM.WilsonShellByPaths -> V9YM.InShell
V9YM.WilsonShellByPaths -> V9YM.blockCell
V9YM.WilsonShellByPaths -> V9YM.cube
V9YM.WilsonShellByPaths -> V9YM.slabRatio
V9YM.WilsonShellByPaths -> V9YM.tail
V9YM.WilsonShellByPathsAll -> ProofPhase.OneBox.ActAdm
V9YM.WilsonShellByPathsAll -> ProofPhase.OneBox.IsInfluenceBoundOn
V9YM.WilsonShellByPathsAll -> ProofPhase.OneBox.boxBlock
V9YM.WilsonShellByPathsAll -> ProofPhase.OneBox.gaugeAct
V9YM.WilsonShellByPathsAll -> ProofPhase.OneBox.liftAct
V9YM.WilsonShellByPathsAll -> ProofPhase.OneBox2.wilsonBoxSpec
V9YM.WilsonShellByPathsAll -> ProofPhase.Tuning.instNeZeroNatSide
V9YM.WilsonShellByPathsAll -> ProofPhase.instNeZeroNatCoarseSide
V9YM.WilsonShellByPathsAll -> V9YM.InShell
V9YM.WilsonShellByPathsAll -> V9YM.blockCell
V9YM.WilsonShellByPathsAll -> V9YM.slabRatio
V9YM.WilsonShellByPathsAll -> V9YM.tail
V9YM.abs_sub_le_of_twistCert -> ProofPhase.Unified.twistCertN
V9YM.abs_sub_le_of_twistCert -> V9YM.sec0N_two
V9YM.abs_sub_le_of_twistCert -> V9YM.secN_two
V9YM.abs_twistMean_sub_mid -> V9YM.abs_sub_le_of_twistCert
V9YM.abs_twistMean_sub_mid -> V9YM.twistMean_eq
V9YM.blockCell -> LatticeLink
V9YM.blockCell -> ProofPhase.Tuning
V9YM.blockCell -> ProofPhase.coarseSide
V9YM.blockCell -> V9YM.blockSite
V9YM.blockCell.eq_1 -> V9YM.blockCell
V9YM.blockCell_influence_zero -> OneScale.LinkDist.linkDist_le_one_of_plaq
V9YM.blockCell_influence_zero -> ProofPhase.OneBox.boxBlock
V9YM.blockCell_influence_zero -> ProofPhase.OneBox2.mem_cellPre
V9YM.blockCell_influence_zero -> ProofPhase.Tuning.instNeZeroNatSide
V9YM.blockCell_influence_zero -> ProofPhase.instNeZeroNatCoarseSide
V9YM.blockCell_influence_zero -> V9YM.InShell
V9YM.blockCell_influence_zero -> V9YM.blockCell
V9YM.blockCell_influence_zero -> V9YM.mul_siteDist_block_le
V9YM.blockCell_influence_zero -> V9YM.side_eq
V9YM.blockCell_influence_zero -> V9YM.siteDist_sub_right
V9YM.blockCell_influence_zero -> V9YM.wilsonBoxSpec_influence_zero
V9YM.blockCoord_sub -> V9YM.blockCoord
V9YM.blockSite -> FinLatticeSites
V9YM.blockSite -> V9YM.blockCoord
V9YM.blockSite.eq_1 -> V9YM.blockSite
V9YM.boxBlock_cube_nonempty -> ProofPhase.OneBox.boxBlock
V9YM.boxBlock_cube_nonempty -> V9YM.cube
V9YM.boxBlock_cube_nonempty -> V9YM.mem_seg
V9YM.boxRatio -> ProofPhase.Unified.kjoin
V9YM.boxRatio -> V9YM.Outside
V9YM.boxRatio -> V9YM.ratio
V9YM.boxRatio_le -> ProofPhase.Unified.HandoverSide
V9YM.boxRatio_le -> ProofPhase.Unified.three_boxes_seam
V9YM.boxRatio_le -> V9YM.boxRatio
V9YM.boxRatio_le -> V9YM.ratio_le_of_cert
V9YM.boxRatio_le -> V9YM.three_boxes_seam_num'
V9YM.boxReach_cube_le -> OneScale.LinkDist.siteDist_triangle
V9YM.boxReach_cube_le -> ProofPhase.OneBox.boxReach
V9YM.boxReach_cube_le -> V9YM.siteDist_cube_le
V9YM.box_exists -> V9YM.cube_diam
V9YM.box_exists -> V9YM.cube_pathSumBelow
V9YM.box_exists -> V9YM.one_le_Lside
V9YM.box_exists -> V9YM.univ_pathSumBelow
V9YM.card -> V9YM.Concl
V9YM.card -> V9YM.Input.Kh_nonneg
V9YM.card -> V9YM.Input.Kh_sym
V9YM.card -> V9YM.Input.d_le
V9YM.card -> V9YM.Input.d_pos
V9YM.card -> V9YM.card_concl_of_handoverSide
V9YM.cardInput -> ProofPhase.API.YangMills.Input
V9YM.cardInput -> V9YM.exp_neg_three_log
V9YM.cardInput -> V9YM.ratio_nonneg
V9YM.cardInput -> V9YM.slabRatio_le
V9YM.cardInputBox -> ProofPhase.API.YangMills.Input
V9YM.cardInputBox -> V9YM.boxRatio_le
V9YM.cardInputBox -> V9YM.ratio_nonneg
V9YM.card_concl_of_handoverSide -> ProofPhase.API.Problem.holds
V9YM.card_concl_of_handoverSide -> V9YM.card_open_of_handoverSide
V9YM.card_concl_of_handoverSide_seam -> ProofPhase.API.Problem.holds
V9YM.card_concl_of_handoverSide_seam -> V9YM.card_open_of_handoverSide_seam
V9YM.card_cube -> V9YM.card_seg
V9YM.card_cube -> V9YM.cube
V9YM.card_cubeX_le -> V9YM.cubeX
V9YM.card_holds -> V9YM.card
V9YM.card_open_of_handoverSide -> ProofPhase.API.YangMills.problem
V9YM.card_open_of_handoverSide -> V9YM.cardInput
V9YM.card_open_of_handoverSide -> V9YM.log_lt_three_log
V9YM.card_open_of_handoverSide_seam -> ProofPhase.API.YangMills.problem
V9YM.card_open_of_handoverSide_seam -> V9YM.cardInputBox
V9YM.card_open_of_handoverSide_seam -> V9YM.log_lt_log_745
V9YM.card_seg -> V9YM.seg
V9YM.card_univ_le -> FinLatticeSites
V9YM.cellGeometry_blockCell -> ProofPhase.Tuning.L₁_pos
V9YM.cellGeometry_blockCell -> ProofPhase.Tuning.instNeZeroNatSide
V9YM.cellGeometry_blockCell -> ProofPhase.V3.CellGeometry
V9YM.cellGeometry_blockCell -> ProofPhase.instNeZeroNatCoarseSide
V9YM.cellGeometry_blockCell -> V9YM.blockCell
V9YM.cellGeometry_blockCell -> V9YM.mul_siteDist_block_le
V9YM.cellGeometry_blockCell -> V9YM.side_eq
V9YM.cellGeometry_blockCell -> V9YM.siteDist_le_mul_block
V9YM.cert_of_ratio_le -> ProofPhase.Unified.sec0N_nonneg
V9YM.cert_of_ratio_le -> ProofPhase.Unified.twistCertN
V9YM.cert_of_ratio_le -> V9YM.ratio
V9YM.cert_ordered_iff -> ProofPhase.Unified.twistCertN
V9YM.cert_ordered_iff -> V9YM.norm_secN_ordered
V9YM.cert_ordered_iff -> V9YM.sec0N_ordered
V9YM.chainDist.eq_1 -> V9YM.chainDist
V9YM.chainDist_self -> V9YM.chainDist
V9YM.chain_oneBoxSum_of_handoverSide -> V9YM.chain_pathSumBelow
V9YM.chain_oneBoxSum_of_handoverSide -> V9YM.oneBoxSum_of_handoverSide
V9YM.chain_pathSumBelow -> V9YM.PathSumBelow
V9YM.chain_pathSumBelow -> V9YM.chain_shell_card
V9YM.chain_pathSumBelow -> V9YM.exp_half_le
V9YM.chain_pathSumBelow -> V9YM.rho_le
V9YM.chain_pathSumBelow -> V9YM.sum_le_shells
V9YM.chain_pathSumBelow -> V9YM.tail.eq_1
V9YM.chain_shell_card -> V9YM.chainDist
V9YM.chain_twistMean_influence -> ProofPhase.Unified.HandoverSide
V9YM.chain_twistMean_influence -> ProofPhase.Unified.twistCertN_kpow
V9YM.chain_twistMean_influence -> V9YM.twistMean_influence
V9YM.cube -> FinLatticeSites
V9YM.cube -> V9YM.seg
V9YM.cube.eq_1 -> V9YM.cube
V9YM.cubeX -> FinLatticeSites
V9YM.cubeX -> V9YM.segX
V9YM.cubeX.eq_1 -> V9YM.cubeX
V9YM.cube_diam -> V9YM.siteDist_cube_le
V9YM.cube_pathSumBelow -> V9YM.PathSumBelow
V9YM.cube_pathSumBelow -> V9YM.card_cube
V9YM.cube_pathSumBelow -> V9YM.cube_pathSum_le
V9YM.cube_pathSumBelow -> V9YM.hy_num
V9YM.cube_pathSum_le -> ProofPhase.Unified.sqrt_two_sub_one_pos
V9YM.cube_pathSum_le -> V9YM.boxReach_cube_le
V9YM.cube_pathSum_le -> V9YM.d_mul_rho_lt_one
V9YM.cube_pathSum_le -> V9YM.depth_le
V9YM.cube_pathSum_le -> V9YM.sum_cube_depth
V9YM.cube_pathSum_le -> V9YM.sum_cyc_le
V9YM.cube_pathSum_le -> V9YM.sum_depth_le
V9YM.cube_pathSum_le -> V9YM.sum_prod_cyc
V9YM.cube_pathSum_le -> V9YM.tail
V9YM.cube_pathSum_le -> V9YM.ρ₀
V9YM.cube_shell_oneBoxSum -> ProofPhase.OneBox.OneBoxSum
V9YM.cube_shell_oneBoxSum -> V9YM.boxReach_cube_le
V9YM.cube_shell_oneBoxSum -> V9YM.card_cube
V9YM.cube_shell_oneBoxSum -> V9YM.card_cubeX_le
V9YM.cube_shell_oneBoxSum -> V9YM.cube_sub_cubeX
V9YM.cube_shell_oneBoxSum -> V9YM.shell_sub_cubeX
V9YM.cube_sub_cubeX -> V9YM.cube
V9YM.cube_sub_cubeX -> V9YM.cubeX
V9YM.cyc_le_mul_cyc_block -> V9YM.abs_mul_ediv_sub_le
V9YM.cyc_le_mul_cyc_block -> V9YM.blockCoord_sub
V9YM.cyc_le_mul_cyc_block -> V9YM.cyc_le_natAbs
V9YM.cyc_le_natAbs -> OneScale.LinkDist.cyc
V9YM.cyc_le_one_rep -> OneScale.LinkDist.cyc
V9YM.cyc_one_eq -> OneScale.LinkDist.cyc_one_le
V9YM.cyc_one_eq -> OneScale.LinkDist.le_cyc
V9YM.d_mul_rho_lt_one -> ProofPhase.Unified.three_steps_clear
V9YM.depth_le -> OneScale.LinkDist.cyc_eq_min
V9YM.depth_le -> OneScale.LinkDist.cyc_le_siteDist
V9YM.depth_le -> V9YM.cube
V9YM.depth_le -> V9YM.depth
V9YM.depth_le -> V9YM.mem_seg
V9YM.exp_neg_three_log -> ProofPhase.Unified.sqrt_two_mul
V9YM.fineOneBox_of_handoverSide_identification -> V9YM.fineOneBox_of_paths
V9YM.fineOneBox_of_handoverSide_identification -> V9YM.gridPathSum_closed
V9YM.fineOneBox_of_handoverSide_shellPaths -> V9YM.fineOneBox_of_shellBound
V9YM.fineOneBox_of_handoverSide_shellPaths -> V9YM.shellBound_of_paths
V9YM.fineOneBox_of_paths -> ProofPhase.OneBox.FineOneBox
V9YM.fineOneBox_of_paths -> V9YM.FineStructureByPaths
V9YM.fineOneBox_of_paths -> V9YM.GridPathSum
V9YM.fineOneBox_of_paths -> V9YM.oneBoxSum_of_handoverSide
V9YM.fineOneBox_of_shellBound -> ProofPhase.OneBox.IsInfluenceBoundOn.congr_simp
V9YM.fineOneBox_of_shellBound -> ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox
V9YM.fineOneBox_of_shellBound -> V9YM.WilsonShellBound
V9YM.fineOneBox_of_shellBound -> V9YM.blockCell_influence_zero
V9YM.fineOneBox_of_shellBound -> V9YM.card_univ_le
V9YM.fineOneBox_of_shellBound -> V9YM.cellGeometry_blockCell
V9YM.fineOneBox_of_shellBound -> V9YM.cube_diam
V9YM.fineOneBox_of_shellBound -> V9YM.cube_shell_oneBoxSum
V9YM.fineOneBox_of_shellBound -> V9YM.one_le_card_cube
V9YM.fineOneBox_of_shellBound -> V9YM.univ_diam
V9YM.fineOneBox_of_shellBound_linear -> V9YM.fineOneBox_of_shellBound
V9YM.fineStructureByPaths_of_shell -> ProofPhase.OneBox.IsInfluenceBoundOn.congr_simp
V9YM.fineStructureByPaths_of_shell -> ProofPhase.OneBox2.wilsonBlockSpec
V9YM.fineStructureByPaths_of_shell -> ProofPhase.OneBox2.wilsonBoxSpec_covariant
V9YM.fineStructureByPaths_of_shell -> V9YM.FineStructureByPaths
V9YM.fineStructureByPaths_of_shell -> V9YM.WilsonShellByPathsAll
V9YM.fineStructureByPaths_of_shell -> V9YM.blockCell_influence_zero
V9YM.fineStructureByPaths_of_shell -> V9YM.cellGeometry_blockCell
V9YM.fineStructureByPaths_of_shell -> V9YM.tail_nonneg'
V9YM.fourteen_lt_cube -> V9YM.one_add_sqrt_two_cube
V9YM.frozenFamily -> V9YM.ordered
V9YM.frozen_separates -> ProofPhase.Unified.HandoverSideRunning
V9YM.frozen_separates -> V9YM.frozenFamily
V9YM.frozen_separates -> V9YM.handoverSide_ordered_iff
V9YM.gaugeSpec_congr -> AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat
V9YM.gaugeSpec_congr -> AreaLaw.Concrete.instHasHaarProbabilitySU2
V9YM.gaugeSpec_congr -> OneScale.Gauge.gaugeSpec
V9YM.gaugeSpec_congr -> ProofPhase.wilsonWeight
V9YM.gaugeSpec_congr -> plaquetteHolonomy_dependsOn
V9YM.gridPathSum_closed -> V9YM.GridPathSum
V9YM.gridPathSum_closed -> V9YM.box_exists
V9YM.handoverSideRunning_anti -> ProofPhase.Unified.HandoverSideRunning
V9YM.handoverSideRunning_empty -> ProofPhase.Unified.HandoverSideRunning
V9YM.handoverSideRunning_univ_iff -> ProofPhase.Unified.HandoverSide
V9YM.handoverSideRunning_univ_iff -> ProofPhase.Unified.HandoverSideRunning
V9YM.handoverSide_cutoff_restrict -> ProofPhase.Unified.HandoverSide
V9YM.handoverSide_iff_forall_running -> V9YM.handoverSideRunning_univ_iff
V9YM.handoverSide_mono_factor -> ProofPhase.Unified.HandoverSide
V9YM.handoverSide_mono_factor -> ProofPhase.Unified.twistCertN_mono
V9YM.handoverSide_ordered_iff -> ProofPhase.Unified.HandoverSide
V9YM.handoverSide_ordered_iff -> V9YM.cert_ordered_iff
V9YM.handoverSide_ordered_iff -> V9YM.threshold_eq
V9YM.handoverSide_uniform -> V9YM.handoverSide_ordered_iff
V9YM.hasSum_tail -> V9YM.tail
V9YM.hy_num -> V9YM.Lside
V9YM.hy_num -> V9YM.exp_le_inv_one_sub
V9YM.hy_num -> V9YM.seven_rho_le
V9YM.isInfluenceBoundOn_mono -> ProofPhase.OneBox.IsInfluenceBoundOn
V9YM.log_lt_three_log -> V9YM.fourteen_lt_cube
V9YM.mem_seg -> V9YM.seg
V9YM.mul_cyc_block_le -> V9YM.abs_mul_ediv_sub_le
V9YM.mul_cyc_block_le -> V9YM.blockCoord_sub
V9YM.mul_cyc_block_le -> V9YM.cyc_le_natAbs
V9YM.mul_siteDist_block_le -> OneScale.LinkDist.cyc_le_siteDist
V9YM.mul_siteDist_block_le -> V9YM.blockSite
V9YM.mul_siteDist_block_le -> V9YM.mul_cyc_block_le
V9YM.norm_secN_ordered -> V9YM.secN_ordered
V9YM.not_pathSumBelow_single -> OneScale.LinkDist.siteDist_self
V9YM.not_pathSumBelow_single -> ProofPhase.OneBox.boxReach
V9YM.not_pathSumBelow_single -> V9YM.PathSumBelow
V9YM.not_pathSumBelow_single -> V9YM.d_mul_rho_lt_one
V9YM.not_pathSumBelow_single -> V9YM.rho_ge
V9YM.not_pathSumBelow_single -> V9YM.siteDist_single
V9YM.not_pathSumBelow_single -> V9YM.tail_nonneg
V9YM.oneBoxSum_of_handoverSide -> V9YM.oneBoxSum_of_paths
V9YM.oneBoxSum_of_handoverSide -> V9YM.pathDominated_of_handoverSide
V9YM.oneBoxSum_of_paths -> ProofPhase.OneBox.OneBoxSum
V9YM.oneBoxSum_of_paths -> V9YM.PathDominated
V9YM.oneBoxSum_of_paths -> V9YM.PathSumBelow
V9YM.one_le_Lside -> V9YM.Lside
V9YM.one_le_card_cube -> V9YM.card_cube
V9YM.ordered_nonneg -> V9YM.ordered
V9YM.pathDominated_of_handoverSide -> V9YM.InfluenceByPaths
V9YM.pathDominated_of_handoverSide -> V9YM.d_mul_rho_lt_one
V9YM.pathDominated_of_handoverSide -> V9YM.slabRatio_le
V9YM.ratio -> ProofPhase.Unified.sec0N
V9YM.ratio -> ProofPhase.Unified.secN
V9YM.ratio_le_of_cert -> ProofPhase.Unified.sec0N_nonneg
V9YM.ratio_le_of_cert -> ProofPhase.Unified.twistCertN
V9YM.ratio_le_of_cert -> V9YM.ratio
V9YM.ratio_nonneg -> ProofPhase.Unified.sec0N_nonneg
V9YM.ratio_nonneg -> V9YM.ratio
V9YM.rho_ge -> V9YM.ρ₀
V9YM.rho_le -> ProofPhase.Unified.sqrt_two_sub_one_pos
V9YM.sec0N_ordered -> ProofPhase.Unified.sec0N
V9YM.sec0N_ordered -> V9YM.ordered
V9YM.sec0N_ordered -> V9YM.sum_ite_vadd
V9YM.sec0N_two -> ProofPhase.Unified.sec0N
V9YM.sec0N_two -> V9YM.univ_zmod_two
V9YM.secN_ordered -> ProofPhase.Unified.secN
V9YM.secN_ordered -> ProofPhase.Unified.sum_stdAddChar_neg_mul
V9YM.secN_ordered -> V9YM.ordered
V9YM.secN_ordered -> V9YM.sum_ite_vadd
V9YM.secN_two -> ProofPhase.Unified.secN
V9YM.secN_two -> V9YM.stdAddChar_two_neg_one
V9YM.secN_two -> V9YM.univ_zmod_two
V9YM.seg.eq_1 -> V9YM.seg
V9YM.segX.eq_1 -> V9YM.segX
V9YM.seven_rho_le -> V9YM.rho_le
V9YM.seven_rho_le -> V9YM.ρ₀
V9YM.shellBound_of_paths -> V9YM.WilsonShellBound
V9YM.shellBound_of_paths -> V9YM.WilsonShellByPaths
V9YM.shellBound_of_paths -> V9YM.boxBlock_cube_nonempty
V9YM.shellBound_of_paths -> V9YM.d_mul_rho_lt_one
V9YM.shellBound_of_paths -> V9YM.isInfluenceBoundOn_mono
V9YM.shellBound_of_paths -> V9YM.slabRatio_le
V9YM.shellBound_of_paths -> V9YM.sum_tail_le
V9YM.shell_sub_cubeX -> OneScale.LinkDist.cyc_le_siteDist
V9YM.shell_sub_cubeX -> V9YM.InShell
V9YM.shell_sub_cubeX -> V9YM.cube
V9YM.shell_sub_cubeX -> V9YM.cubeX
V9YM.shell_sub_cubeX -> V9YM.cyc_le_one_rep
V9YM.side_eq -> ProofPhase.Tuning
V9YM.side_eq -> ProofPhase.coarseSide
V9YM.siteDist_cube_le -> OneScale.LinkDist.cyc_sub_le_of_val_le
V9YM.siteDist_cube_le -> OneScale.LinkDist.siteDist_le
V9YM.siteDist_cube_le -> V9YM.cube
V9YM.siteDist_cube_le -> V9YM.mem_seg
V9YM.siteDist_le_mul_block -> OneScale.LinkDist.cyc_le_siteDist
V9YM.siteDist_le_mul_block -> OneScale.LinkDist.siteDist_le
V9YM.siteDist_le_mul_block -> V9YM.blockSite
V9YM.siteDist_le_mul_block -> V9YM.cyc_le_mul_cyc_block
V9YM.siteDist_single -> OneScale.LinkDist.cyc_le_siteDist
V9YM.siteDist_single -> OneScale.LinkDist.cyc_zero
V9YM.siteDist_single -> OneScale.LinkDist.siteDist_le
V9YM.siteDist_single -> V9YM.cyc_one_eq
V9YM.siteDist_sub_right -> OneScale.LinkDist.siteDist
V9YM.slabRatio -> ProofPhase.Unified.kpow
V9YM.slabRatio -> V9YM.Outside
V9YM.slabRatio -> V9YM.ratio
V9YM.slabRatio_le -> ProofPhase.Unified.HandoverSide
V9YM.slabRatio_le -> ProofPhase.Unified.kpow_nonneg
V9YM.slabRatio_le -> ProofPhase.Unified.sqrt_two_sub_one_pos
V9YM.slabRatio_le -> ProofPhase.Unified.twistCertN_kpow
V9YM.slabRatio_le -> V9YM.ratio_le_of_cert
V9YM.slabRatio_le -> V9YM.slabRatio
V9YM.sum_cube_depth -> V9YM.card_seg
V9YM.sum_cube_depth -> V9YM.cube
V9YM.sum_cube_depth -> V9YM.depth
V9YM.sum_cyc_le -> OneScale.LinkDist.cyc_eq_min
V9YM.sum_cyc_le -> V9YM.geom_range_le
V9YM.sum_cyc_le -> V9YM.sum_val
V9YM.sum_depth_le -> V9YM.depth
V9YM.sum_depth_le -> V9YM.geom_range_le
V9YM.sum_depth_le -> V9YM.seg
V9YM.sum_prod_cyc -> FinLatticeSites
V9YM.sum_prod_cyc -> OneScale.LinkDist.cyc
V9YM.sum_prod_cyc -> V9YM.sum_sub_const
V9YM.sum_tail_le -> OneScale.LinkDist.cyc_le_siteDist
V9YM.sum_tail_le -> OneScale.LinkDist.cyc_sub_comm
V9YM.sum_tail_le -> V9YM.seven_rho_le
V9YM.sum_tail_le -> V9YM.sum_cyc_le
V9YM.sum_tail_le -> V9YM.sum_prod_cyc
V9YM.sum_tail_le -> V9YM.tail_nonneg'
V9YM.tail.eq_1 -> V9YM.tail
V9YM.tail_mono -> V9YM.tail
V9YM.tail_nonneg -> V9YM.tail
V9YM.tail_nonneg' -> V9YM.tail
V9YM.three_boxes_seam_num' -> ProofPhase.Unified.sqrt_two_sub_one_pos
V9YM.three_boxes_seam_num' -> ProofPhase.Unified.threeBox
V9YM.threshold_eq -> ProofPhase.Unified.sqrt_two_sub_one_pos
V9YM.twistMean_eq -> V9YM.twistMean
V9YM.twistMean_influence -> V9YM.abs_twistMean_sub_mid
V9YM.univ_diam -> OneScale.LinkDist.cyc_le_val
V9YM.univ_diam -> OneScale.LinkDist.siteDist_le
V9YM.univ_pathSumBelow -> ProofPhase.OneBox.boxReach
V9YM.univ_pathSumBelow -> V9YM.PathSumBelow
V9YM.univ_pathSumBelow -> V9YM.ρ₀
V9YM.wilsonBoxSpec_influence_zero -> OneScale.BM.meas
V9YM.wilsonBoxSpec_influence_zero -> ProofPhase.OneBox.IsInfluenceBoundOn
V9YM.wilsonBoxSpec_influence_zero -> ProofPhase.OneBox2.measurable_liftMap
V9YM.wilsonBoxSpec_influence_zero -> ProofPhase.OneBox2.wilsonBoxSpec
V9YM.wilsonBoxSpec_influence_zero -> V9YM.gaugeSpec_congr
gaugeReTr -> gaugeTrace
gaugeTrace -> HasGaugeTrace
gaugeTransformConnection -> GaugeConnection
gaugeTransformConnection -> GaugeTransform
gaugeTransformConnection -> siteShift
haarG -> HasHaarProbability
instDecidableEqLatticeLink -> instDecidableEqLatticeLink.decEq
instDecidableEqLatticeLink.decEq -> instDecidableEqLatticeLink.decEq.match_1
instDecidableEqLatticeLink.decEq.match_1 -> FinLatticeSites
instDecidableEqLatticeLink.decEq.match_1 -> LatticeLink
instIsProbabilityMeasureHaarG -> HasHaarProbability.isProb
instIsProbabilityMeasureHaarG -> haarG
plaqLinks -> LatticeLink
plaqLinks -> LatticePlaquette
plaqLinks -> LatticePlaquette.boundaryLinks.match_1
plaqLinks -> siteShift
plaquetteHolonomy -> GaugeConnection
plaquetteHolonomy -> LatticePlaquette
plaquetteHolonomy -> LatticePlaquette.boundaryLinks.match_1
plaquetteHolonomy -> siteShift
plaquetteHolonomy_dependsOn -> LinkDep
plaquetteHolonomy_dependsOn -> plaqLinks
plaquetteHolonomy_dependsOn -> plaquetteHolonomy
siteShift -> FinLatticeSites
siteShift_comm -> siteShift
xp -> gaugeReTr
xp -> plaquetteHolonomy
```

## Redundant direct edges starting in V9YM

| from | to | implied via |
|---|---|---|
| `V9YM.Concl` | `V9YM.Input` | `V9YM.Input.hN` |
| `V9YM.Concl` | `V9YM.Outside` | `V9YM.slabRatio` |
| `V9YM.FineStructureByPaths` | `AreaLaw.Concrete.SU2` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` |
| `V9YM.FineStructureByPaths` | `AreaLaw.Concrete.instIsTopologicalGroupSU2` | `AreaLaw.Concrete.instHasHaarProbabilitySU2` |
| `V9YM.FineStructureByPaths` | `FinLatticeSites` | `GaugeTransform` |
| `V9YM.FineStructureByPaths` | `GaugeConnection` | `ProofPhase.wilsonMeasure` |
| `V9YM.FineStructureByPaths` | `GaugeTransform` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.FineStructureByPaths` | `LatticeLink` | `GaugeConnection` |
| `V9YM.FineStructureByPaths` | `OneScale.LinkDist.siteDist` | `ProofPhase.V3.CellGeometry` |
| `V9YM.FineStructureByPaths` | `ProofPhase.Tuning` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.FineStructureByPaths` | `ProofPhase.coarseSide` | `ProofPhase.V3.CellGeometry` |
| `V9YM.GridPathSum` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.GridPathSum` | `OneScale.LinkDist.siteDist` | `ProofPhase.OneBox.boxReach` |
| `V9YM.GridPathSum` | `ProofPhase.coarseSide` | `ProofPhase.instNeZeroNatCoarseSide` |
| `V9YM.InShell` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.InfluenceByPaths` | `V9YM.Outside` | `V9YM.slabRatio` |
| `V9YM.WilsonShellBound` | `AreaLaw.Concrete.SU2` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.WilsonShellBound` | `FinLatticeSites` | `GaugeTransform` |
| `V9YM.WilsonShellBound` | `GaugeTransform` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.WilsonShellBound` | `LatticeLink` | `ProofPhase.OneBox.boxBlock` |
| `V9YM.WilsonShellBound` | `ProofPhase.Tuning` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.WilsonShellBound` | `ProofPhase.coarseSide` | `ProofPhase.instNeZeroNatCoarseSide` |
| `V9YM.WilsonShellBound` | `instDecidableEqLatticeLink` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.WilsonShellByPaths` | `AreaLaw.Concrete.SU2` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.WilsonShellByPaths` | `FinLatticeSites` | `GaugeTransform` |
| `V9YM.WilsonShellByPaths` | `GaugeTransform` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.WilsonShellByPaths` | `LatticeLink` | `ProofPhase.OneBox.boxBlock` |
| `V9YM.WilsonShellByPaths` | `OneScale.LinkDist.siteDist` | `V9YM.InShell` |
| `V9YM.WilsonShellByPaths` | `ProofPhase.Tuning` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.WilsonShellByPaths` | `ProofPhase.coarseSide` | `ProofPhase.instNeZeroNatCoarseSide` |
| `V9YM.WilsonShellByPaths` | `V9YM.Outside` | `V9YM.slabRatio` |
| `V9YM.WilsonShellByPaths` | `instDecidableEqLatticeLink` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.WilsonShellByPathsAll` | `AreaLaw.Concrete.SU2` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.WilsonShellByPathsAll` | `FinLatticeSites` | `GaugeTransform` |
| `V9YM.WilsonShellByPathsAll` | `GaugeTransform` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.WilsonShellByPathsAll` | `LatticeLink` | `ProofPhase.OneBox.boxBlock` |
| `V9YM.WilsonShellByPathsAll` | `OneScale.LinkDist.siteDist` | `V9YM.InShell` |
| `V9YM.WilsonShellByPathsAll` | `ProofPhase.Tuning` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.WilsonShellByPathsAll` | `ProofPhase.coarseSide` | `ProofPhase.instNeZeroNatCoarseSide` |
| `V9YM.WilsonShellByPathsAll` | `V9YM.Outside` | `V9YM.slabRatio` |
| `V9YM.WilsonShellByPathsAll` | `instDecidableEqLatticeLink` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.abs_sub_le_of_twistCert` | `ProofPhase.Unified.sec0N` | `ProofPhase.Unified.twistCertN` |
| `V9YM.abs_sub_le_of_twistCert` | `ProofPhase.Unified.secN` | `ProofPhase.Unified.twistCertN` |
| `V9YM.abs_twistMean_sub_mid` | `ProofPhase.Unified.twistCertN` | `V9YM.abs_sub_le_of_twistCert` |
| `V9YM.abs_twistMean_sub_mid` | `V9YM.twistMean` | `V9YM.twistMean_eq` |
| `V9YM.blockCell` | `FinLatticeSites` | `V9YM.blockSite` |
| `V9YM.blockCell.eq_1` | `FinLatticeSites` | `V9YM.blockCell` |
| `V9YM.blockCell.eq_1` | `LatticeLink` | `V9YM.blockCell` |
| `V9YM.blockCell.eq_1` | `ProofPhase.Tuning` | `V9YM.blockCell` |
| `V9YM.blockCell.eq_1` | `ProofPhase.coarseSide` | `V9YM.blockCell` |
| `V9YM.blockCell.eq_1` | `V9YM.blockSite` | `V9YM.blockCell` |
| `V9YM.blockCell_influence_zero` | `AreaLaw.Concrete.SU2` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.blockCell_influence_zero` | `AreaLaw.Concrete.instFintypeLatticeLink` | `ProofPhase.OneBox.boxBlock` |
| `V9YM.blockCell_influence_zero` | `AreaLaw.Concrete.instFintypeLatticePlaquette` | `OneScale.Gauge.touching` |
| `V9YM.blockCell_influence_zero` | `FinLatticeSites` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.blockCell_influence_zero` | `LatticeLink` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.blockCell_influence_zero` | `LatticePlaquette` | `AreaLaw.Concrete.instFintypeLatticePlaquette` |
| `V9YM.blockCell_influence_zero` | `OneScale.Gauge.touching` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.blockCell_influence_zero` | `OneScale.LinkDist.linkDist` | `OneScale.LinkDist.linkDist_le_one_of_plaq` |
| `V9YM.blockCell_influence_zero` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.linkDist` |
| `V9YM.blockCell_influence_zero` | `ProofPhase.OneBox.IsInfluenceBoundOn` | `V9YM.wilsonBoxSpec_influence_zero` |
| `V9YM.blockCell_influence_zero` | `ProofPhase.OneBox2.cellPre` | `ProofPhase.OneBox2.mem_cellPre` |
| `V9YM.blockCell_influence_zero` | `ProofPhase.OneBox2.wilsonBoxSpec` | `V9YM.wilsonBoxSpec_influence_zero` |
| `V9YM.blockCell_influence_zero` | `ProofPhase.Tuning` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.blockCell_influence_zero` | `ProofPhase.Tuning.ℓ_pos` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.blockCell_influence_zero` | `ProofPhase.coarseSide` | `ProofPhase.instNeZeroNatCoarseSide` |
| `V9YM.blockCell_influence_zero` | `V9YM.blockSite` | `V9YM.blockCell` |
| `V9YM.blockCell_influence_zero` | `instDecidableEqLatticeLink` | `OneScale.Gauge.touching` |
| `V9YM.blockCell_influence_zero` | `plaqLinks` | `OneScale.Gauge.touching` |
| `V9YM.blockSite.eq_1` | `FinLatticeSites` | `V9YM.blockSite` |
| `V9YM.blockSite.eq_1` | `V9YM.blockCoord` | `V9YM.blockSite` |
| `V9YM.boxBlock_cube_nonempty` | `AreaLaw.Concrete.instFintypeLatticeLink` | `ProofPhase.OneBox.boxBlock` |
| `V9YM.boxBlock_cube_nonempty` | `FinLatticeSites` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.boxBlock_cube_nonempty` | `LatticeLink` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.boxBlock_cube_nonempty` | `V9YM.seg` | `V9YM.cube` |
| `V9YM.boxRatio_le` | `ProofPhase.Unified.SeamDefect` | `ProofPhase.Unified.three_boxes_seam` |
| `V9YM.boxRatio_le` | `ProofPhase.Unified.kjoin` | `ProofPhase.Unified.kjoin_nonneg` |
| `V9YM.boxRatio_le` | `ProofPhase.Unified.kjoin_nonneg` | `ProofPhase.Unified.three_boxes_seam` |
| `V9YM.boxRatio_le` | `ProofPhase.Unified.sec0N` | `ProofPhase.Unified.HandoverSide` |
| `V9YM.boxRatio_le` | `ProofPhase.Unified.secN` | `ProofPhase.Unified.HandoverSide` |
| `V9YM.boxRatio_le` | `ProofPhase.Unified.sqrt_two_sub_one_pos` | `V9YM.three_boxes_seam_num'` |
| `V9YM.boxRatio_le` | `V9YM.Outside` | `V9YM.boxRatio` |
| `V9YM.boxReach_cube_le` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.boxReach_cube_le` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.siteDist_triangle` |
| `V9YM.boxReach_cube_le` | `V9YM.cube` | `V9YM.siteDist_cube_le` |
| `V9YM.box_exists` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.box_exists` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_val` |
| `V9YM.box_exists` | `OneScale.LinkDist.cyc_le_val` | `V9YM.cube_diam` |
| `V9YM.box_exists` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.siteDist_le` |
| `V9YM.box_exists` | `OneScale.LinkDist.siteDist_le` | `V9YM.cube_diam` |
| `V9YM.box_exists` | `ProofPhase.OneBox.boxReach` | `V9YM.cube_pathSumBelow` |
| `V9YM.box_exists` | `V9YM.Lside` | `V9YM.cube_pathSumBelow` |
| `V9YM.box_exists` | `V9YM.PathSumBelow` | `V9YM.cube_pathSumBelow` |
| `V9YM.box_exists` | `V9YM.card_cube` | `V9YM.cube_pathSumBelow` |
| `V9YM.box_exists` | `V9YM.cube` | `V9YM.card_cube` |
| `V9YM.box_exists` | `V9YM.ρ₀` | `V9YM.cube_pathSumBelow` |
| `V9YM.card` | `ProofPhase.API.OpenStep` | `ProofPhase.API.YangMills.problem` |
| `V9YM.card` | `ProofPhase.API.Problem` | `ProofPhase.API.YangMills.problem` |
| `V9YM.card` | `ProofPhase.API.YangMills.problem` | `V9YM.card_concl_of_handoverSide` |
| `V9YM.card` | `ProofPhase.Unified.HandoverSide` | `V9YM.cardInput` |
| `V9YM.card` | `V9YM.Input` | `V9YM.Concl` |
| `V9YM.card` | `V9YM.Input.hN` | `V9YM.Concl` |
| `V9YM.card` | `V9YM.Outside` | `V9YM.Concl` |
| `V9YM.card` | `V9YM.cardInput` | `V9YM.card_concl_of_handoverSide` |
| `V9YM.cardInput` | `ProofPhase.Unified.CentreSym` | `V9YM.slabRatio_le` |
| `V9YM.cardInput` | `ProofPhase.Unified.HandoverSide` | `V9YM.slabRatio_le` |
| `V9YM.cardInput` | `ProofPhase.Unified.kpow` | `ProofPhase.Unified.kpow_nonneg` |
| `V9YM.cardInput` | `ProofPhase.Unified.kpow_nonneg` | `V9YM.slabRatio_le` |
| `V9YM.cardInput` | `V9YM.Outside` | `V9YM.slabRatio` |
| `V9YM.cardInput` | `V9YM.ratio` | `V9YM.ratio_nonneg` |
| `V9YM.cardInput` | `V9YM.slabRatio` | `V9YM.slabRatio_le` |
| `V9YM.cardInputBox` | `ProofPhase.Unified.HandoverSide` | `V9YM.boxRatio_le` |
| `V9YM.cardInputBox` | `ProofPhase.Unified.SeamDefect` | `V9YM.boxRatio_le` |
| `V9YM.cardInputBox` | `ProofPhase.Unified.kjoin` | `ProofPhase.Unified.kjoin_nonneg` |
| `V9YM.cardInputBox` | `ProofPhase.Unified.kjoin_nonneg` | `V9YM.boxRatio_le` |
| `V9YM.cardInputBox` | `V9YM.Outside` | `V9YM.boxRatio` |
| `V9YM.cardInputBox` | `V9YM.boxRatio` | `V9YM.boxRatio_le` |
| `V9YM.cardInputBox` | `V9YM.ratio` | `V9YM.boxRatio` |
| `V9YM.card_concl_of_handoverSide` | `ProofPhase.API.Problem` | `ProofPhase.API.Problem.holds` |
| `V9YM.card_concl_of_handoverSide` | `ProofPhase.API.YangMills.problem` | `V9YM.card_open_of_handoverSide` |
| `V9YM.card_concl_of_handoverSide` | `ProofPhase.Unified.CentreSym` | `V9YM.cardInput` |
| `V9YM.card_concl_of_handoverSide` | `ProofPhase.Unified.HandoverSide` | `V9YM.cardInput` |
| `V9YM.card_concl_of_handoverSide` | `V9YM.Outside` | `V9YM.cardInput` |
| `V9YM.card_concl_of_handoverSide` | `V9YM.cardInput` | `V9YM.card_open_of_handoverSide` |
| `V9YM.card_concl_of_handoverSide_seam` | `ProofPhase.API.Problem` | `ProofPhase.API.Problem.holds` |
| `V9YM.card_concl_of_handoverSide_seam` | `ProofPhase.API.YangMills.problem` | `V9YM.card_open_of_handoverSide_seam` |
| `V9YM.card_concl_of_handoverSide_seam` | `ProofPhase.Unified.HandoverSide` | `V9YM.cardInputBox` |
| `V9YM.card_concl_of_handoverSide_seam` | `ProofPhase.Unified.SeamDefect` | `V9YM.cardInputBox` |
| `V9YM.card_concl_of_handoverSide_seam` | `V9YM.Outside` | `V9YM.cardInputBox` |
| `V9YM.card_concl_of_handoverSide_seam` | `V9YM.cardInputBox` | `V9YM.card_open_of_handoverSide_seam` |
| `V9YM.card_cube` | `FinLatticeSites` | `V9YM.cube` |
| `V9YM.card_cube` | `V9YM.seg` | `V9YM.card_seg` |
| `V9YM.card_cubeX_le` | `FinLatticeSites` | `V9YM.cubeX` |
| `V9YM.card_cubeX_le` | `V9YM.segX` | `V9YM.cubeX` |
| `V9YM.card_holds` | `ProofPhase.API.Problem.holds` | `V9YM.card` |
| `V9YM.card_holds` | `ProofPhase.Unified.HandoverSide` | `V9YM.card` |
| `V9YM.card_holds` | `V9YM.Concl` | `V9YM.card` |
| `V9YM.card_holds` | `V9YM.Input` | `V9YM.Concl` |
| `V9YM.card_holds` | `V9YM.Input.hN` | `V9YM.Concl` |
| `V9YM.card_open_of_handoverSide` | `ProofPhase.API.Problem` | `ProofPhase.API.YangMills.problem` |
| `V9YM.card_open_of_handoverSide` | `ProofPhase.API.YangMills.Input` | `ProofPhase.API.YangMills.problem` |
| `V9YM.card_open_of_handoverSide` | `ProofPhase.Unified.CentreSym` | `V9YM.cardInput` |
| `V9YM.card_open_of_handoverSide` | `ProofPhase.Unified.HandoverSide` | `V9YM.cardInput` |
| `V9YM.card_open_of_handoverSide` | `V9YM.Outside` | `V9YM.cardInput` |
| `V9YM.card_open_of_handoverSide_seam` | `ProofPhase.API.Problem` | `ProofPhase.API.YangMills.problem` |
| `V9YM.card_open_of_handoverSide_seam` | `ProofPhase.API.YangMills.Input` | `ProofPhase.API.YangMills.problem` |
| `V9YM.card_open_of_handoverSide_seam` | `ProofPhase.Unified.HandoverSide` | `V9YM.cardInputBox` |
| `V9YM.card_open_of_handoverSide_seam` | `ProofPhase.Unified.SeamDefect` | `V9YM.cardInputBox` |
| `V9YM.card_open_of_handoverSide_seam` | `V9YM.Outside` | `V9YM.cardInputBox` |
| `V9YM.cellGeometry_blockCell` | `FinLatticeSites` | `OneScale.LinkDist.linkDist` |
| `V9YM.cellGeometry_blockCell` | `LatticeLink` | `OneScale.LinkDist.linkDist` |
| `V9YM.cellGeometry_blockCell` | `OneScale.LinkDist.linkDist` | `ProofPhase.V3.CellGeometry` |
| `V9YM.cellGeometry_blockCell` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.linkDist` |
| `V9YM.cellGeometry_blockCell` | `ProofPhase.Tuning` | `ProofPhase.Tuning.L₁_pos` |
| `V9YM.cellGeometry_blockCell` | `ProofPhase.Tuning.ℓ_pos` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.cellGeometry_blockCell` | `ProofPhase.coarseSide` | `ProofPhase.V3.CellGeometry` |
| `V9YM.cellGeometry_blockCell` | `V9YM.blockSite` | `V9YM.blockCell` |
| `V9YM.cert_of_ratio_le` | `ProofPhase.Unified.sec0N` | `ProofPhase.Unified.sec0N_nonneg` |
| `V9YM.cert_of_ratio_le` | `ProofPhase.Unified.secN` | `ProofPhase.Unified.twistCertN` |
| `V9YM.cert_ordered_iff` | `ProofPhase.Unified.sec0N` | `ProofPhase.Unified.twistCertN` |
| `V9YM.cert_ordered_iff` | `ProofPhase.Unified.secN` | `ProofPhase.Unified.twistCertN` |
| `V9YM.cert_ordered_iff` | `V9YM.ordered` | `V9YM.norm_secN_ordered` |
| `V9YM.chain_oneBoxSum_of_handoverSide` | `ProofPhase.OneBox.OneBoxSum` | `V9YM.oneBoxSum_of_handoverSide` |
| `V9YM.chain_oneBoxSum_of_handoverSide` | `ProofPhase.Unified.CentreSym` | `V9YM.oneBoxSum_of_handoverSide` |
| `V9YM.chain_oneBoxSum_of_handoverSide` | `ProofPhase.Unified.HandoverSide` | `V9YM.oneBoxSum_of_handoverSide` |
| `V9YM.chain_oneBoxSum_of_handoverSide` | `V9YM.InfluenceByPaths` | `V9YM.oneBoxSum_of_handoverSide` |
| `V9YM.chain_oneBoxSum_of_handoverSide` | `V9YM.chainDist` | `V9YM.chain_pathSumBelow` |
| `V9YM.chain_pathSumBelow` | `ProofPhase.Unified.sqrt_two_sub_one_pos` | `V9YM.rho_le` |
| `V9YM.chain_pathSumBelow` | `V9YM.chainDist` | `V9YM.chain_shell_card` |
| `V9YM.chain_pathSumBelow` | `V9YM.tail` | `V9YM.PathSumBelow` |
| `V9YM.chain_twistMean_influence` | `ProofPhase.Unified.CentreSym` | `ProofPhase.Unified.twistCertN_kpow` |
| `V9YM.chain_twistMean_influence` | `ProofPhase.Unified.kpow` | `ProofPhase.Unified.twistCertN_kpow` |
| `V9YM.chain_twistMean_influence` | `V9YM.twistMean` | `V9YM.twistMean_influence` |
| `V9YM.cube.eq_1` | `FinLatticeSites` | `V9YM.cube` |
| `V9YM.cube.eq_1` | `V9YM.seg` | `V9YM.cube` |
| `V9YM.cubeX.eq_1` | `FinLatticeSites` | `V9YM.cubeX` |
| `V9YM.cubeX.eq_1` | `V9YM.segX` | `V9YM.cubeX` |
| `V9YM.cube_diam` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.cube_diam` | `OneScale.LinkDist.siteDist` | `V9YM.siteDist_cube_le` |
| `V9YM.cube_diam` | `V9YM.cube` | `V9YM.siteDist_cube_le` |
| `V9YM.cube_pathSumBelow` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.cube_pathSumBelow` | `OneScale.LinkDist.siteDist` | `ProofPhase.OneBox.boxReach` |
| `V9YM.cube_pathSumBelow` | `ProofPhase.OneBox.boxReach` | `V9YM.cube_pathSum_le` |
| `V9YM.cube_pathSumBelow` | `V9YM.Lside` | `V9YM.hy_num` |
| `V9YM.cube_pathSumBelow` | `V9YM.cube` | `V9YM.card_cube` |
| `V9YM.cube_pathSumBelow` | `V9YM.seven_rho_le` | `V9YM.hy_num` |
| `V9YM.cube_pathSumBelow` | `V9YM.tail` | `V9YM.PathSumBelow` |
| `V9YM.cube_pathSumBelow` | `V9YM.ρ₀` | `V9YM.cube_pathSum_le` |
| `V9YM.cube_pathSum_le` | `FinLatticeSites` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.cube_pathSum_le` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.cube_pathSum_le` | `OneScale.LinkDist.cyc_le_siteDist` | `V9YM.boxReach_cube_le` |
| `V9YM.cube_pathSum_le` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.cube_pathSum_le` | `ProofPhase.OneBox.boxReach` | `V9YM.boxReach_cube_le` |
| `V9YM.cube_pathSum_le` | `V9YM.cube` | `V9YM.boxReach_cube_le` |
| `V9YM.cube_pathSum_le` | `V9YM.depth` | `V9YM.depth_le` |
| `V9YM.cube_pathSum_le` | `V9YM.seg` | `V9YM.boxReach_cube_le` |
| `V9YM.cube_shell_oneBoxSum` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.cube_shell_oneBoxSum` | `OneScale.LinkDist.siteDist` | `ProofPhase.OneBox.boxReach` |
| `V9YM.cube_shell_oneBoxSum` | `ProofPhase.OneBox.boxReach` | `V9YM.boxReach_cube_le` |
| `V9YM.cube_shell_oneBoxSum` | `V9YM.InShell` | `V9YM.shell_sub_cubeX` |
| `V9YM.cube_shell_oneBoxSum` | `V9YM.cube` | `V9YM.boxReach_cube_le` |
| `V9YM.cube_shell_oneBoxSum` | `V9YM.cubeX` | `V9YM.card_cubeX_le` |
| `V9YM.cube_sub_cubeX` | `FinLatticeSites` | `V9YM.cube` |
| `V9YM.cube_sub_cubeX` | `V9YM.seg` | `V9YM.cube` |
| `V9YM.cube_sub_cubeX` | `V9YM.segX` | `V9YM.cubeX` |
| `V9YM.cyc_le_mul_cyc_block` | `OneScale.LinkDist.cyc` | `V9YM.cyc_le_natAbs` |
| `V9YM.cyc_le_mul_cyc_block` | `V9YM.blockCoord` | `V9YM.blockCoord_sub` |
| `V9YM.cyc_one_eq` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_one_le` |
| `V9YM.depth_le` | `FinLatticeSites` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.depth_le` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_eq_min` |
| `V9YM.depth_le` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.depth_le` | `V9YM.seg` | `V9YM.cube` |
| `V9YM.fineOneBox_of_handoverSide_identification` | `ProofPhase.OneBox.FineOneBox` | `V9YM.fineOneBox_of_paths` |
| `V9YM.fineOneBox_of_handoverSide_identification` | `ProofPhase.Tuning` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_handoverSide_identification` | `ProofPhase.Unified.CentreSym` | `V9YM.fineOneBox_of_paths` |
| `V9YM.fineOneBox_of_handoverSide_identification` | `ProofPhase.Unified.HandoverSide` | `V9YM.fineOneBox_of_paths` |
| `V9YM.fineOneBox_of_handoverSide_identification` | `V9YM.FineStructureByPaths` | `V9YM.fineOneBox_of_paths` |
| `V9YM.fineOneBox_of_handoverSide_identification` | `V9YM.Lside` | `V9YM.gridPathSum_closed` |
| `V9YM.fineOneBox_of_handoverSide_shellPaths` | `ProofPhase.OneBox.FineOneBox` | `V9YM.fineOneBox_of_shellBound` |
| `V9YM.fineOneBox_of_handoverSide_shellPaths` | `ProofPhase.Tuning` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_handoverSide_shellPaths` | `ProofPhase.Unified.CentreSym` | `V9YM.shellBound_of_paths` |
| `V9YM.fineOneBox_of_handoverSide_shellPaths` | `ProofPhase.Unified.HandoverSide` | `V9YM.shellBound_of_paths` |
| `V9YM.fineOneBox_of_handoverSide_shellPaths` | `V9YM.WilsonShellByPaths` | `V9YM.shellBound_of_paths` |
| `V9YM.fineOneBox_of_paths` | `AreaLaw.Concrete.SU2` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` |
| `V9YM.fineOneBox_of_paths` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `AreaLaw.Concrete.instHasHaarProbabilitySU2` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `AreaLaw.Concrete.instIsTopologicalGroupSU2` | `AreaLaw.Concrete.instHasHaarProbabilitySU2` |
| `V9YM.fineOneBox_of_paths` | `AreaLaw.Concrete.instSecondCountableTopologySU2` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `FinLatticeSites` | `GaugeTransform` |
| `V9YM.fineOneBox_of_paths` | `GaugeConnection` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `GaugeTransform` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `LatticeLink` | `GaugeConnection` |
| `V9YM.fineOneBox_of_paths` | `OneScale.BlockSpec` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `OneScale.LinkDist.siteDist` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.ActAdm` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.IsInfluenceBoundOn` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.OneBoxSum` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.SpecCovariant` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.boxBlock` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.boxReach` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.gaugeAct` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.OneBox.liftAct` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.Tuning` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.Tuning.instNeZeroNatSide` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.Unified.CentreSym` | `V9YM.oneBoxSum_of_handoverSide` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.Unified.HandoverSide` | `V9YM.oneBoxSum_of_handoverSide` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.V3.CellGeometry` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.V3.cellLift` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.coarseSide` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.instNeZeroNatCoarseSide` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `ProofPhase.wilsonMeasure` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_paths` | `V9YM.InfluenceByPaths` | `V9YM.FineStructureByPaths` |
| `V9YM.fineOneBox_of_paths` | `V9YM.PathSumBelow` | `V9YM.GridPathSum` |
| `V9YM.fineOneBox_of_paths` | `V9YM.ρ₀` | `V9YM.GridPathSum` |
| `V9YM.fineOneBox_of_paths` | `instDecidableEqLatticeLink` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `AreaLaw.Concrete.SU2` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `AreaLaw.Concrete.instFintypeLatticeLink` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `FinLatticeSites` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.fineOneBox_of_shellBound` | `GaugeTransform` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `LatticeLink` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.fineOneBox_of_shellBound` | `OneScale.LinkDist.siteDist` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.ActAdm` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.FineOneBox` | `ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.IsInfluenceBoundOn` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.OneBoxSum` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.boxBlock` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.boxReach` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.gaugeAct` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox.liftAct` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.OneBox2.wilsonBoxSpec` | `ProofPhase.OneBox2.fineOneBox_of_wilsonOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.Tuning` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.Tuning.instNeZeroNatSide` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.V3.CellGeometry` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.coarseSide` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `ProofPhase.instNeZeroNatCoarseSide` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound` | `V9YM.InShell` | `V9YM.WilsonShellBound` |
| `V9YM.fineOneBox_of_shellBound` | `V9YM.blockCell` | `V9YM.WilsonShellBound` |
| `V9YM.fineOneBox_of_shellBound` | `V9YM.card_cube` | `V9YM.cube_shell_oneBoxSum` |
| `V9YM.fineOneBox_of_shellBound` | `V9YM.cube` | `V9YM.WilsonShellBound` |
| `V9YM.fineOneBox_of_shellBound` | `instDecidableEqLatticeLink` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound_linear` | `ProofPhase.OneBox.FineOneBox` | `V9YM.fineOneBox_of_shellBound` |
| `V9YM.fineOneBox_of_shellBound_linear` | `ProofPhase.Tuning` | `ProofPhase.OneBox.FineOneBox` |
| `V9YM.fineOneBox_of_shellBound_linear` | `V9YM.WilsonShellBound` | `V9YM.fineOneBox_of_shellBound` |
| `V9YM.fineStructureByPaths_of_shell` | `AreaLaw.Concrete.SU2` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` |
| `V9YM.fineStructureByPaths_of_shell` | `AreaLaw.Concrete.instFintypeLatticeLink` | `ProofPhase.OneBox.boxBlock` |
| `V9YM.fineStructureByPaths_of_shell` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `AreaLaw.Concrete.instHasHaarProbabilitySU2` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `AreaLaw.Concrete.instIsTopologicalGroupSU2` | `AreaLaw.Concrete.instHasHaarProbabilitySU2` |
| `V9YM.fineStructureByPaths_of_shell` | `AreaLaw.Concrete.instSecondCountableTopologySU2` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `FinLatticeSites` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.fineStructureByPaths_of_shell` | `GaugeConnection` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `GaugeTransform` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.fineStructureByPaths_of_shell` | `LatticeLink` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.fineStructureByPaths_of_shell` | `OneScale.BlockSpec` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `OneScale.LinkDist.siteDist` | `ProofPhase.V3.CellGeometry` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.OneBox.ActAdm` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.OneBox.IsInfluenceBoundOn` | `ProofPhase.OneBox.IsInfluenceBoundOn.congr_simp` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.OneBox.SpecCovariant` | `ProofPhase.OneBox2.wilsonBoxSpec_covariant` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.OneBox.boxBlock` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.OneBox.gaugeAct` | `ProofPhase.OneBox2.wilsonBoxSpec_covariant` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.OneBox.liftAct` | `ProofPhase.OneBox2.wilsonBoxSpec_covariant` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.OneBox2.wilsonBoxSpec` | `ProofPhase.OneBox2.wilsonBoxSpec_covariant` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.Tuning` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.Tuning.instNeZeroNatSide` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.V3.CellGeometry` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.V3.cellLift` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.coarseSide` | `ProofPhase.V3.CellGeometry` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.instNeZeroNatCoarseSide` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `ProofPhase.wilsonMeasure` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.fineStructureByPaths_of_shell` | `V9YM.InShell` | `V9YM.WilsonShellByPathsAll` |
| `V9YM.fineStructureByPaths_of_shell` | `V9YM.InfluenceByPaths` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `V9YM.Outside` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `V9YM.blockCell` | `V9YM.WilsonShellByPathsAll` |
| `V9YM.fineStructureByPaths_of_shell` | `V9YM.slabRatio` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `V9YM.tail` | `V9YM.FineStructureByPaths` |
| `V9YM.fineStructureByPaths_of_shell` | `instDecidableEqLatticeLink` | `ProofPhase.OneBox2.wilsonBlockSpec` |
| `V9YM.frozen_separates` | `ProofPhase.Unified.HandoverSide` | `V9YM.handoverSide_ordered_iff` |
| `V9YM.frozen_separates` | `ProofPhase.Unified.twistCertN` | `ProofPhase.Unified.HandoverSide` |
| `V9YM.frozen_separates` | `V9YM.cert_ordered_iff` | `V9YM.handoverSide_ordered_iff` |
| `V9YM.frozen_separates` | `V9YM.ordered` | `V9YM.cert_ordered_iff` |
| `V9YM.frozen_separates` | `V9YM.threshold_eq` | `V9YM.handoverSide_ordered_iff` |
| `V9YM.gaugeSpec_congr` | `AreaLaw.Concrete.SU2` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` |
| `V9YM.gaugeSpec_congr` | `AreaLaw.Concrete.instFintypeLatticeLink` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `GaugeConnection` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `LatticeLink` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.gaugeSpec_congr` | `LatticePlaquette` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `OneScale.Gauge.plaqProd` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `OneScale.Gauge.touching` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `OneScale.locSpec` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `OneScale.locZ` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `OneScale.prodMeasure` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `OneScale.splice` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `gaugeReTr` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `haarG` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `instDecidableEqLatticeLink` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `plaqLinks` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `plaquetteHolonomy` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gaugeSpec_congr` | `xp` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.gridPathSum_closed` | `ProofPhase.coarseSide` | `ProofPhase.instNeZeroNatCoarseSide` |
| `V9YM.gridPathSum_closed` | `ProofPhase.instNeZeroNatCoarseSide` | `V9YM.GridPathSum` |
| `V9YM.gridPathSum_closed` | `V9YM.Lside` | `V9YM.box_exists` |
| `V9YM.handoverSideRunning_empty` | `ProofPhase.Unified.sec0N` | `ProofPhase.Unified.HandoverSideRunning` |
| `V9YM.handoverSideRunning_empty` | `ProofPhase.Unified.secN` | `ProofPhase.Unified.HandoverSideRunning` |
| `V9YM.handoverSide_iff_forall_running` | `ProofPhase.Unified.HandoverSide` | `V9YM.handoverSideRunning_univ_iff` |
| `V9YM.handoverSide_iff_forall_running` | `ProofPhase.Unified.HandoverSideRunning` | `V9YM.handoverSideRunning_univ_iff` |
| `V9YM.handoverSide_mono_factor` | `ProofPhase.Unified.twistCertN` | `ProofPhase.Unified.HandoverSide` |
| `V9YM.handoverSide_ordered_iff` | `ProofPhase.Unified.twistCertN` | `ProofPhase.Unified.HandoverSide` |
| `V9YM.handoverSide_ordered_iff` | `V9YM.ordered` | `V9YM.cert_ordered_iff` |
| `V9YM.handoverSide_uniform` | `ProofPhase.Unified.HandoverSide` | `V9YM.handoverSide_ordered_iff` |
| `V9YM.handoverSide_uniform` | `V9YM.ordered` | `V9YM.handoverSide_ordered_iff` |
| `V9YM.hy_num` | `ProofPhase.Unified.sqrt_two_sub_one_pos` | `V9YM.seven_rho_le` |
| `V9YM.hy_num` | `V9YM.ρ₀` | `V9YM.seven_rho_le` |
| `V9YM.isInfluenceBoundOn_mono` | `OneScale.BM` | `ProofPhase.OneBox.IsInfluenceBoundOn` |
| `V9YM.isInfluenceBoundOn_mono` | `OneScale.DepOn` | `ProofPhase.OneBox.IsInfluenceBoundOn` |
| `V9YM.mul_cyc_block_le` | `OneScale.LinkDist.cyc` | `V9YM.cyc_le_natAbs` |
| `V9YM.mul_cyc_block_le` | `V9YM.blockCoord` | `V9YM.blockCoord_sub` |
| `V9YM.mul_siteDist_block_le` | `FinLatticeSites` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.mul_siteDist_block_le` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.mul_siteDist_block_le` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.mul_siteDist_block_le` | `V9YM.blockCoord` | `V9YM.blockSite` |
| `V9YM.norm_secN_ordered` | `ProofPhase.Unified.secN` | `V9YM.secN_ordered` |
| `V9YM.norm_secN_ordered` | `V9YM.ordered` | `V9YM.secN_ordered` |
| `V9YM.not_pathSumBelow_single` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.not_pathSumBelow_single` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_zero` |
| `V9YM.not_pathSumBelow_single` | `OneScale.LinkDist.cyc_zero` | `OneScale.LinkDist.siteDist_self` |
| `V9YM.not_pathSumBelow_single` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.siteDist_self` |
| `V9YM.not_pathSumBelow_single` | `V9YM.cyc_one_eq` | `V9YM.siteDist_single` |
| `V9YM.not_pathSumBelow_single` | `V9YM.tail` | `V9YM.PathSumBelow` |
| `V9YM.not_pathSumBelow_single` | `V9YM.ρ₀` | `V9YM.rho_ge` |
| `V9YM.oneBoxSum_of_handoverSide` | `ProofPhase.OneBox.OneBoxSum` | `V9YM.oneBoxSum_of_paths` |
| `V9YM.oneBoxSum_of_handoverSide` | `ProofPhase.Unified.CentreSym` | `V9YM.pathDominated_of_handoverSide` |
| `V9YM.oneBoxSum_of_handoverSide` | `ProofPhase.Unified.HandoverSide` | `V9YM.pathDominated_of_handoverSide` |
| `V9YM.oneBoxSum_of_handoverSide` | `V9YM.InfluenceByPaths` | `V9YM.pathDominated_of_handoverSide` |
| `V9YM.oneBoxSum_of_handoverSide` | `V9YM.PathSumBelow` | `V9YM.oneBoxSum_of_paths` |
| `V9YM.oneBoxSum_of_paths` | `V9YM.tail` | `V9YM.PathDominated` |
| `V9YM.one_le_card_cube` | `FinLatticeSites` | `V9YM.card_cube` |
| `V9YM.one_le_card_cube` | `V9YM.cube` | `V9YM.card_cube` |
| `V9YM.pathDominated_of_handoverSide` | `ProofPhase.Unified.CentreSym` | `V9YM.slabRatio_le` |
| `V9YM.pathDominated_of_handoverSide` | `ProofPhase.Unified.HandoverSide` | `V9YM.slabRatio_le` |
| `V9YM.pathDominated_of_handoverSide` | `ProofPhase.Unified.sqrt_two_sub_one_pos` | `V9YM.slabRatio_le` |
| `V9YM.pathDominated_of_handoverSide` | `V9YM.PathDominated` | `V9YM.InfluenceByPaths` |
| `V9YM.ratio_le_of_cert` | `ProofPhase.Unified.sec0N` | `ProofPhase.Unified.sec0N_nonneg` |
| `V9YM.ratio_le_of_cert` | `ProofPhase.Unified.secN` | `ProofPhase.Unified.twistCertN` |
| `V9YM.ratio_nonneg` | `ProofPhase.Unified.sec0N` | `ProofPhase.Unified.sec0N_nonneg` |
| `V9YM.ratio_nonneg` | `ProofPhase.Unified.secN` | `V9YM.ratio` |
| `V9YM.shellBound_of_paths` | `AreaLaw.Concrete.SU2` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.shellBound_of_paths` | `AreaLaw.Concrete.instFintypeLatticeLink` | `ProofPhase.OneBox.boxBlock` |
| `V9YM.shellBound_of_paths` | `FinLatticeSites` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.shellBound_of_paths` | `GaugeTransform` | `ProofPhase.OneBox.gaugeAct` |
| `V9YM.shellBound_of_paths` | `LatticeLink` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.shellBound_of_paths` | `OneScale.LinkDist.siteDist` | `V9YM.InShell` |
| `V9YM.shellBound_of_paths` | `ProofPhase.OneBox.ActAdm` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `ProofPhase.OneBox.IsInfluenceBoundOn` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `ProofPhase.OneBox.boxBlock` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `ProofPhase.OneBox.gaugeAct` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `ProofPhase.OneBox.liftAct` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `ProofPhase.OneBox2.wilsonBoxSpec` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `ProofPhase.Tuning` | `ProofPhase.Tuning.instNeZeroNatSide` |
| `V9YM.shellBound_of_paths` | `ProofPhase.Tuning.instNeZeroNatSide` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `ProofPhase.Unified.CentreSym` | `V9YM.slabRatio_le` |
| `V9YM.shellBound_of_paths` | `ProofPhase.Unified.HandoverSide` | `V9YM.slabRatio_le` |
| `V9YM.shellBound_of_paths` | `ProofPhase.Unified.sqrt_two_sub_one_pos` | `V9YM.slabRatio_le` |
| `V9YM.shellBound_of_paths` | `ProofPhase.coarseSide` | `ProofPhase.instNeZeroNatCoarseSide` |
| `V9YM.shellBound_of_paths` | `ProofPhase.instNeZeroNatCoarseSide` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `V9YM.InShell` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `V9YM.Outside` | `V9YM.WilsonShellByPaths` |
| `V9YM.shellBound_of_paths` | `V9YM.blockCell` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `V9YM.cube` | `V9YM.WilsonShellBound` |
| `V9YM.shellBound_of_paths` | `V9YM.slabRatio` | `V9YM.WilsonShellByPaths` |
| `V9YM.shellBound_of_paths` | `V9YM.tail` | `V9YM.WilsonShellByPaths` |
| `V9YM.shellBound_of_paths` | `V9YM.ρ₀` | `V9YM.sum_tail_le` |
| `V9YM.shellBound_of_paths` | `instDecidableEqLatticeLink` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.shell_sub_cubeX` | `FinLatticeSites` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.shell_sub_cubeX` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.shell_sub_cubeX` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.shell_sub_cubeX` | `V9YM.seg` | `V9YM.cube` |
| `V9YM.shell_sub_cubeX` | `V9YM.segX` | `V9YM.cubeX` |
| `V9YM.siteDist_cube_le` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.siteDist_cube_le` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.siteDist_le` |
| `V9YM.siteDist_cube_le` | `V9YM.seg` | `V9YM.cube` |
| `V9YM.siteDist_le_mul_block` | `FinLatticeSites` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.siteDist_le_mul_block` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.siteDist_le_mul_block` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.siteDist_le_mul_block` | `V9YM.blockCoord` | `V9YM.blockSite` |
| `V9YM.siteDist_single` | `FinLatticeSites` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.siteDist_single` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.siteDist_single` | `OneScale.LinkDist.cyc_one_le` | `V9YM.cyc_one_eq` |
| `V9YM.siteDist_single` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.siteDist_sub_right` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.siteDist_sub_right` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.siteDist` |
| `V9YM.slabRatio_le` | `ProofPhase.Unified.CentreSym` | `ProofPhase.Unified.twistCertN_kpow` |
| `V9YM.slabRatio_le` | `ProofPhase.Unified.kpow` | `ProofPhase.Unified.kpow_nonneg` |
| `V9YM.slabRatio_le` | `ProofPhase.Unified.twistCertN` | `ProofPhase.Unified.HandoverSide` |
| `V9YM.slabRatio_le` | `V9YM.Outside` | `V9YM.slabRatio` |
| `V9YM.sum_cube_depth` | `FinLatticeSites` | `V9YM.cube` |
| `V9YM.sum_cube_depth` | `V9YM.seg` | `V9YM.card_seg` |
| `V9YM.sum_cyc_le` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_eq_min` |
| `V9YM.sum_tail_le` | `FinLatticeSites` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.sum_tail_le` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.sum_tail_le` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.cyc_le_siteDist` |
| `V9YM.sum_tail_le` | `ProofPhase.Unified.sqrt_two_sub_one_pos` | `V9YM.seven_rho_le` |
| `V9YM.sum_tail_le` | `V9YM.tail` | `V9YM.tail_nonneg'` |
| `V9YM.sum_tail_le` | `V9YM.ρ₀` | `V9YM.seven_rho_le` |
| `V9YM.twistMean_influence` | `ProofPhase.Unified.twistCertN` | `V9YM.abs_twistMean_sub_mid` |
| `V9YM.twistMean_influence` | `V9YM.twistMean` | `V9YM.abs_twistMean_sub_mid` |
| `V9YM.univ_diam` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.univ_diam` | `OneScale.LinkDist.cyc` | `OneScale.LinkDist.cyc_le_val` |
| `V9YM.univ_diam` | `OneScale.LinkDist.siteDist` | `OneScale.LinkDist.siteDist_le` |
| `V9YM.univ_pathSumBelow` | `FinLatticeSites` | `OneScale.LinkDist.siteDist` |
| `V9YM.univ_pathSumBelow` | `OneScale.LinkDist.siteDist` | `ProofPhase.OneBox.boxReach` |
| `V9YM.univ_pathSumBelow` | `V9YM.tail` | `V9YM.PathSumBelow` |
| `V9YM.wilsonBoxSpec_influence_zero` | `AreaLaw.Concrete.SU2` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` |
| `V9YM.wilsonBoxSpec_influence_zero` | `AreaLaw.Concrete.instFintypeLatticeLink` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `AreaLaw.Concrete.instHasGaugeTraceSU2OfNatNat` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `AreaLaw.Concrete.instHasHaarProbabilitySU2` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `GaugeConnection` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `LatticeLink` | `AreaLaw.Concrete.instFintypeLatticeLink` |
| `V9YM.wilsonBoxSpec_influence_zero` | `LatticePlaquette` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `OneScale.BM` | `OneScale.BM.meas` |
| `V9YM.wilsonBoxSpec_influence_zero` | `OneScale.DepOn` | `ProofPhase.OneBox.IsInfluenceBoundOn` |
| `V9YM.wilsonBoxSpec_influence_zero` | `OneScale.Gauge.gaugeSpec` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `OneScale.Gauge.touching` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `OneScale.splice` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `ProofPhase.OneBox2.cellPre` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `ProofPhase.OneBox2.liftMap` | `ProofPhase.OneBox2.measurable_liftMap` |
| `V9YM.wilsonBoxSpec_influence_zero` | `ProofPhase.V3.cellLift` | `ProofPhase.OneBox2.liftMap` |
| `V9YM.wilsonBoxSpec_influence_zero` | `ProofPhase.V3.cellProj` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `ProofPhase.wilsonWeight` | `ProofPhase.OneBox2.wilsonBoxSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `instDecidableEqLatticeLink` | `OneScale.Gauge.gaugeSpec` |
| `V9YM.wilsonBoxSpec_influence_zero` | `plaqLinks` | `OneScale.Gauge.gaugeSpec` |

All 1013 redundant edges (including the copied D6 modules): `dag/layer-redundant.tsv`.
