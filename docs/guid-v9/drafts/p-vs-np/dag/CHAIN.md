# Dependency chain of the GUID v9 P vs NP project (theorem layer)

Nodes: 215 (theorems and hand-written definitions reachable from `V9PNP`, compiler-generated structure machinery contracted). Direct edges: 703. After transitive reduction: 352. Edges implied by a longer path: 351 (networkx agrees).

An edge `a -> b` means the statement or proof of `a` mentions `b` directly. A redundant edge is a direct mention also reached through a longer chain; it is a candidate shortcut to inspect, not proof that the mention can be deleted (the longer chain may pass through statements that do not supply what the direct mention supplies).

## Reduced chain (every edge not implied by a longer path)

```
ArsenalCore.Matrix.Earlier -> ArsenalCore.Matrix.Table
ArsenalCore.Matrix.close -> ArsenalCore.Matrix.path
ArsenalCore.Matrix.close_cases -> ArsenalCore.Matrix.close
ArsenalCore.Matrix.close_cases -> ArsenalCore.Matrix.path_succ_iff
ArsenalCore.Matrix.close_intro -> ArsenalCore.Matrix.close
ArsenalCore.Matrix.close_intro -> ArsenalCore.Matrix.path_succ_iff
ArsenalCore.Matrix.close_lt -> ArsenalCore.Matrix.close
ArsenalCore.Matrix.close_lt -> ArsenalCore.Matrix.path_lt
ArsenalCore.Matrix.close_of_use -> ArsenalCore.Matrix.path_bound
ArsenalCore.Matrix.close_of_use -> ArsenalCore.Matrix.path_of_use
ArsenalCore.Matrix.close_reduce -> ArsenalCore.Matrix.close_lt
ArsenalCore.Matrix.close_reduce -> ArsenalCore.Matrix.close_of_use
ArsenalCore.Matrix.close_reduce -> ArsenalCore.Matrix.close_trans
ArsenalCore.Matrix.close_reduce -> ArsenalCore.Matrix.earlier_reduce
ArsenalCore.Matrix.close_reduce -> ArsenalCore.Matrix.path_sub
ArsenalCore.Matrix.close_reduce -> ArsenalCore.Matrix.redundant_iff
ArsenalCore.Matrix.close_trans -> ArsenalCore.Matrix.path_bound
ArsenalCore.Matrix.close_trans -> ArsenalCore.Matrix.path_trans
ArsenalCore.Matrix.draftUses -> ArsenalCore.Matrix.Table
ArsenalCore.Matrix.earlier_reduce -> ArsenalCore.Matrix.earlier_sub
ArsenalCore.Matrix.earlier_reduce -> ArsenalCore.Matrix.reduce_le
ArsenalCore.Matrix.earlier_sub -> ArsenalCore.Matrix.Earlier
ArsenalCore.Matrix.instDecidableEarlier -> ArsenalCore.Matrix.Earlier
ArsenalCore.Matrix.path -> ArsenalCore.Matrix.Table
ArsenalCore.Matrix.path_bound -> ArsenalCore.Matrix.Earlier
ArsenalCore.Matrix.path_bound -> ArsenalCore.Matrix.close_intro
ArsenalCore.Matrix.path_bound -> ArsenalCore.Matrix.path_mono
ArsenalCore.Matrix.path_lt -> ArsenalCore.Matrix.Earlier
ArsenalCore.Matrix.path_lt -> ArsenalCore.Matrix.path_succ_iff
ArsenalCore.Matrix.path_mono -> ArsenalCore.Matrix.path_succ
ArsenalCore.Matrix.path_of_use -> ArsenalCore.Matrix.path_succ_iff
ArsenalCore.Matrix.path_sub -> ArsenalCore.Matrix.path_succ_iff
ArsenalCore.Matrix.path_succ -> ArsenalCore.Matrix.path_succ_iff
ArsenalCore.Matrix.path_succ_iff -> ArsenalCore.Matrix.path
ArsenalCore.Matrix.path_trans -> ArsenalCore.Matrix.path_mono
ArsenalCore.Matrix.reduce -> ArsenalCore.Matrix.redundant
ArsenalCore.Matrix.reduce_iff -> ArsenalCore.Matrix.reduce
ArsenalCore.Matrix.reduce_le -> ArsenalCore.Matrix.reduce_iff
ArsenalCore.Matrix.redundant -> ArsenalCore.Matrix.close
ArsenalCore.Matrix.redundant_iff -> ArsenalCore.Matrix.redundant
ProofPhase.API.Problem.holds -> ProofPhase.API.Problem.proved
ProofPhase.API.Problem.proved -> ProofPhase.API.Problem
ProofPhase.Native.fixed_after -> ProofPhase.Native.fixed_after_aux
ProofPhase.Native.length_pairUp -> ProofPhase.Native.pairUp
ProofPhase.Proof.CNF -> ProofPhase.Proof.Clause
ProofPhase.Proof.Edge.HoldsAt -> ProofPhase.Proof.Edge.CPLine
ProofPhase.Proof.Edge.addL -> ProofPhase.Proof.Edge.CPLine
ProofPhase.Proof.Edge.holds_add -> ProofPhase.Proof.Edge.HoldsAt
ProofPhase.Proof.Edge.holds_add -> ProofPhase.Proof.Edge.addL
ProofPhase.Proof.Edge.holds_scale -> ProofPhase.Proof.Edge.HoldsAt
ProofPhase.Proof.Edge.holds_scale -> ProofPhase.Proof.Edge.scaleL
ProofPhase.Proof.Edge.lpVal -> ProofPhase.Proof.Clause
ProofPhase.Proof.Edge.roundL -> ProofPhase.Proof.Edge.CPLine
ProofPhase.Proof.Edge.scaleL -> ProofPhase.Proof.Edge.CPLine
ProofPhase.Proof.Falsifies -> ProofPhase.Proof.Clause
ProofPhase.Proof.Lifting.CPR -> ProofPhase.Proof.Edge.CPLine
ProofPhase.Proof.Lifting.CPRefutes -> ProofPhase.Proof.Lifting.CPR
ProofPhase.Proof.Lifting.CPRefutes -> ProofPhase.Proof.Lifting.cnfAx
ProofPhase.Proof.Lifting.clauseLine -> ProofPhase.Proof.Clause
ProofPhase.Proof.Lifting.clauseLine -> ProofPhase.Proof.Edge.CPLine
ProofPhase.Proof.Lifting.clauseLine -> ProofPhase.Proof.Lifting.sgn
ProofPhase.Proof.Lifting.cnfAx -> ProofPhase.Proof.CNF
ProofPhase.Proof.Lifting.cnfAx -> ProofPhase.Proof.Lifting.clauseLine
ProofPhase.Proof.Lifting.cnfAx -> ProofPhase.Proof.nl
ProofPhase.Proof.Lifting.crossingCost_of_size -> ProofPhase.Unified.CrossingCost
ProofPhase.Proof.Lifting.holds_clauseLine -> ProofPhase.Proof.Edge.HoldsAt
ProofPhase.Proof.Lifting.holds_clauseLine -> ProofPhase.Proof.Edge.lpVal
ProofPhase.Proof.Lifting.holds_clauseLine -> ProofPhase.Proof.Lifting.clauseLine
ProofPhase.Proof.Lifting.size_of_crossingCost_half -> ProofPhase.Unified.np_instance
ProofPhase.Proof.RD -> ProofPhase.Proof.CNF
ProofPhase.Proof.RD.congr_simp -> ProofPhase.Proof.RD
ProofPhase.Proof.RD.nl_inj -> ProofPhase.Proof.nl_nl
ProofPhase.Proof.RD.restr -> ProofPhase.Proof.RD
ProofPhase.Proof.RD.restr -> ProofPhase.Proof.RD.nl_inj
ProofPhase.Proof.RD.restr -> ProofPhase.Proof.mem_rP
ProofPhase.Proof.RD.restr -> ProofPhase.Proof.mem_restrict
ProofPhase.Proof.RD.restr -> ProofPhase.Proof.ne_nl
ProofPhase.Proof.RD.toWD -> ProofPhase.Proof.RD
ProofPhase.Proof.RD.toWD -> ProofPhase.Proof.WD
ProofPhase.Proof.RD.toWD -> ProofPhase.Proof.nl
ProofPhase.Proof.WD -> ProofPhase.Proof.CNF
ProofPhase.Proof.WD.combine -> ProofPhase.Proof.WD.lift
ProofPhase.Proof.WD.combine -> ProofPhase.Proof.WD.trans
ProofPhase.Proof.WD.combine -> ProofPhase.Proof.nl_nl
ProofPhase.Proof.WD.lift -> ProofPhase.Proof.WD
ProofPhase.Proof.WD.lift -> ProofPhase.Proof.WD.sub_insert_of
ProofPhase.Proof.WD.lift -> ProofPhase.Proof.mem_restrict
ProofPhase.Proof.WD.sub_insert_of -> ProofPhase.Proof.Clause
ProofPhase.Proof.WD.trans -> ProofPhase.Proof.WD
ProofPhase.Proof.WD.trans -> ProofPhase.Proof.nl
ProofPhase.Proof.card_fat_rP_le -> ProofPhase.Proof.fat
ProofPhase.Proof.card_fat_rP_le -> ProofPhase.Proof.rP
ProofPhase.Proof.card_restrict_le -> ProofPhase.Proof.mem_restrict
ProofPhase.Proof.exists_heavy -> ProofPhase.Proof.Clause
ProofPhase.Proof.fat -> ProofPhase.Proof.Clause
ProofPhase.Proof.instDecidableFalsifies -> ProofPhase.Proof.Falsifies
ProofPhase.Proof.mem_rP -> ProofPhase.Proof.rP
ProofPhase.Proof.mem_restrict -> ProofPhase.Proof.restrict
ProofPhase.Proof.ne_nl -> ProofPhase.Proof.nl_ne
ProofPhase.Proof.nl_ne -> ProofPhase.Proof.nl
ProofPhase.Proof.nl_nl -> ProofPhase.Proof.nl
ProofPhase.Proof.rP -> ProofPhase.Proof.Clause
ProofPhase.Proof.rP -> ProofPhase.Proof.nl
ProofPhase.Proof.restrict -> ProofPhase.Proof.CNF
ProofPhase.Proof.restrict -> ProofPhase.Proof.nl
ProofPhase.Proof.size_width -> ProofPhase.Proof.size_width_aux
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.RD.congr_simp
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.RD.restr
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.RD.toWD
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.WD.combine
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.card_fat_rP_le
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.card_restrict_le
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.exists_heavy
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.step_arith
ProofPhase.Proof.size_width_aux -> ProofPhase.Proof.thin
ProofPhase.Proof.size_width_exp -> ProofPhase.Proof.size_width
ProofPhase.Proof.thin -> ProofPhase.Proof.fat
ProofPhase.Unified.carries_of_pays -> ProofPhase.Unified.Carries
ProofPhase.Unified.carries_of_pays -> ProofPhase.Unified.Pays
ProofPhase.Unified.carry -> ProofPhase.Unified.Carries
ProofPhase.Unified.crossing_pays -> ProofPhase.Unified.Pays
ProofPhase.Unified.ledger -> ProofPhase.Unified.carries_of_pays
ProofPhase.Unified.ledger -> ProofPhase.Unified.carry
ProofPhase.Unified.ledger -> ProofPhase.Unified.prod_exp_cost
ProofPhase.Unified.np_instance -> ProofPhase.Unified.CrossingCost
ProofPhase.Unified.np_instance -> ProofPhase.Unified.crossing_pays
ProofPhase.Unified.np_instance -> ProofPhase.Unified.size
ProofPhase.Unified.resolution_meets_form -> ProofPhase.Proof.size_width_exp
ProofPhase.Unified.size -> ProofPhase.Unified.ledger
V9PNP.Bridge.CPHard -> ProofPhase.Proof.Lifting.CPRefutes
V9PNP.Bridge.CPHard -> V9PNP.Bridge.cnfOf
V9PNP.Bridge.CPHard -> V9PNP.N2Open.Unsat
V9PNP.Bridge.clauseOf -> ProofPhase.Proof.Clause
V9PNP.Bridge.cnfOf -> ProofPhase.Proof.CNF
V9PNP.Bridge.cnfOf -> V9PNP.Bridge.clauseOf
V9PNP.Bridge.cp_lower_of_open -> V9PNP.Bridge.triangleHard_of_open
V9PNP.Bridge.cp_lower_of_open -> V9PNP.Protocol.cp_to_triangleDag
V9PNP.Bridge.falsifies_clauseOf -> ProofPhase.Proof.Falsifies
V9PNP.Bridge.falsifies_clauseOf -> V9PNP.Bridge.clauseOf
V9PNP.Bridge.falsifies_clauseOf -> V9PNP.N2Open.FalsifiesClause
V9PNP.Bridge.frac_le_one -> V9PNP.N2Open.frac
V9PNP.Bridge.frac_mono -> V9PNP.N2Open.frac
V9PNP.Bridge.randomCP_of_N2 -> V9PNP.Bridge.CPHard
V9PNP.Bridge.randomCP_of_N2 -> V9PNP.Bridge.cp_lower_of_open
V9PNP.Bridge.randomCP_of_N2 -> V9PNP.Bridge.frac_le_one
V9PNP.Bridge.randomCP_of_N2 -> V9PNP.Bridge.frac_mono
V9PNP.Bridge.randomCP_of_N2 -> V9PNP.N2Open.RandomThreeCNFTriangleHard
V9PNP.Bridge.toOpen -> V9PNP.Bridge.cnfOf
V9PNP.Bridge.toOpen -> V9PNP.Bridge.falsifies_clauseOf
V9PNP.Bridge.toOpen -> V9PNP.N2Open.IsTriangle
V9PNP.Bridge.toOpen -> V9PNP.N2Open.TriangleDag
V9PNP.Bridge.toOpen -> V9PNP.Protocol.DagProtocol.cls
V9PNP.Bridge.toOpen -> V9PNP.Protocol.DagProtocol.root_mem
V9PNP.Bridge.toOpen -> V9PNP.Protocol.DagProtocol.root_univ
V9PNP.Bridge.toOpen -> V9PNP.Protocol.DagProtocol.step
V9PNP.Bridge.toOpen -> V9PNP.Protocol.IsTriangle
V9PNP.Bridge.triangleHard_of_open -> V9PNP.Bridge.toOpen
V9PNP.Bridge.triangleHard_of_open -> V9PNP.N2Open.TriangleHard
V9PNP.Card.Input.grows -> V9PNP.Card.Input
V9PNP.Card.Input.grows -> V9PNP.Card.SuperLog
V9PNP.Card.N2 -> ProofPhase.API.OpenStep
V9PNP.Card.N2 -> ProofPhase.Proof.Lifting.CPRefutes
V9PNP.Card.N2 -> ProofPhase.Unified.CrossingCost
V9PNP.Card.Skeleton.P_compl -> V9PNP.Card.Skeleton
V9PNP.Card.Skeleton.P_sub_NP -> V9PNP.Card.Skeleton
V9PNP.Card.Skeleton.compl_compl -> V9PNP.Card.Skeleton
V9PNP.Card.cpCard -> ProofPhase.Proof.Lifting.CPRefutes
V9PNP.Card.cpCard -> V9PNP.Card.problem
V9PNP.Card.cp_not_polyBounded -> ProofPhase.API.Problem.holds
V9PNP.Card.cp_not_polyBounded -> V9PNP.Card.N2
V9PNP.Card.cp_not_polyBounded -> V9PNP.Card.cpCard
V9PNP.Card.not_polyBounded_of_size -> V9PNP.Card.PolyBounded
V9PNP.Card.not_polyBounded_of_size -> V9PNP.Card.SuperLog
V9PNP.Card.not_polyBounded_of_size -> V9PNP.Card.poly_le_exp
V9PNP.Card.np_ne_conp_imp_p_ne_np -> V9PNP.Card.p_eq_np_imp_np_eq_conp
V9PNP.Card.open_step_is_size -> ProofPhase.Proof.Lifting.crossingCost_of_size
V9PNP.Card.open_step_is_size -> ProofPhase.Proof.Lifting.size_of_crossingCost_half
V9PNP.Card.p_eq_np_imp_np_eq_conp -> V9PNP.Card.Skeleton.P_compl
V9PNP.Card.p_eq_np_imp_np_eq_conp -> V9PNP.Card.Skeleton.compl_compl
V9PNP.Card.problem -> ProofPhase.API.OpenStep
V9PNP.Card.problem -> ProofPhase.API.Problem
V9PNP.Card.problem -> ProofPhase.Unified.np_instance
V9PNP.Card.problem -> V9PNP.Card.Input.grows
V9PNP.Card.problem -> V9PNP.Card.not_polyBounded_of_size
V9PNP.Card.r12c_not_derivable -> V9PNP.Card.trivialModel
V9PNP.Card.resolution_not_polyBounded -> ProofPhase.Unified.resolution_meets_form
V9PNP.Card.resolution_not_polyBounded -> V9PNP.Card.not_polyBounded_of_size
V9PNP.Card.trivialModel -> V9PNP.Card.Skeleton
V9PNP.Method.floor_not_fixed -> V9PNP.Method.flipper
V9PNP.Method.pairUp_lowers -> ProofPhase.Native.length_pairUp
V9PNP.Method.pairUp_merges_a_use -> ArsenalCore.Matrix.draftUses
V9PNP.Method.pairUp_merges_a_use -> ArsenalCore.Matrix.path
V9PNP.Method.pairUp_merges_a_use -> ProofPhase.Native.pairUp
V9PNP.Method.pairUp_stops -> ProofPhase.Native.fixed_after
V9PNP.Method.pairUp_stops -> V9PNP.Method.pairUp_lowers
V9PNP.N2Open.RandomThreeCNFTriangleHard -> V9PNP.N2Open.TriangleHard
V9PNP.N2Open.RandomThreeCNFTriangleHard -> V9PNP.N2Open.Unsat
V9PNP.N2Open.RandomThreeCNFTriangleHard -> V9PNP.N2Open.frac
V9PNP.N2Open.TriangleDag.root_mem -> V9PNP.N2Open.TriangleDag
V9PNP.N2Open.TriangleDag.root_univ -> V9PNP.N2Open.TriangleDag
V9PNP.N2Open.TriangleDag.step -> V9PNP.N2Open.FalsifiesClause
V9PNP.N2Open.TriangleDag.step -> V9PNP.N2Open.TriangleDag
V9PNP.N2Open.TriangleDag.tri -> V9PNP.N2Open.IsTriangle
V9PNP.N2Open.TriangleDag.tri -> V9PNP.N2Open.TriangleDag
V9PNP.N2Open.TriangleHard -> V9PNP.N2Open.TriangleDag
V9PNP.N2Open.Unsat -> V9PNP.N2Open.FalsifiesClause
V9PNP.Opt.cone -> ArsenalCore.Matrix.close
V9PNP.Opt.cone_closed -> ArsenalCore.Matrix.close_of_use
V9PNP.Opt.cone_closed -> ArsenalCore.Matrix.close_trans
V9PNP.Opt.cone_closed -> V9PNP.Opt.cone
V9PNP.Opt.cone_needed -> V9PNP.Opt.cone
V9PNP.Opt.fastClose -> V9PNP.Opt.rowsOf
V9PNP.Opt.fastClose_eq_close -> ArsenalCore.Matrix.close_cases
V9PNP.Opt.fastClose_eq_close -> ArsenalCore.Matrix.path_bound
V9PNP.Opt.fastClose_eq_close -> V9PNP.Opt.fastClose
V9PNP.Opt.fastClose_eq_close -> V9PNP.Opt.getD_rowsOf
V9PNP.Opt.fastClose_eq_close -> V9PNP.Opt.testBit_foldl
V9PNP.Opt.fastReduce -> V9PNP.Opt.fastClose
V9PNP.Opt.fastReduce_eq_reduce -> ArsenalCore.Matrix.reduce
V9PNP.Opt.fastReduce_eq_reduce -> V9PNP.Opt.fastClose_eq_close
V9PNP.Opt.fastReduce_eq_reduce -> V9PNP.Opt.fastReduce
V9PNP.Opt.getD_rowsOf -> V9PNP.Opt.length_rowsOf
V9PNP.Opt.length_rowsOf -> V9PNP.Opt.rowsOf
V9PNP.Opt.premises -> ArsenalCore.Matrix.Table
V9PNP.Opt.reduce_card_le -> V9PNP.Opt.filter_length_le
V9PNP.Opt.reduce_card_le -> V9PNP.Opt.reduce_least
V9PNP.Opt.reduce_card_le -> V9PNP.Opt.sum_map_le
V9PNP.Opt.reduce_card_le -> V9PNP.Opt.uses
V9PNP.Opt.reduce_keeps_lines -> ArsenalCore.Matrix.close_reduce
V9PNP.Opt.reduce_least -> ArsenalCore.Matrix.close_cases
V9PNP.Opt.reduce_least -> ArsenalCore.Matrix.close_of_use
V9PNP.Opt.reduce_least -> ArsenalCore.Matrix.close_trans
V9PNP.Opt.reduce_least -> ArsenalCore.Matrix.reduce_le
V9PNP.Opt.reduce_least -> ArsenalCore.Matrix.redundant_iff
V9PNP.Opt.resEx -> ArsenalCore.Matrix.Table
V9PNP.Opt.resEx_dag -> ArsenalCore.Matrix.instDecidableEarlier
V9PNP.Opt.resEx_dag -> V9PNP.Opt.resEx
V9PNP.Opt.resEx_drops_premise -> ArsenalCore.Matrix.reduce
V9PNP.Opt.resEx_drops_premise -> V9PNP.Opt.resEx
V9PNP.Opt.resEx_reach_kept -> ArsenalCore.Matrix.close_reduce
V9PNP.Opt.resEx_reach_kept -> V9PNP.Opt.resEx_dag
V9PNP.Opt.resEx_reduced_invalid -> ArsenalCore.Matrix.reduce
V9PNP.Opt.resEx_reduced_invalid -> V9PNP.Opt.resCl
V9PNP.Opt.resEx_reduced_invalid -> V9PNP.Opt.resEx
V9PNP.Opt.resEx_reduced_invalid -> V9PNP.Opt.validRef
V9PNP.Opt.resEx_valid -> V9PNP.Opt.resCl
V9PNP.Opt.resEx_valid -> V9PNP.Opt.resEx
V9PNP.Opt.resEx_valid -> V9PNP.Opt.validRef
V9PNP.Opt.resolves -> V9PNP.Opt.setEq
V9PNP.Opt.rowBits -> ArsenalCore.Matrix.Table
V9PNP.Opt.rowsOf -> V9PNP.Opt.rowBits
V9PNP.Opt.testBit_foldl -> ArsenalCore.Matrix.Table
V9PNP.Opt.trim -> V9PNP.Opt.cone
V9PNP.Opt.trim_premises -> V9PNP.Opt.premises
V9PNP.Opt.trim_premises -> V9PNP.Opt.trim
V9PNP.Opt.uses -> ArsenalCore.Matrix.Table
V9PNP.Opt.validRef -> V9PNP.Opt.premises
V9PNP.Opt.validRef -> V9PNP.Opt.resolves
V9PNP.Protocol.CPRh -> ProofPhase.Proof.Edge.CPLine
V9PNP.Protocol.CPRh.below -> V9PNP.Protocol.CPRh
V9PNP.Protocol.CPRh.brecOn -> ProofPhase.Proof.Edge.addL
V9PNP.Protocol.CPRh.brecOn -> ProofPhase.Proof.Edge.roundL
V9PNP.Protocol.CPRh.brecOn -> ProofPhase.Proof.Edge.scaleL
V9PNP.Protocol.CPRh.brecOn -> V9PNP.Protocol.CPRh.below
V9PNP.Protocol.CPRh.derivable -> V9PNP.Protocol.CPRh
V9PNP.Protocol.CPRh.mem -> ProofPhase.Proof.Edge.addL
V9PNP.Protocol.CPRh.mem -> ProofPhase.Proof.Edge.roundL
V9PNP.Protocol.CPRh.mem -> ProofPhase.Proof.Edge.scaleL
V9PNP.Protocol.CPRh.mem -> V9PNP.Protocol.CPRh
V9PNP.Protocol.CPRh.mono -> ProofPhase.Proof.Edge.addL
V9PNP.Protocol.CPRh.mono -> ProofPhase.Proof.Edge.roundL
V9PNP.Protocol.CPRh.mono -> ProofPhase.Proof.Edge.scaleL
V9PNP.Protocol.CPRh.mono -> V9PNP.Protocol.CPRh
V9PNP.Protocol.CPRh.of_CPR -> ProofPhase.Proof.Lifting.CPR
V9PNP.Protocol.CPRh.of_CPR -> V9PNP.Protocol.CPRh.mono
V9PNP.Protocol.DagProtocol -> ProofPhase.Proof.CNF
V9PNP.Protocol.DagProtocol.cls -> V9PNP.Protocol.DagProtocol
V9PNP.Protocol.DagProtocol.root_mem -> V9PNP.Protocol.DagProtocol
V9PNP.Protocol.DagProtocol.root_univ -> V9PNP.Protocol.DagProtocol
V9PNP.Protocol.DagProtocol.solves -> ProofPhase.Proof.instDecidableFalsifies
V9PNP.Protocol.DagProtocol.solves -> V9PNP.Protocol.DagProtocol.root_mem
V9PNP.Protocol.DagProtocol.solves -> V9PNP.Protocol.DagProtocol.root_univ
V9PNP.Protocol.DagProtocol.solves -> V9PNP.Protocol.DagProtocol.step
V9PNP.Protocol.DagProtocol.step -> ProofPhase.Proof.Falsifies
V9PNP.Protocol.DagProtocol.step -> V9PNP.Protocol.DagProtocol
V9PNP.Protocol.IsTriangle -> V9PNP.Protocol.AgreeOn
V9PNP.Protocol.N2Protocol -> V9PNP.Protocol.TriangleHard
V9PNP.Protocol.TriangleHard -> V9PNP.Protocol.DagProtocol
V9PNP.Protocol.TriangleHard -> V9PNP.Protocol.IsTriangle
V9PNP.Protocol.cpProtocol -> ProofPhase.Proof.Edge.holds_add
V9PNP.Protocol.cpProtocol -> ProofPhase.Proof.Edge.holds_scale
V9PNP.Protocol.cpProtocol -> ProofPhase.Proof.Lifting.CPRefutes
V9PNP.Protocol.cpProtocol -> V9PNP.Protocol.CPRh.mem
V9PNP.Protocol.cpProtocol -> V9PNP.Protocol.CPRh.of_CPR
V9PNP.Protocol.cpProtocol -> V9PNP.Protocol.DagProtocol
V9PNP.Protocol.cpProtocol -> V9PNP.Protocol.failSet_false
V9PNP.Protocol.cpProtocol -> V9PNP.Protocol.failSet_isTriangle
V9PNP.Protocol.cpProtocol -> V9PNP.Protocol.falsifies_of_fail
V9PNP.Protocol.cpProtocol -> V9PNP.Protocol.holds_round_bp
V9PNP.Protocol.cp_lower_of_protocol -> V9PNP.Protocol.TriangleHard
V9PNP.Protocol.cp_lower_of_protocol -> V9PNP.Protocol.cp_to_triangleDag
V9PNP.Protocol.cp_not_polyBounded_of_protocol -> V9PNP.Card.cp_not_polyBounded
V9PNP.Protocol.cp_not_polyBounded_of_protocol -> V9PNP.Protocol.n2_of_n2Protocol
V9PNP.Protocol.cp_to_triangleDag -> V9PNP.Protocol.cpProtocol
V9PNP.Protocol.crossingCost_of_triangleHard -> ProofPhase.Proof.Lifting.crossingCost_of_size
V9PNP.Protocol.crossingCost_of_triangleHard -> V9PNP.Protocol.cp_lower_of_protocol
V9PNP.Protocol.failSet -> ProofPhase.Proof.Edge.HoldsAt
V9PNP.Protocol.failSet -> V9PNP.Protocol.bp
V9PNP.Protocol.failSet_false -> V9PNP.Protocol.failSet
V9PNP.Protocol.failSet_isTriangle -> V9PNP.Protocol.IsTriangle
V9PNP.Protocol.failSet_isTriangle -> V9PNP.Protocol.failSet
V9PNP.Protocol.falsifies_of_fail -> ProofPhase.Proof.Falsifies
V9PNP.Protocol.falsifies_of_fail -> ProofPhase.Proof.Lifting.holds_clauseLine
V9PNP.Protocol.falsifies_of_fail -> V9PNP.Protocol.failSet
V9PNP.Protocol.holds_round_bp -> ProofPhase.Proof.Edge.HoldsAt
V9PNP.Protocol.holds_round_bp -> ProofPhase.Proof.Edge.roundL
V9PNP.Protocol.holds_round_bp -> V9PNP.Protocol.sum_bp
V9PNP.Protocol.n2_of_n2Protocol -> V9PNP.Card.N2
V9PNP.Protocol.n2_of_n2Protocol -> V9PNP.Protocol.N2Protocol
V9PNP.Protocol.n2_of_n2Protocol -> V9PNP.Protocol.crossingCost_of_triangleHard
V9PNP.Protocol.sum_bp -> V9PNP.Protocol.bp
V9PNP.Reductio.RandomCPHard -> V9PNP.Bridge.CPHard
V9PNP.Reductio.RandomCPHard -> V9PNP.N2Open.frac
V9PNP.Reductio.ShortCP -> ProofPhase.Proof.Lifting.CPRefutes
V9PNP.Reductio.ShortCP -> V9PNP.Bridge.cnfOf
V9PNP.Reductio.SmallTriDag -> V9PNP.N2Open.TriangleDag
V9PNP.Reductio.cpHard_iff -> V9PNP.Bridge.CPHard
V9PNP.Reductio.cpHard_iff -> V9PNP.Reductio.link0
V9PNP.Reductio.crossingCost_iff_size -> ProofPhase.Proof.Lifting.crossingCost_of_size
V9PNP.Reductio.crossingCost_iff_size -> V9PNP.Reductio.size_of_crossingCost
V9PNP.Reductio.frac_congr -> V9PNP.N2Open.frac
V9PNP.Reductio.link0 -> V9PNP.Reductio.ShortCP
V9PNP.Reductio.link1 -> V9PNP.Bridge.falsifies_clauseOf
V9PNP.Reductio.link1 -> V9PNP.N2Open.Unsat
V9PNP.Reductio.link1 -> V9PNP.Protocol.DagProtocol.solves
V9PNP.Reductio.link1 -> V9PNP.Protocol.cpProtocol
V9PNP.Reductio.link1 -> V9PNP.Reductio.ShortCP
V9PNP.Reductio.link2 -> V9PNP.Bridge.toOpen
V9PNP.Reductio.link2 -> V9PNP.Protocol.cp_to_triangleDag
V9PNP.Reductio.link2 -> V9PNP.Reductio.ShortCP
V9PNP.Reductio.link2 -> V9PNP.Reductio.SmallTriDag
V9PNP.Reductio.link3 -> V9PNP.N2Open.TriangleHard
V9PNP.Reductio.link3 -> V9PNP.Reductio.SmallTriDag
V9PNP.Reductio.n2_iff_size -> V9PNP.Card.N2
V9PNP.Reductio.n2_iff_size -> V9PNP.Reductio.crossingCost_iff_size
V9PNP.Reductio.notRandomCP_iff -> V9PNP.Reductio.RandomCPHard
V9PNP.Reductio.notRandomCP_iff -> V9PNP.Reductio.cpHard_iff
V9PNP.Reductio.notRandomCP_iff -> V9PNP.Reductio.frac_congr
V9PNP.Reductio.notRandomCP_imp_notTri -> V9PNP.Reductio.randomCP_of_tri
V9PNP.Reductio.randomCP_of_tri -> V9PNP.Bridge.randomCP_of_N2
V9PNP.Reductio.randomCP_of_tri -> V9PNP.Reductio.RandomCPHard
V9PNP.Reductio.size_of_crossingCost -> ProofPhase.Unified.CrossingCost
```

## Redundant direct edges starting in V9PNP

| from | to | implied via |
|---|---|---|
| `V9PNP.Bridge.CPHard` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Bridge.cnfOf` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.CNF` |
| `V9PNP.Bridge.cp_lower_of_open` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Bridge.cp_lower_of_open` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Bridge.cp_lower_of_open` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Protocol.cp_to_triangleDag` |
| `V9PNP.Bridge.cp_lower_of_open` | `V9PNP.Bridge.cnfOf` | `V9PNP.Bridge.triangleHard_of_open` |
| `V9PNP.Bridge.cp_lower_of_open` | `V9PNP.N2Open.TriangleHard` | `V9PNP.Bridge.triangleHard_of_open` |
| `V9PNP.Bridge.cp_lower_of_open` | `V9PNP.Protocol.DagProtocol` | `V9PNP.Bridge.triangleHard_of_open` |
| `V9PNP.Bridge.cp_lower_of_open` | `V9PNP.Protocol.IsTriangle` | `V9PNP.Bridge.triangleHard_of_open` |
| `V9PNP.Bridge.randomCP_of_N2` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Bridge.randomCP_of_N2` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Bridge.CPHard` |
| `V9PNP.Bridge.randomCP_of_N2` | `V9PNP.Bridge.cnfOf` | `V9PNP.Bridge.CPHard` |
| `V9PNP.Bridge.randomCP_of_N2` | `V9PNP.N2Open.TriangleHard` | `V9PNP.Bridge.cp_lower_of_open` |
| `V9PNP.Bridge.randomCP_of_N2` | `V9PNP.N2Open.Unsat` | `V9PNP.Bridge.CPHard` |
| `V9PNP.Bridge.randomCP_of_N2` | `V9PNP.N2Open.frac` | `V9PNP.Bridge.frac_le_one` |
| `V9PNP.Bridge.toOpen` | `ProofPhase.Proof.CNF` | `V9PNP.Bridge.cnfOf` |
| `V9PNP.Bridge.toOpen` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.CNF` |
| `V9PNP.Bridge.toOpen` | `ProofPhase.Proof.Falsifies` | `V9PNP.Bridge.falsifies_clauseOf` |
| `V9PNP.Bridge.toOpen` | `V9PNP.Bridge.clauseOf` | `V9PNP.Bridge.cnfOf` |
| `V9PNP.Bridge.toOpen` | `V9PNP.N2Open.FalsifiesClause` | `V9PNP.Bridge.falsifies_clauseOf` |
| `V9PNP.Bridge.toOpen` | `V9PNP.Protocol.DagProtocol` | `V9PNP.Protocol.DagProtocol.cls` |
| `V9PNP.Bridge.triangleHard_of_open` | `ProofPhase.Proof.CNF` | `V9PNP.Bridge.cnfOf` |
| `V9PNP.Bridge.triangleHard_of_open` | `V9PNP.Bridge.cnfOf` | `V9PNP.Bridge.toOpen` |
| `V9PNP.Bridge.triangleHard_of_open` | `V9PNP.Protocol.DagProtocol` | `V9PNP.Bridge.toOpen` |
| `V9PNP.Bridge.triangleHard_of_open` | `V9PNP.Protocol.IsTriangle` | `V9PNP.Bridge.toOpen` |
| `V9PNP.Card.N2` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Card.N2` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Card.cpCard` | `ProofPhase.API.Problem` | `V9PNP.Card.problem` |
| `V9PNP.Card.cpCard` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Card.cpCard` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Card.cpCard` | `V9PNP.Card.Input` | `V9PNP.Card.problem` |
| `V9PNP.Card.cpCard` | `V9PNP.Card.SuperLog` | `V9PNP.Card.problem` |
| `V9PNP.Card.cp_not_polyBounded` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Card.cp_not_polyBounded` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Card.cp_not_polyBounded` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Card.N2` |
| `V9PNP.Card.cp_not_polyBounded` | `V9PNP.Card.PolyBounded` | `V9PNP.Card.cpCard` |
| `V9PNP.Card.cp_not_polyBounded` | `V9PNP.Card.SuperLog` | `V9PNP.Card.cpCard` |
| `V9PNP.Card.cp_not_polyBounded` | `V9PNP.Card.problem` | `V9PNP.Card.cpCard` |
| `V9PNP.Card.np_ne_conp_imp_p_ne_np` | `V9PNP.Card.Skeleton` | `V9PNP.Card.p_eq_np_imp_np_eq_conp` |
| `V9PNP.Card.open_step_is_size` | `ProofPhase.Unified.CrossingCost` | `ProofPhase.Proof.Lifting.crossingCost_of_size` |
| `V9PNP.Card.p_eq_np_imp_np_eq_conp` | `V9PNP.Card.Skeleton` | `V9PNP.Card.Skeleton.P_compl` |
| `V9PNP.Card.problem` | `ProofPhase.Unified.CrossingCost` | `ProofPhase.Unified.np_instance` |
| `V9PNP.Card.problem` | `V9PNP.Card.Input` | `V9PNP.Card.Input.grows` |
| `V9PNP.Card.problem` | `V9PNP.Card.PolyBounded` | `V9PNP.Card.not_polyBounded_of_size` |
| `V9PNP.Card.r12c_not_derivable` | `V9PNP.Card.Skeleton` | `V9PNP.Card.trivialModel` |
| `V9PNP.Card.resolution_not_polyBounded` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.RD` |
| `V9PNP.Card.resolution_not_polyBounded` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.CNF` |
| `V9PNP.Card.resolution_not_polyBounded` | `ProofPhase.Proof.RD` | `ProofPhase.Unified.resolution_meets_form` |
| `V9PNP.Card.resolution_not_polyBounded` | `ProofPhase.Proof.WD` | `ProofPhase.Unified.resolution_meets_form` |
| `V9PNP.Card.resolution_not_polyBounded` | `V9PNP.Card.PolyBounded` | `V9PNP.Card.not_polyBounded_of_size` |
| `V9PNP.Card.resolution_not_polyBounded` | `V9PNP.Card.SuperLog` | `V9PNP.Card.not_polyBounded_of_size` |
| `V9PNP.Method.pairUp_lowers` | `ProofPhase.Native.pairUp` | `ProofPhase.Native.length_pairUp` |
| `V9PNP.Method.pairUp_stops` | `ProofPhase.Native.pairUp` | `V9PNP.Method.pairUp_lowers` |
| `V9PNP.Opt.cone` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.close` |
| `V9PNP.Opt.cone_closed` | `ArsenalCore.Matrix.Earlier` | `ArsenalCore.Matrix.close_of_use` |
| `V9PNP.Opt.cone_closed` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.Earlier` |
| `V9PNP.Opt.cone_closed` | `ArsenalCore.Matrix.close` | `ArsenalCore.Matrix.close_of_use` |
| `V9PNP.Opt.cone_needed` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.close` |
| `V9PNP.Opt.cone_needed` | `ArsenalCore.Matrix.close` | `V9PNP.Opt.cone` |
| `V9PNP.Opt.fastClose` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.rowsOf` |
| `V9PNP.Opt.fastClose_eq_close` | `ArsenalCore.Matrix.Earlier` | `ArsenalCore.Matrix.path_bound` |
| `V9PNP.Opt.fastClose_eq_close` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.Earlier` |
| `V9PNP.Opt.fastClose_eq_close` | `ArsenalCore.Matrix.close` | `ArsenalCore.Matrix.close_cases` |
| `V9PNP.Opt.fastClose_eq_close` | `ArsenalCore.Matrix.close_intro` | `ArsenalCore.Matrix.path_bound` |
| `V9PNP.Opt.fastClose_eq_close` | `ArsenalCore.Matrix.path` | `ArsenalCore.Matrix.close` |
| `V9PNP.Opt.fastClose_eq_close` | `ArsenalCore.Matrix.path_mono` | `ArsenalCore.Matrix.path_bound` |
| `V9PNP.Opt.fastClose_eq_close` | `V9PNP.Opt.rowBits` | `V9PNP.Opt.fastClose` |
| `V9PNP.Opt.fastClose_eq_close` | `V9PNP.Opt.rowsOf` | `V9PNP.Opt.fastClose` |
| `V9PNP.Opt.fastReduce` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.fastClose` |
| `V9PNP.Opt.fastReduce_eq_reduce` | `ArsenalCore.Matrix.Earlier` | `V9PNP.Opt.fastClose_eq_close` |
| `V9PNP.Opt.fastReduce_eq_reduce` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.Earlier` |
| `V9PNP.Opt.fastReduce_eq_reduce` | `ArsenalCore.Matrix.close` | `ArsenalCore.Matrix.reduce` |
| `V9PNP.Opt.fastReduce_eq_reduce` | `ArsenalCore.Matrix.redundant` | `ArsenalCore.Matrix.reduce` |
| `V9PNP.Opt.fastReduce_eq_reduce` | `V9PNP.Opt.fastClose` | `V9PNP.Opt.fastClose_eq_close` |
| `V9PNP.Opt.getD_rowsOf` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.length_rowsOf` |
| `V9PNP.Opt.getD_rowsOf` | `V9PNP.Opt.rowBits` | `V9PNP.Opt.length_rowsOf` |
| `V9PNP.Opt.getD_rowsOf` | `V9PNP.Opt.rowsOf` | `V9PNP.Opt.length_rowsOf` |
| `V9PNP.Opt.length_rowsOf` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.rowBits` |
| `V9PNP.Opt.length_rowsOf` | `V9PNP.Opt.rowBits` | `V9PNP.Opt.rowsOf` |
| `V9PNP.Opt.reduce_card_le` | `ArsenalCore.Matrix.Earlier` | `V9PNP.Opt.reduce_least` |
| `V9PNP.Opt.reduce_card_le` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.Earlier` |
| `V9PNP.Opt.reduce_card_le` | `ArsenalCore.Matrix.close` | `ArsenalCore.Matrix.reduce` |
| `V9PNP.Opt.reduce_card_le` | `ArsenalCore.Matrix.reduce` | `V9PNP.Opt.reduce_least` |
| `V9PNP.Opt.reduce_keeps_lines` | `ArsenalCore.Matrix.Earlier` | `ArsenalCore.Matrix.close_reduce` |
| `V9PNP.Opt.reduce_keeps_lines` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.Earlier` |
| `V9PNP.Opt.reduce_keeps_lines` | `ArsenalCore.Matrix.close` | `ArsenalCore.Matrix.close_reduce` |
| `V9PNP.Opt.reduce_keeps_lines` | `ArsenalCore.Matrix.reduce` | `ArsenalCore.Matrix.close_reduce` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.Earlier` | `ArsenalCore.Matrix.close_of_use` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.Table` | `ArsenalCore.Matrix.Earlier` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.close` | `ArsenalCore.Matrix.close_cases` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.path` | `ArsenalCore.Matrix.close` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.path_bound` | `ArsenalCore.Matrix.close_of_use` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.reduce` | `ArsenalCore.Matrix.reduce_iff` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.reduce_iff` | `ArsenalCore.Matrix.reduce_le` |
| `V9PNP.Opt.reduce_least` | `ArsenalCore.Matrix.redundant` | `ArsenalCore.Matrix.reduce` |
| `V9PNP.Opt.resEx_dag` | `ArsenalCore.Matrix.Earlier` | `ArsenalCore.Matrix.instDecidableEarlier` |
| `V9PNP.Opt.resEx_reach_kept` | `ArsenalCore.Matrix.close` | `ArsenalCore.Matrix.close_reduce` |
| `V9PNP.Opt.resEx_reach_kept` | `ArsenalCore.Matrix.reduce` | `ArsenalCore.Matrix.close_reduce` |
| `V9PNP.Opt.resEx_reach_kept` | `V9PNP.Opt.resEx` | `V9PNP.Opt.resEx_dag` |
| `V9PNP.Opt.resEx_reduced_invalid` | `V9PNP.Opt.premises` | `V9PNP.Opt.validRef` |
| `V9PNP.Opt.rowsOf` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.rowBits` |
| `V9PNP.Opt.trim` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.cone` |
| `V9PNP.Opt.trim_premises` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.cone` |
| `V9PNP.Opt.trim_premises` | `V9PNP.Opt.cone` | `V9PNP.Opt.trim` |
| `V9PNP.Opt.validRef` | `ArsenalCore.Matrix.Table` | `V9PNP.Opt.premises` |
| `V9PNP.Protocol.CPRh.below` | `ProofPhase.Proof.Edge.CPLine` | `V9PNP.Protocol.CPRh` |
| `V9PNP.Protocol.CPRh.brecOn` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.addL` |
| `V9PNP.Protocol.CPRh.brecOn` | `V9PNP.Protocol.CPRh` | `V9PNP.Protocol.CPRh.below` |
| `V9PNP.Protocol.CPRh.derivable` | `ProofPhase.Proof.Edge.CPLine` | `V9PNP.Protocol.CPRh` |
| `V9PNP.Protocol.CPRh.mem` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.addL` |
| `V9PNP.Protocol.CPRh.mono` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.addL` |
| `V9PNP.Protocol.CPRh.of_CPR` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.addL` |
| `V9PNP.Protocol.CPRh.of_CPR` | `ProofPhase.Proof.Edge.addL` | `V9PNP.Protocol.CPRh.mono` |
| `V9PNP.Protocol.CPRh.of_CPR` | `ProofPhase.Proof.Edge.roundL` | `V9PNP.Protocol.CPRh.mono` |
| `V9PNP.Protocol.CPRh.of_CPR` | `ProofPhase.Proof.Edge.scaleL` | `V9PNP.Protocol.CPRh.mono` |
| `V9PNP.Protocol.CPRh.of_CPR` | `V9PNP.Protocol.CPRh` | `V9PNP.Protocol.CPRh.mono` |
| `V9PNP.Protocol.DagProtocol.cls` | `ProofPhase.Proof.CNF` | `V9PNP.Protocol.DagProtocol` |
| `V9PNP.Protocol.DagProtocol.root_mem` | `ProofPhase.Proof.CNF` | `V9PNP.Protocol.DagProtocol` |
| `V9PNP.Protocol.DagProtocol.root_univ` | `ProofPhase.Proof.CNF` | `V9PNP.Protocol.DagProtocol` |
| `V9PNP.Protocol.DagProtocol.solves` | `ProofPhase.Proof.CNF` | `V9PNP.Protocol.DagProtocol` |
| `V9PNP.Protocol.DagProtocol.solves` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.CNF` |
| `V9PNP.Protocol.DagProtocol.solves` | `ProofPhase.Proof.Falsifies` | `ProofPhase.Proof.instDecidableFalsifies` |
| `V9PNP.Protocol.DagProtocol.solves` | `V9PNP.Protocol.DagProtocol` | `V9PNP.Protocol.DagProtocol.root_mem` |
| `V9PNP.Protocol.DagProtocol.step` | `ProofPhase.Proof.CNF` | `V9PNP.Protocol.DagProtocol` |
| `V9PNP.Protocol.DagProtocol.step` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.CNF` |
| `V9PNP.Protocol.N2Protocol` | `ProofPhase.Proof.CNF` | `V9PNP.Protocol.TriangleHard` |
| `V9PNP.Protocol.TriangleHard` | `ProofPhase.Proof.CNF` | `V9PNP.Protocol.DagProtocol` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.CNF` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.HoldsAt` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Edge.HoldsAt` | `ProofPhase.Proof.Edge.holds_add` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Edge.addL` | `ProofPhase.Proof.Edge.holds_add` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Edge.roundL` | `V9PNP.Protocol.CPRh.mem` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Edge.scaleL` | `ProofPhase.Proof.Edge.holds_scale` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Falsifies` | `V9PNP.Protocol.falsifies_of_fail` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Lifting.clauseLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.Lifting.cnfAx` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cpProtocol` | `ProofPhase.Proof.nl` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cpProtocol` | `V9PNP.Protocol.CPRh` | `V9PNP.Protocol.CPRh.mem` |
| `V9PNP.Protocol.cpProtocol` | `V9PNP.Protocol.IsTriangle` | `V9PNP.Protocol.failSet_isTriangle` |
| `V9PNP.Protocol.cpProtocol` | `V9PNP.Protocol.bp` | `V9PNP.Protocol.failSet` |
| `V9PNP.Protocol.cpProtocol` | `V9PNP.Protocol.failSet` | `V9PNP.Protocol.failSet_false` |
| `V9PNP.Protocol.cp_lower_of_protocol` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cp_lower_of_protocol` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cp_lower_of_protocol` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Protocol.cp_to_triangleDag` |
| `V9PNP.Protocol.cp_lower_of_protocol` | `V9PNP.Protocol.DagProtocol` | `V9PNP.Protocol.TriangleHard` |
| `V9PNP.Protocol.cp_lower_of_protocol` | `V9PNP.Protocol.IsTriangle` | `V9PNP.Protocol.TriangleHard` |
| `V9PNP.Protocol.cp_not_polyBounded_of_protocol` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cp_not_polyBounded_of_protocol` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cp_not_polyBounded_of_protocol` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Card.cp_not_polyBounded` |
| `V9PNP.Protocol.cp_not_polyBounded_of_protocol` | `V9PNP.Card.PolyBounded` | `V9PNP.Card.cp_not_polyBounded` |
| `V9PNP.Protocol.cp_not_polyBounded_of_protocol` | `V9PNP.Card.SuperLog` | `V9PNP.Card.cp_not_polyBounded` |
| `V9PNP.Protocol.cp_not_polyBounded_of_protocol` | `V9PNP.Protocol.N2Protocol` | `V9PNP.Protocol.n2_of_n2Protocol` |
| `V9PNP.Protocol.cp_to_triangleDag` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cp_to_triangleDag` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cp_to_triangleDag` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Protocol.cpProtocol` |
| `V9PNP.Protocol.cp_to_triangleDag` | `ProofPhase.Proof.Lifting.cnfAx` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.cp_to_triangleDag` | `V9PNP.Protocol.CPRh` | `V9PNP.Protocol.cpProtocol` |
| `V9PNP.Protocol.cp_to_triangleDag` | `V9PNP.Protocol.DagProtocol` | `V9PNP.Protocol.cpProtocol` |
| `V9PNP.Protocol.cp_to_triangleDag` | `V9PNP.Protocol.IsTriangle` | `V9PNP.Protocol.cpProtocol` |
| `V9PNP.Protocol.crossingCost_of_triangleHard` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.crossingCost_of_triangleHard` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.crossingCost_of_triangleHard` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Protocol.cp_lower_of_protocol` |
| `V9PNP.Protocol.crossingCost_of_triangleHard` | `ProofPhase.Unified.CrossingCost` | `ProofPhase.Proof.Lifting.crossingCost_of_size` |
| `V9PNP.Protocol.crossingCost_of_triangleHard` | `V9PNP.Protocol.TriangleHard` | `V9PNP.Protocol.cp_lower_of_protocol` |
| `V9PNP.Protocol.failSet` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.HoldsAt` |
| `V9PNP.Protocol.failSet_false` | `ProofPhase.Proof.Edge.HoldsAt` | `V9PNP.Protocol.failSet` |
| `V9PNP.Protocol.failSet_false` | `V9PNP.Protocol.bp` | `V9PNP.Protocol.failSet` |
| `V9PNP.Protocol.failSet_isTriangle` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.HoldsAt` |
| `V9PNP.Protocol.failSet_isTriangle` | `ProofPhase.Proof.Edge.HoldsAt` | `V9PNP.Protocol.failSet` |
| `V9PNP.Protocol.failSet_isTriangle` | `V9PNP.Protocol.AgreeOn` | `V9PNP.Protocol.IsTriangle` |
| `V9PNP.Protocol.failSet_isTriangle` | `V9PNP.Protocol.bp` | `V9PNP.Protocol.failSet` |
| `V9PNP.Protocol.falsifies_of_fail` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.Edge.lpVal` |
| `V9PNP.Protocol.falsifies_of_fail` | `ProofPhase.Proof.Edge.HoldsAt` | `ProofPhase.Proof.Lifting.holds_clauseLine` |
| `V9PNP.Protocol.falsifies_of_fail` | `ProofPhase.Proof.Edge.lpVal` | `ProofPhase.Proof.Lifting.holds_clauseLine` |
| `V9PNP.Protocol.falsifies_of_fail` | `ProofPhase.Proof.Lifting.clauseLine` | `ProofPhase.Proof.Lifting.holds_clauseLine` |
| `V9PNP.Protocol.falsifies_of_fail` | `V9PNP.Protocol.bp` | `V9PNP.Protocol.failSet` |
| `V9PNP.Protocol.holds_round_bp` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Edge.HoldsAt` |
| `V9PNP.Protocol.holds_round_bp` | `V9PNP.Protocol.bp` | `V9PNP.Protocol.sum_bp` |
| `V9PNP.Protocol.n2_of_n2Protocol` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.n2_of_n2Protocol` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Protocol.n2_of_n2Protocol` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Card.N2` |
| `V9PNP.Protocol.n2_of_n2Protocol` | `ProofPhase.Unified.CrossingCost` | `V9PNP.Card.N2` |
| `V9PNP.Protocol.n2_of_n2Protocol` | `V9PNP.Protocol.TriangleHard` | `V9PNP.Protocol.N2Protocol` |
| `V9PNP.Reductio.ShortCP` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.cpHard_iff` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.cpHard_iff` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Bridge.CPHard` |
| `V9PNP.Reductio.cpHard_iff` | `V9PNP.Bridge.cnfOf` | `V9PNP.Bridge.CPHard` |
| `V9PNP.Reductio.cpHard_iff` | `V9PNP.N2Open.Unsat` | `V9PNP.Bridge.CPHard` |
| `V9PNP.Reductio.cpHard_iff` | `V9PNP.Reductio.ShortCP` | `V9PNP.Reductio.link0` |
| `V9PNP.Reductio.crossingCost_iff_size` | `ProofPhase.Unified.CrossingCost` | `ProofPhase.Proof.Lifting.crossingCost_of_size` |
| `V9PNP.Reductio.link0` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.link0` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Reductio.ShortCP` |
| `V9PNP.Reductio.link0` | `V9PNP.Bridge.cnfOf` | `V9PNP.Reductio.ShortCP` |
| `V9PNP.Reductio.link1` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.link1` | `ProofPhase.Proof.Clause` | `ProofPhase.Proof.CNF` |
| `V9PNP.Reductio.link1` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.link1` | `ProofPhase.Proof.Falsifies` | `V9PNP.Bridge.falsifies_clauseOf` |
| `V9PNP.Reductio.link1` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Protocol.cpProtocol` |
| `V9PNP.Reductio.link1` | `V9PNP.Bridge.clauseOf` | `V9PNP.Bridge.cnfOf` |
| `V9PNP.Reductio.link1` | `V9PNP.Bridge.cnfOf` | `V9PNP.Reductio.ShortCP` |
| `V9PNP.Reductio.link1` | `V9PNP.N2Open.FalsifiesClause` | `V9PNP.Bridge.falsifies_clauseOf` |
| `V9PNP.Reductio.link1` | `V9PNP.Protocol.IsTriangle` | `V9PNP.Protocol.cpProtocol` |
| `V9PNP.Reductio.link2` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.link2` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.link2` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Protocol.cp_to_triangleDag` |
| `V9PNP.Reductio.link2` | `V9PNP.Bridge.cnfOf` | `V9PNP.Bridge.toOpen` |
| `V9PNP.Reductio.link2` | `V9PNP.N2Open.TriangleDag` | `V9PNP.Bridge.toOpen` |
| `V9PNP.Reductio.link2` | `V9PNP.Protocol.DagProtocol` | `V9PNP.Bridge.toOpen` |
| `V9PNP.Reductio.link2` | `V9PNP.Protocol.IsTriangle` | `V9PNP.Bridge.toOpen` |
| `V9PNP.Reductio.link3` | `V9PNP.N2Open.TriangleDag` | `V9PNP.N2Open.TriangleHard` |
| `V9PNP.Reductio.n2_iff_size` | `ProofPhase.Proof.CNF` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.n2_iff_size` | `ProofPhase.Proof.Edge.CPLine` | `ProofPhase.Proof.Lifting.CPRefutes` |
| `V9PNP.Reductio.n2_iff_size` | `ProofPhase.Proof.Lifting.CPRefutes` | `V9PNP.Card.N2` |
| `V9PNP.Reductio.n2_iff_size` | `ProofPhase.Unified.CrossingCost` | `V9PNP.Card.N2` |
| `V9PNP.Reductio.notRandomCP_iff` | `V9PNP.Bridge.CPHard` | `V9PNP.Reductio.RandomCPHard` |
| `V9PNP.Reductio.notRandomCP_iff` | `V9PNP.N2Open.Unsat` | `V9PNP.Bridge.CPHard` |
| `V9PNP.Reductio.notRandomCP_iff` | `V9PNP.N2Open.frac` | `V9PNP.Reductio.RandomCPHard` |
| `V9PNP.Reductio.notRandomCP_iff` | `V9PNP.Reductio.ShortCP` | `V9PNP.Reductio.cpHard_iff` |
| `V9PNP.Reductio.notRandomCP_imp_notTri` | `V9PNP.N2Open.RandomThreeCNFTriangleHard` | `V9PNP.Reductio.randomCP_of_tri` |
| `V9PNP.Reductio.notRandomCP_imp_notTri` | `V9PNP.Reductio.RandomCPHard` | `V9PNP.Reductio.randomCP_of_tri` |
| `V9PNP.Reductio.randomCP_of_tri` | `V9PNP.N2Open.RandomThreeCNFTriangleHard` | `V9PNP.Bridge.randomCP_of_N2` |

All 351 redundant edges (including the copied D6 modules): `dag/layer-redundant.tsv`.
