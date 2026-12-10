# GUID v9 / P vs NP: NP versus coNP through proof complexity, the optimizer under a break test, and a measured probe

*GUID v9 series, paper 2 of 7. Revision 1. Working draft, 2026-12-05. Every result carries a mark. The Lean project is `guid-v9/p-vs-np`
(Lean `v4.34.0`, Mathlib `v4.34.0`, as D6's `docs/mass-gap/formal`). Paths are relative to it. D6 references: Part V
(`05-part-V-pnp.md`), `docs/pnp/*`, appendix E and R.12c. Local working copy, not pushed anywhere.*

**Plug in here.** Gives: (a) a break test of IM's optimizer (`ArsenalCore/Optimizer.lean`, IM `6b37eb2`) and D6's `Native/Method.lean`
(gravity `d0593d0`): three exact corrections to what the notes say, each with a Lean proof, and a fast, proved-equal
implementation **[Lean]**; (b) the NP versus coNP card in D6's form-layer shape, with the direction `NP ≠ coNP ⇒ P ≠ NP`, the
non-implication of D6 R.12c, and the passage from size bounds to "not polynomially bounded" **[Lean]**; (c) the card's open step N2
stated exactly **[open]**; (d) a measured probe of resolution refutations of pigeonhole, Tseitin and random 3-CNF, with the size of the
cone trim and the optimizer's effect on the refutation graphs **[measured]**. Needs: D6 V.3, V.4, V.5, V.6, E.0.2 **[Lean]**; the copied D6 and IM
modules. Route: off both routes, as D6 Part V.

**What this paper is not.** It is **not** a proof of NP ≠ coNP, of P ≠ NP, or of any new lower bound. N2 (interface hardness at width 3
for cutting planes on random 3-CNF) is still open, and closing it would not settle NP versus coNP, because cutting planes is not the
strongest system. The probe is evidence about one solver's proofs: its sizes are upper bounds on the shortest refutation, never lower
bounds (D6 V.5.3), and finding a near-shortest resolution refutation is NP-hard in itself (V.5.4, Atserias-Mueller). **NP = coNP does not
imply P ≠ NP** (D6 R.12c; section 3, `r12c_not_derivable`); the target direction here is NP ≠ coNP, which implies P ≠ NP.

## 0. What closed, in one table

| # | Claim | Mark | Where |
|---|---|---|---|
| p9.1 | On a DAG the reduction is contained in every DAG table with the same reach (it is the *least* such table) | **[Lean]** | `V9PNP/Optimizer2.lean`, `reduce_least` |
| p9.2 | Hence it has the fewest uses of all DAG tables with the same reach (the count D6 E.0.2c leaves to Aho-Garey-Ullman) | **[Lean]** | `reduce_card_le` |
| p9.3 | **Break:** on a valid 6-line resolution refutation `reduce` drops the premise `x` of the last step; reach is kept (`close_reduce`) but the reduced table is not a refutation | **[Lean]** (decided instance) | `resEx_valid`, `resEx_drops_premise`, `resEx_reach_kept`, `resEx_reduced_invalid` |
| p9.4 | `reduce` never removes a part, so it never changes a refutation's line count | **[Lean]** | `reduce_keeps_lines` |
| p9.5 | **Fix:** the cone (lines the empty clause reaches) is closed under premises, keeps every inference of a kept line, and every kept line is needed | **[Lean]** | `cone_closed`, `trim_premises`, `cone_needed` |
| p9.6 | **Break:** `close` re-explores every chain; its time roughly quadruples per two parts on a dense DAG (k=22: 5.9 s) | **[measured]** | `probe/lean-close-timing.txt` |
| p9.7 | **Fix:** `fastClose`/`fastReduce` (each row once, as a bitset) equal `close`/`reduce` on every DAG; k=400 takes 55 ms | **[Lean]** + **[measured]** | `fastClose_eq_close`, `fastReduce_eq_reduce` |
| p9.8 | `reduce`, `fastReduce`, a Python reduction and networkx agree on 400 random DAGs | **[measured]** | `scripts/crosscheck.py`, `probe/crosscheck.txt` |
| p9.9 | `fixed_after` assumes the decrease; discharged for pointer jumping (`pairUp` lowers the layer count whenever it moves), so it stops within `length` passes | **[Lean]** | `V9PNP/MethodBreaks.lean`, `pairUp_lowers`, `pairUp_stops` |
| p9.10 | Reaching the floor of `reaches_floor` is not stopping: a map meets its hypothesis, sits at the floor and keeps moving | **[Lean]** | `floor_not_fixed` |
| p9.11 | Pointer jumping halves the number of groups, not the depth of the dependency DAG | **[Lean]** (decided instance) | `pairUp_merges_a_use` |
| p9.12 | Skeleton of P, NP, coNP: `P = NP ⇒ NP = coNP`, so `NP ≠ coNP ⇒ P ≠ NP` | **[Lean]** (on the skeleton; real classes **[classical]**) | `V9PNP/Card.lean`, `p_eq_np_imp_np_eq_conp`, `np_ne_conp_imp_p_ne_np` |
| p9.13 | R.12c: a model of the skeleton has `NP = coNP` and `P = NP`; `NP = coNP ⇒ P ≠ NP` is not derivable | **[Lean]** | `r12c_not_derivable` |
| p9.14 | Sizes `e^{t(n)}` with `t` superlogarithmic rule out every polynomial bound on a family | **[Lean]** | `poly_le_exp`, `not_polyBounded_of_size` |
| p9.15 | The v9 NP card: input = family + proof system + `θ`, `b(n)`; open step = `CrossingCost` at every `n`; conclusion = not polynomially bounded | **[Lean]** | `problem` |
| p9.16 | Resolution instance: D6's Ben-Sasson-Wigderson bound at every `n` with a superlogarithmic exponent gives "not polynomially bounded", under the named width hypothesis `¬ WD` | **[Lean]** with the hypothesis | `resolution_not_polyBounded` |
| p9.17 | Cutting-planes instance: N2 (as `CrossingCost` at every `n`) with `θ b(n)` superlogarithmic gives "not polynomially bounded" for CP on the family | **[Lean]** from the open step | `N2`, `cpCard`, `cp_not_polyBounded` |
| p9.18 | `CrossingCost` with `θ = 1/2` is a size bound up to constants (`2^b ≤ |P|` gives it; it gives `e^{b/2} ≤ |P|`): the open step is no easier than a lower bound | **[Lean]** | `open_step_is_size` |
| p9.19 | Cook-Reckhow: a polynomially bounded proof system exists iff NP = coNP | **[classical]** | not formalised, not used in a proof |
| p9.20 | Dependency map: every v9 theorem here rests only on `propext`, `Classical.choice`, `Quot.sound`; `restsOn` is empty everywhere; open steps appear only as hypotheses (`hypsOn`) | **[Lean]** (checker output) | `V9PNP/DepMap.lean`, `depmap.log` (195 declarations, re-run 2026-12-06 after sections 10 and 11) |
| p9.21 | Transitive reduction of the project's dependency DAG: 308 constants, 1180 direct edges, 691 implied by longer paths; theorem layer 215 nodes, 703 edges, 351 implied; networkx agrees | **[Lean]** export + script, cross-checked | `scripts/ExportDAG.lean`, `scripts/reduce.py`, `scripts/layer.py`, `dag/CHAIN.md` |
| p9.22 | Probe: 92 refutations (PHP, Tseitin on tori and 3-regular graphs, random 3-CNF at ratio 4.26), every one verified by drat-trim and lrat-check; sizes, fits and the cone trim in section 5 | **[measured]** | `probe/` |
| p9.25 | Dag-like protocols for the falsified-clause search of a CNF, triangles for a split, protocol size; every protocol answers the search (`DagProtocol.solves`) | **[Lean]** | `V9PNP/Protocol.lean` §1 |
| p9.26 | Every D6 cutting-planes line's failure set at 0/1 points is a triangle, for every split (`failSet_isTriangle`) | **[Lean]** | `V9PNP/Protocol.lean` §2 |
| p9.27 | **The transfer**: for every split `s`, a D6 CP refutation `P` (`CPRefutes F P`) gives a triangle-dag for the search problem of `F` with **at most `|P|` nodes** (`cp_to_triangleDag`; size relation `size ≤ |P|`, no constant, no blow-up) | **[Lean]** | `V9PNP/Protocol.lean` §4 |
| p9.28 | Triangle-dag hardness `2^b` under one split gives every CP refutation `≥ 2^b` lines and the card's `CrossingCost` (θ = 1/2, `b` steps); `N2Protocol ⇒ N2` (`n2_of_n2Protocol`), and with `SuperLog`, CP not polynomially bounded | **[Lean]** | `V9PNP/Protocol.lean` §5 |
| p9.29 | `CrossingCost` at θ = 1/2 is **exactly** the size bound `2^b ≤ |P|` (`crossingCost_iff_size`); so the card's N2 is exactly "every CP refutation of `F n` has `≥ 2^{b n}` lines" (`n2_iff_size`) | **[Lean]** | `V9PNP/Reductio.lean` |
| p9.30 | The self-contained open statement `RandomThreeCNFTriangleHard` (Mathlib only, formal-conjectures style) and its consequence: w.h.p. random 3-CNF is unsatisfiable and needs `≥ 2^{n^ε}` CP lines (`randomCP_of_N2`) | **[Lean]** for the implication; the statement **[open]** | `V9PNP/OpenStatement.lean`, `V9PNP/Bridge.lean` |
| p9.31 | Reductio: ¬N2 pushed link by link (`link0`-`link3`, `cpHard_iff`, `notRandomCP_iff`, `notRandomCP_imp_notTri`); no link reaches a statement known false | **[Lean]** for the links; "known false: none reached" **[sourced]** (section 11) | `V9PNP/Reductio.lean`, section 11 |
| p9.32 | D6's syntactic-versus-semantic note: the direction used (protocol/semantic lower bound ⇒ syntactic CP lower bound) is the right one and is now proved; the converse is false in general (Filmus-Hrubeš-Lauria 2016) | **[Lean]** + **[sourced]** | section 10.3 |
| p9.23 | Interface hardness at width 3 for cutting planes on random 3-CNF (N2) | **[open]** | — |
| p9.24 | NP ≠ coNP; P ≠ NP | **[open]** | — |

## 1. The starting point (D6, as built)

D6 Part V works the NP versus coNP side through proof complexity. In Lean it has the crossing theorem for sound two-premise systems
(II.14.5), the DAG-like size-width relation (V.3.4, Ben-Sasson-Wigderson, machine-checked), the lifting interface (V.4.11) and the
card with open step `CrossingCost` (`API/NP.lean`, `Unified/ProofSize.lean`). It states six open items; the sharpest is N2. The native
method (V.5) and the optimizer (E.0.2) are tooling: they shorten the proof you hand them and do not bound the minimum (V.5.3).
This paper takes the optimizer seriously as an instrument, tries to break it (section 2), puts D6's card in v9 form (section 3), names
N2 exactly (section 4) and measures what the tooling does on real refutations (section 5).

## 2. The break test of the optimizer and the native method

Setting. A table is a Boolean matrix `A i j` ("part `i` uses part `j`"); on a DAG (`Earlier`: every use points to an earlier part)
`close` is reachability, `redundant i j` holds when `i` uses some `l` that reaches `j`, and `reduce` keeps the uses that are not
redundant. D6 and IM prove that it keeps reach (`close_reduce`), is settled, minimal and unique (`reduce_settled`, `reduce_minimal`,
`reduce_unique`). Method: random testing against three independent implementations, then targeted attempts to find a gap between
the Lean statements and the prose.

### 2.1 What held

No case where `reduce` drops an edge needed for reach or keeps a redundant one: 400 random DAGs (up to 11 parts) agree between IM
`reduce`, the proved-equal `fastReduce`, an independent Python reduction (`probe/dag.py`) and `networkx.transitive_reduction`
**[measured]**; the same agreement holds on the 181-node dependency DAG of this project (p9.21). The theorems stated in IM's
`Optimizer.lean` do what its docstring says for *tables of uses*.

### 2.2 Breaks and fixes

1. **Reach is not inference (p9.3, p9.4).** IM's docstring says "every derivation, and with it every explanation, survives", and D6
   E.0.2a says "every derivation survives the reduction". That is true for chains of uses and false for proof steps. Instance
   (`V9PNP/Optimizer2.lean`): axioms `x`, `¬x ∨ y`, `¬x ∨ ¬y`; line 3 = `y` from 0, 1; line 4 = `¬x` from 3, 2; line 5 = `⊥` from 4 and 0.
   The last step resolves `¬x` with `x`. Line 5 reaches `x` also through 4 → 3 → 0, so `reduce` drops the use `5 → 0`. The reduced table has
   the same reach (`resEx_reach_kept`) and one premise for `⊥` (`resEx_reduced_invalid`): it is no longer a refutation. The
   refutation checker is `validRef`; the original is valid (`resEx_valid`). Consequence for proof complexity: the transitive reduction
   of a refutation DAG is a statement about dependencies, not a proof transformation.
2. **It cannot shorten a refutation (p9.4).** `reduce` removes uses, never parts (`reduce_keeps_lines`), so line counts, which
   are the proof size, are unchanged. Neither "the shortest form" (E.0.2) nor "shortest chain" can be read as a size claim; D6 E.0.2c already says a kept chain can
   be long, and `reduce_card_le` now proves the count it attributes to the classical result: fewest uses of all tables with the same
   reach (p9.1, p9.2).
3. **The pass that does shorten (p9.5).** Keep the lines the empty clause reaches (`cone`). Kept lines keep all their premises
   (`cone_closed`, `trim_premises`) and every kept line is needed (`cone_needed`). In practice a backward-checking certificate
   producer such as drat-trim computes exactly this cone; its sizes are in section 5.
4. **Complexity of `close` (p9.6, p9.7).** `close k A i j = path k A i i j` re-explores chains, exponential in the depth on dense
   DAGs. Measured on `A i j = (1 ≤ j < i)` with a query that fails: 1 ms (k=10), 15 ms (14), 315 ms (18), 5.9 s (22), roughly ×4 per two
   parts. `fastClose` builds every row once as a bitset from the rows below; `fastClose_eq_close` and `fastReduce_eq_reduce` prove it
   equal on every DAG; k=400 takes 55 ms. The refutation graphs of section 5 (up to 10^5 nodes) are only reachable this way.
5. **`Native/Method.lean` against `NATIVE-METHOD.md` (p9.9 to p9.11).**
   * The note's section 0.2 lists "every pass that changes a proof lowers a natural-number measure" among three statements "proved
     in Lean". The Lean proves `fixed_after`: *if* a map lowers `μ` whenever it moves, it stops within `μ x` passes. D6 V.5 marks the
     decrease **[paper]**, correctly. For the one concrete pass in the file the decrease is now proved: `pairUp_lowers`, so `pairUp_stops`.
   * `reaches_floor` gives `μ = m` after `log₂(μ x − m) + 1` passes, but reaching the floor is not stopping (`floor_not_fixed`).
   * "Depth contracts by 1/2" (`iterate_clog_pairUp`) is about the number of *groups* in the list. On the chain `3 → 2 → 1 → 0`, `pairUp`
     gives `[[0,1],[2,3]]`: the use `1 → 0` is now inside a group and the longest chain still has three uses
     (`pairUp_merges_a_use`). The notes define layer `k` through longest chains (0.1), so "layers" in 0.2 and in `iterate_clog_pairUp` are not the same word.
6. **Doc claims that overreach, not fixable in Lean.** "The shortest form" (E.0.2) and "our construction should give the shortest
   chain" are not theorems: reduce gives the *fewest uses* for a fixed reach, and the cone gives the *needed lines of this
   refutation*; the minimum over all refutations is the open question N1, and the method's floor lies at or above it (V.5.3). Starting
   from the bare axioms makes a proof built from the bottom, not a shortest one.

## 3. The card in v9 form (p9.12 to p9.18)

`V9PNP/Card.lean`. **Direction.** On an abstract skeleton (`Skeleton`: languages with an involutive complement, `P ⊆ NP`, `P` closed
under complement, `coNP` = complements of `NP`), `P = NP` gives `NP = coNP`, so `NP ≠ coNP` gives `P ≠ NP`. The converse is not
available: `trivialModel` satisfies the skeleton with `NP = coNP` and `P = NP`, so `NP = coNP ⇒ P ≠ NP` cannot be derived (D6 R.12c).
The Lean abstraction does not contain Turing machines; the real statement is **[classical]**.

**From sizes to "not polynomially bounded".** `PolyBounded`: some refutation of the `n`-th formula has at most `c (n+1)^d` lines.
`SuperLog t`: `t` outgrows every multiple of `log(n+1) + 1` at some `n`. `not_polyBounded_of_size`: if every refutation of `F_n` has at
least `e^{t(n)}` lines and `t` is `SuperLog`, the system is not polynomially bounded on the family. By Cook-Reckhow **[classical]**, "no
propositional proof system is polynomially bounded" is `NP ≠ coNP`; that last step is not formalised and is not used by any proof.

**The card.** `problem`: input = family + proof system (`Refutes n`, finite sets of lines) + cost `θ` + step counts `b n` with
`θ b n` superlogarithmic; open step `OpenStep "CrossingCost at every n"`; conclusion `¬ PolyBounded`. Proved from D6's `np_instance`.
Instances: `resolution_not_polyBounded` (D6's Ben-Sasson-Wigderson with the named width hypothesis; for Tseitin on expanders D6 V.3.5
proves it under two stated hypotheses; the combination for an explicit expander family is **not** done here), and `cp_not_polyBounded`
(CP, from N2). `open_step_is_size`: `CrossingCost` at `θ = 1/2` is, up to constants in the exponent, a size bound; stating N2 in the card's
form adds structure, not strength.

## 4. The open step, stated exactly (p9.23)

**N2 (D6 V.4.10, V.6).** There are `Δ, ε > 0` such that for a random 3-CNF `F_n` with `Δ n` clauses on `n` variables, with probability
`1 − o(1)`, for some balanced split of the variables every dag-like communication protocol for the falsified-clause search has size at
least `2^{n^ε}`. In the card: `N2 F θ b` = `∀ n, CrossingCost (CPRefutes (F n)) θ (b n)` with `θ b(n) ≥ n^ε`.
Status of the passage from protocols to cutting-planes refutations: **now machine-checked** (section 10, `cp_to_triangleDag`, `n2_of_n2Protocol`):
the implication from N2 to `CrossingCost` that D6 V.6 left unstated is a Lean theorem, standard axioms only. The exact open statement is
`V9PNP.N2Open.RandomThreeCNFTriangleHard` (section 10.4).
What is known: width `Θ(log n)` is solved, constant width is open; Tseitin has quasi-polynomial CP refutations (Dadush-Tiwari 2020), so
no argument that treats Tseitin like random 3-CNF can work; the XOR-gadget lifting fails for the same reason (D6 V.4.11).

Nothing in sections 2 or 5 contributes to N2. The probe cannot: it measures resolution proofs found by a CDCL solver, and the
interesting system is cutting planes.

## 5. The probe [measured]

Method (`probe/`). Families: pigeonhole `PHP_n` (n+1 pigeons, n holes, pysat `genhard`); Tseitin on the `w × w` torus (odd charge at
one vertex) and on random connected 3-regular graphs (3 per size, 15 to 99 variables; configuration model); random 3-CNF at clause ratio 4.26 (3 unsatisfiable draws per size).
Solver CaDiCaL 1.9.5 through pysat (DRUP). Every proof is checked by drat-trim (backward, which emits only the *core*, LRAT) and by
`lrat-check`; **all verified**. A refutation DAG is built from the LRAT hints (node = clause, edge = premise); the binary-resolution size expands each RUP chain of `m` hints into `m − 1`
resolutions. The optimizer's rule (`redundant`/`reduce`) is run on these DAGs by `probe/dag.py` (bitsets; same rule as the proved
`fastReduce`). Range limits: PHP stops at n=9 (PHP_10 was not attempted); torus `w=7` was killed by me during the first run (too slow); the 3-regular Tseitin runs beyond 99 variables and random 3-CNF beyond n=290 were killed by the machine's out-of-memory killer (the Python DAG code holds the binary-resolution expansion in memory), not selected. The sizes missing from the tables were stopped, not selectively dropped; no run was discarded for its result. Reduction was computed only up to 60,000 nodes.
Sizes are **upper bounds on the shortest resolution refutation** for these formulas, produced by one solver with one seed (D6 V.3, V.5.3, V.5.4).

### 5.1 What the transitive reduction does to refutation DAGs

Aggregate over 77 instances with the reduction computed: nodes before = nodes after in every one: True; LRAT edges kept after reduction: median 0.33, range 0.11–0.76.

Binary-resolution graph: edges kept median 0.88; instances where the reduced graph is no longer a valid refutation (some line lost a premise): 52 of 52.

All proofs verified by drat-trim and lrat-check: True (92 instances).

So the optimizer never changes the number of lines or the number of nodes; it removes a large part of the premise edges, and in every binary-resolution graph computed (52 of 52) some line loses a premise, so the reduced graph is no longer a resolution refutation (section 2.2.1). The measured edge reduction is
a measurement of how many premises are re-reachable through other premises, not of any shortening.

### 5.2 The cone trim: the real shortening

Before = CaDiCaL's added lemmas; after = core lines (LRAT). Means over the instances of that size; reduction columns use only instances with at most 60,000 nodes.

| instance | N vars | CaDiCaL lemmas (DRUP lines) | core lines after trim | kept | binary res. steps after trim | reduction: edges before→after (LRAT graph) | lines losing a premise |
|---|---|---|---|---|---|---|---|
| PHP_n, 1 inst. | 12 | 15 | 6 | 40% | 54 | 60→30 | 5 of 6 |
| PHP_n, 1 inst. | 20 | 48 | 29 | 60% | 300 | 329→123 | 26 of 29 |
| PHP_n, 1 inst. | 30 | 156 | 122 | 78% | 1,776 | 1,898→527 | 106 of 122 |
| PHP_n, 1 inst. | 42 | 1,099 | 944 | 86% | 15,279 | 16,223→2,649 | 872 of 944 |
| PHP_n, 1 inst. | 56 | 7,474 | 6,579 | 88% | 111,490 | 118,069→19,033 | 6,016 of 6,579 |
| PHP_n, 1 inst. | 72 | 35,250 | 28,784 | 82% | 493,847 | 522,631→66,850 | 27,236 of 28,784 |
| PHP_n, 1 inst. | 90 | 297,342 | 243,650 | 82% | 4,519,691 | not computed (>60k nodes) |  |
| Tseitin torus, 1 inst. | 18 | 545 | 542 | 99% | 2,123 | 2,665→1,505 | 170 of 542 |
| Tseitin torus, 1 inst. | 32 | 7,589 | 7,127 | 94% | 37,217 | 44,344→16,203 | 4,167 of 7,127 |
| Tseitin torus, 1 inst. | 50 | 58,439 | 52,169 | 89% | 310,575 | 362,744→125,441 | 36,497 of 52,169 |
| Tseitin torus, 1 inst. | 72 | 1,856,682 | 1,491,196 | 80% | 9,804,759 | not computed (>60k nodes) |  |
| random 3-CNF 4.26n, 3 inst. | 30 | 48 | 31 | 63% | 264 | 294→142 | 21 of 31 |
| random 3-CNF 4.26n, 3 inst. | 50 | 96 | 66 | 69% | 769 | 836→312 | 48 of 66 |
| random 3-CNF 4.26n, 3 inst. | 70 | 189 | 136 | 72% | 2,048 | 2,183→655 | 99 of 136 |
| random 3-CNF 4.26n, 3 inst. | 90 | 544 | 422 | 78% | 7,010 | 7,432→2,427 | 296 of 422 |
| random 3-CNF 4.26n, 3 inst. | 110 | 1,341 | 999 | 74% | 17,682 | 18,681→6,640 | 678 of 999 |
| random 3-CNF 4.26n, 3 inst. | 130 | 1,934 | 1,575 | 81% | 31,020 | 32,595→10,096 | 1,158 of 1,575 |
| random 3-CNF 4.26n, 3 inst. | 150 | 3,463 | 2,827 | 82% | 61,010 | 63,837→18,708 | 2,096 of 2,827 |
| random 3-CNF 4.26n, 3 inst. | 170 | 8,910 | 6,366 | 71% | 141,786 | 148,153→44,244 | 4,883 of 6,366 |
| random 3-CNF 4.26n, 3 inst. | 200 | 32,238 | 22,415 | 70% | 557,877 | 580,293→156,590 | 17,983 of 22,415 |
| random 3-CNF 4.26n, 3 inst. | 230 | 103,381 | 68,275 | 66% | 1,801,888 | 1,106,893→256,909 | 33,845 of 40,435 |
| random 3-CNF 4.26n, 3 inst. | 260 | 147,376 | 99,866 | 68% | 2,699,976 | not computed (>60k nodes) |  |
| random 3-CNF 4.26n, 3 inst. | 290 | 432,059 | 284,165 | 66% | 8,317,095 | not computed (>60k nodes) |  |
| Tseitin 3-regular, 3 inst. | 15 | 56 | 53 | 94% | 306 | 358→169 | 28 of 53 |
| Tseitin 3-regular, 3 inst. | 21 | 100 | 95 | 95% | 663 | 758→308 | 57 of 95 |
| Tseitin 3-regular, 3 inst. | 27 | 327 | 300 | 92% | 2,538 | 2,838→1,134 | 162 of 300 |
| Tseitin 3-regular, 3 inst. | 33 | 343 | 334 | 97% | 3,739 | 4,074→730 | 241 of 334 |
| Tseitin 3-regular, 3 inst. | 39 | 1,530 | 1,187 | 78% | 11,981 | 13,168→4,196 | 689 of 1,187 |
| Tseitin 3-regular, 3 inst. | 45 | 1,649 | 1,633 | 99% | 8,920 | 10,553→6,584 | 480 of 1,633 |
| Tseitin 3-regular, 3 inst. | 51 | 4,244 | 3,369 | 79% | 24,750 | 28,118→13,774 | 1,531 of 3,369 |
| Tseitin 3-regular, 3 inst. | 57 | 10,464 | 6,823 | 65% | 42,794 | 49,617→17,709 | 4,078 of 6,823 |
| Tseitin 3-regular, 3 inst. | 63 | 22,043 | 16,756 | 76% | 147,735 | 164,491→36,535 | 12,270 of 16,756 |
| Tseitin 3-regular, 3 inst. | 69 | 27,844 | 22,030 | 79% | 157,943 | 179,973→54,474 | 14,319 of 22,030 |
| Tseitin 3-regular, 3 inst. | 75 | 41,501 | 33,593 | 81% | 234,799 | 268,393→72,781 | 23,233 of 33,593 |
| Tseitin 3-regular, 3 inst. | 81 | 25,634 | 18,024 | 70% | 106,246 | 124,270→41,968 | 11,666 of 18,024 |
| Tseitin 3-regular, 3 inst. | 87 | 134,318 | 108,071 | 80% | 743,459 | 398,096→131,294 | 32,846 of 54,337 |
| Tseitin 3-regular, 3 inst. | 93 | 183,794 | 160,133 | 87% | 1,276,209 | 340,510→107,970 | 33,586 of 53,557 |
| Tseitin 3-regular, 3 inst. | 99 | 351,027 | 290,677 | 83% | 2,050,414 | 338,034→106,542 | 30,653 of 49,173 |

The solver emits every lemma it learns; the cone keeps only those the empty clause reaches (drat-trim's core). The kept share is
**median 80% (range 33% to 100%)** over the 92 instances; for the largest instances of each family it is 82% (PHP_9), 80% (torus w=6), 68% (random 3-CNF, n=290) and 83% (3-regular Tseitin, 99 variables); the small instances vary most. This is
a measured shortening of *one solver's output*; it says nothing about whether a shorter refutation exists.

### 5.3 Growth fits

Models on `log y` against the number of variables `N`: polynomial `log y = a + b log N`, quasi-polynomial `log y = a + b (log N)²`, exponential
`log y = a + b N`; `R²` on `log y`, and the log₁₀ error of predicting the largest size from the others (negative = under-prediction).

**Core lines after the cone trim**
| family | sizes N (vars) | points | metric at largest N (mean) | poly R² (exponent) | quasi-poly R² | exp R² (rate/var) | best by R² | last-point pred. error, log10: poly / quasi / exp |
|---|---|---|---|---|---|---|---|---|
| PHP_n | 12–90 | 7 | 243,650 | 0.967 (5.2) | 0.989 | 0.988 (0.135) | quasi | -0.68 / -0.40 / +0.39 |
| Tseitin torus | 18–72 | 4 | 1,491,196 | 0.968 (5.5) | 0.982 | 0.993 (0.143) | exp | -0.75 / -0.58 / -0.03 |
| random 3-CNF 4.26n | 30–290 | 12 | 284,165 | 0.936 (4.2) | 0.967 | 0.992 (0.035) | exp | -0.61 / -0.43 / +0.24 |
| Tseitin 3-regular | 15–99 | 15 | 290,677 | 0.953 (4.6) | 0.972 | 0.976 (0.099) | exp | -0.48 / -0.33 / +0.06 |

**Binary resolution steps**
| family | sizes N (vars) | points | metric at largest N (mean) | poly R² (exponent) | quasi-poly R² | exp R² (rate/var) | best by R² | last-point pred. error, log10: poly / quasi / exp |
|---|---|---|---|---|---|---|---|---|
| PHP_n | 12–90 | 7 | 4,519,691 | 0.975 (5.6) | 0.994 | 0.983 (0.143) | quasi | -0.64 / -0.34 / +0.50 |
| Tseitin torus | 18–72 | 4 | 9,804,759 | 0.974 (5.9) | 0.986 | 0.992 (0.152) | exp | -0.72 / -0.53 / +0.06 |
| random 3-CNF 4.26n | 30–290 | 12 | 8,317,095 | 0.952 (4.7) | 0.978 | 0.987 (0.039) | exp | -0.60 / -0.40 / +0.33 |
| Tseitin 3-regular | 15–99 | 15 | 2,050,414 | 0.951 (4.6) | 0.966 | 0.963 (0.098) | quasi | -0.47 / -0.33 / +0.06 |

Reading the fits. **[measured] + [reading].** On these ranges the three models are not separated by `R²`: every `R²` is above 0.93, differences are in the
second decimal, and the family with the best fit changes with the metric. The leave-last-out error is informative: the polynomial model
under-predicts the largest size by a factor of 3 to 6 in every family (−0.5 to −0.75 in log₁₀), the quasi-polynomial model by
about 2 to 4, the exponential model is within a factor of about 1 to 3 (in either direction). That favours exponential growth but is
not decisive, because the ranges are one to two decades in size and CDCL's output also depends on heuristics.
Fitted exponential rates per variable: PHP about 0.135 to 0.14, torus about 0.14, 3-regular Tseitin about 0.10, random 3-CNF about 0.035 to 0.04.

### 5.4 Against the classical bounds (sanity checks, not tests)

| family | classical bound for resolution | what the measurement shows |
|---|---|---|
| PHP_n | `2^{Ω(n)}` (Haken 1985; dag-like and tree-like) | steep growth, about ×4 to ×9 per increase of n; consistent; sizes at n ≤ 9 only |
| Tseitin on expanders / tori | `2^{Ω(N)}` for expanders (Urquhart 1987; Ben-Sasson-Wigderson 2001 via the width bound, V.3.4/V.3.5); grids of side `w` give `2^{Ω(w)}` | torus: ×7 (w=4→5), ×29 (w=5→6); consistent; 3-regular graphs: rise with high variance across seeds (graph expansion differs) |
| random 3-CNF at the threshold | `2^{Ω(n)}` (Chvátal-Szemerédi 1988; constant is tiny) | rate ≈ 0.035/var; the measured range (n ≤ the largest shown) is inside the regime where polynomial and exponential fits are not separable: **neither confirms nor contradicts** the asymptotic bound |

None of this is evidence about cutting planes, Frege or NP versus coNP: it is resolution, a system for which exponential lower bounds are classical.
That the optimizer's cone and reduction behave the same way on all three families is expected, since they act on the DAG and not on the formula.

## 6. Status: what closed, what is open

**Closed [Lean].** The optimizer is the least table with its reach and has the fewest uses (p9.1, p9.2); its limits for proofs are exact
(p9.3 to p9.5); a fast implementation is proved equal (p9.7); the native-method doc points are corrected (p9.9 to p9.11); the NP card and
its direction, R.12c and the size-to-polynomial bridge are in Lean (p9.12 to p9.18), standard axioms only, no `sorry`/`axiom`/`native_decide`.

**Measured.** Refutation sizes, cone trim and reduction effect for three families (section 5).

**Closed [Lean], 2026-12-06.** The transfer CP ⇒ triangle-dag with `size ≤ |P|` (p9.27), N2 as protocol hardness (p9.28), the card's
`CrossingCost` is exactly a size bound (p9.29), the self-contained open statement and its CP consequence (p9.30), the reductio links (p9.31).

**Open.** N2 (p9.23), now one Lean `Prop` (`RandomThreeCNFTriangleHard`); everything from it to NP ≠ coNP (needs every proof system, so also Frege N3, and N1 on the minimal remnant); the
barrier check for any closing argument (D6 V.7); for P versus NP, N4. **Not claimed:** any lower bound, any resolution of NP ≠ coNP or P ≠ NP.

**Next target.** The transfer "N2 gives `CrossingCost`" is done (section 10). Left: on resolution, instantiating `resolution_not_polyBounded`
for an explicit expander family by proving D6's two Tseitin hypotheses (not begun); a family form of `randomCP_of_N2` (pick one hard
instance per `n` and feed `cp_not_polyBounded`, needs `n^ε` beats `log n` in Lean; not done).

## 7. Notes on D6 and IM (no copied file is changed; these are notes only)

* IM `Optimizer.lean` docstring, "every derivation, and with it every explanation, survives": restrict to "every chain of uses" (2.2.1).
* D6 E.0.2 "the shortest form": fewest uses for a fixed reach (`reduce_card_le`), not a shortest chain and not a smaller proof.
* `NATIVE-METHOD.md` 0.2: move "every pass lowers a measure" out of the proved list or cite `pairUp_lowers` for the one pass that is proved.
* `iterate_clog_pairUp`: say "groups", or prove the depth statement for the DAG; `pairUp_merges_a_use` is the counterexample to the depth reading.

## 8. Reproduce

`./check.sh` (about 30 s once built) rebuilds, writes `depmap.log`, exports `dag/`, reduces, writes `dag/CHAIN.md`, cross-checks the reduction
against networkx and runs `scripts/crosscheck.py`. Sections 10 and 11 are in `V9PNP/Protocol.lean`, `OpenStatement.lean`, `Bridge.lean`, `Reductio.lean`, built by the same script. The probe: `probe/run.py [php|tseitin_grid|tseitin_exp|tseitin_exp2|rand3|rand3b]`
(needs `python-sat` and `tools-src/drat-trim`), then `probe/fits.py` writes `probe/fits.md`. Tools used: drat-trim `2e3b2dc`, CaDiCaL 1.9.5 (pysat `cadical195`).

## 9. Outlook: which known routes bear on N2 (assessment, added 2026-12-06; no new claims, no Lean, no measurements)

*Marks: **[sourced]** = read in a fetched abstract or paper text on 2026-12-06 (source named); **[recalled]** = from memory, not re-read; **[reading]** = our judgement.*
"BLANK approach" is not a name that occurs in D6, gravity, IM, dmp, pequalnp-proofs, cm or the RH repo (grep of all of them, 2026-12-06). *Update: the first author clarified it means D6's reductio method (break the problem down, then rebuild it in readable steps); that is carried out in section 11.* Rank 1 below is done (section 10).

**Where the literature stands on N2 [sourced].**
* Random `Δ`-CNF with `Δ = Θ(log n)`: exponential lower bounds for cutting planes. Hrubeš-Pudlák and, independently, Fleming-Pankratov-Pitassi-Robere (both FOCS 2017) gave `2^{n/polylog n}`; Sokolov (STOC 2024, "Random (log n)-CNF are hard for cutting planes (again)") gives `2^{Ω(n)}` for `Δ ≥ c log n` with a much simpler "bottleneck counting" proof (ACM DL abstract and introduction).
* Constant width (random 3-CNF): still open; Risse's 2026 lecture description (Lund/Copenhagen, 29 Jan 2026) calls "lower bounds for CNF formulas of constant width" an open problem that remains after Sokolov's proof. This is N2.
* Lifting with the Index gadget of size `m = n^δ` (Garg-Goeoes-Kamath-Sokolov, STOC 2018 / ToC 2020, abstract and Theorems 1 and 2): resolution width `w` of an `n`-variable `k`-CNF gives `n^{Ω(w)}` size for dag-like protocols and triangle-dags (= cutting planes) on a `(k+O(1))`-CNF with `n^{O(1)}` variables. **[reading]** So explicit constant-width formulas that are hard for cutting planes *exist* (lifted ones); what is open is the *random, unlifted* 3-CNF. D6's `LiftCP` hypothesis is therefore a published theorem (read for CP, syntactic versus semantic CP aside) that is not in Lean; the "hypothesis" in `API/NP.lean` is not an open problem.
* Constant-size gadgets: "a lifting theorem that uses gadgets of constant size" is called the major open problem of the lifting literature (Chattopadhyay-Filmus-Koroth-Meir-Pitassi, journal version) and "unknown" in the CCC 2024 classification paper; the gadget-size record for the Index gadget in the ITCS 2022 abstract is near-linear. XOR as gadget fails for CP because lifted Tseitin has quasi-polynomial CP refutations (D6 V.4.11, Dadush-Tiwari 2020, **[recalled]**).

**Ranking by what could give a real foothold with what we have.** "Foothold" means something we can do and check locally; none of these is a route to a proof of NP ≠ coNP.

| rank | route | bears on N2 / NP ≠ coNP? | what our tooling honestly contributes | smallest local next step |
|---|---|---|---|---|
| 1 | Proof complexity: formalise the transfer *N2 ⇒ `CrossingCost`* that D6 V.6 says is not stated in Lean (CP refutation ⇒ dag-like protocol of comparable size, Pudlák 1997 direction **[recalled]**) | Directly: it turns N2 from prose into a Lean statement, so the card's open step is exactly the protocol-hardness statement and nothing else | Lean card, `hypsOn`/`restsOn` to show exactly what rests on N2 | State "dag-like protocol" and "threshold line is a half-space protocol node" in Lean; prove the size-preserving direction for CP lines on a finite variable set. Unestimated; likely days of Lean work, not a lower bound |
| 2 | Proof complexity: exact small cases (minimum-size refutations for tiny formulas via SAT-encoded search, LRAT-checked) | Does not bear on asymptotics; gives a certified table for `n ≤ ~6` | Cone trim and LRAT pipeline already built (section 5) | Not done; the literature on exact minimal resolution refutations was not checked here (**unverified**). Low value for N2 |
| 3 | Lifting theorems | Provide hard lifted formulas (sourced above); do not reach random 3-CNF; constant-gadget lifting is open | Nothing new | Write `GGKS Theorem 2` as a Lean `External` input with the exact gadget size `n^δ` (already `LiftCP`); check that the syntactic-versus-semantic gap in D6's note is stated |
| 4 | Barrier checks (relativization, natural proofs, algebrization) | They constrain *closing arguments*; Williams (SICOMP 2016) shows constructivity is unavoidable for NEXP lower bounds, i.e. any such lower bound must exhibit a constructive property useful against the class **[sourced]**. For proof-complexity lower bounds on one specific formula, D6 V.4.2 argues natural proofs do not bite **[reading]**; no check of this was done here | None | Write down, for N2, which of the three barriers a lifted-protocol argument passes (a note, not a theorem) |
| 5 | Williams' algorithmic method (faster circuit-SAT ⇒ lower bounds) | Gives `NEXP ⊄ ACC` (JACM 2014, abstract); it avoids relativization and algebrization and, by diagonalisation, natural proofs (his own discussion **[sourced]**). It is about circuit classes, not proof systems, and it is not a route to N2 | None | None |
| 6 | Razborov's pseudorandom generators hard for k-DNF resolution and polynomial calculus (Annals 2015) | Concerns hardness of PRG-based tautologies for weak systems; connection to N2 not established here (abstract only seen as title: **unverified**) | None | Read before considering |
| 7 | GCT (Mulmuley-Sohoni) | Algebraic (VP versus VNP); occurrence obstructions are impossible (Buergisser-Ikenmeyer-Panova, FOCS 2016 / JAMS 2019, abstract **[sourced]**); multiplicity obstructions not ruled out. Not about NP versus coNP | None | None |

**What our tooling cannot do (restating D6 V.5.3, V.5.4 and section 2).** The optimizer and the cone trim shorten *a given* refutation; the probe measures what one CDCL solver finds. Both give upper bounds on the shortest refutation, never lower bounds, and finding a near-shortest resolution refutation is NP-hard (Atserias-Mueller). The measured exponential-looking growth (section 5.3) does not distinguish exponential from quasi-polynomial on these ranges and says nothing about cutting planes. **There is no viable in to P versus NP in the sense of a route we could close;** the realistic contribution is making the open step precise and machine-checkable (rank 1) and reporting the sourced state of the field accurately.

**Not claimed.** Any lower bound; that N2 is close; that any listed route would settle NP versus coNP (cutting planes is not the strongest proof system, D6 V.6).

## 10. N2 as protocol hardness: the transfer, machine-checked (added 2026-12-06)

*Marks as in section 0: **[Lean]** = theorem in this folder, standard axioms only (`depmap.log`); **[sourced]** = read in a fetched abstract or paper on 2026-12-06; **[recalled]** = not re-read.*

### 10.1 The model (`V9PNP/Protocol.lean` §1, p9.25)

A split `s : α → Bool` gives Alice the variables with `s v = true`. A **triangle** for `s` is a set `{z | a z < b z}` of 0/1 points where
`a` reads only Alice's bits and `b` only Bob's (rational values). A **dag-like protocol** for the search problem of a CNF `F` ("given `z`,
name a clause of `F` that `z` falsifies") with node sets in a class `𝒞`: finitely many nodes, each with a set `R v ∈ 𝒞`; the root's set is
everything; every node is a leaf (one clause of `F` falsified on all of `R v`) or its set is covered by the sets of at most two nodes of
smaller rank. Size = number of nodes. A *triangle-dag* is one with `𝒞 = IsTriangle s`. This is the model of Hrubeš-Pudlák 2017 and
Garg-Goeoes-Kamath-Sokolov 2018 (GGKS abstract: triangle-dags capture cutting planes **[sourced]**); the rank replaces "acyclic" and is
equivalent for finite dags **[reading]**. `DagProtocol.solves` **[Lean]**: walking down from the root always ends at a correct answer.

### 10.2 The transfer (`cp_to_triangleDag`, p9.26 to p9.28)

**Theorem [Lean].** For every CNF `F`, every finite set of CP lines `P` with `CPRefutes F P` (D6's syntactic cutting planes:
axioms are the clause lines, rules add, scale, divide-and-round, each conclusion in `P`), and **every** split `s`, there is a triangle-dag
for the search problem of `F` with **at most `|P|` nodes**.

Construction: the nodes are the derivable lines of `P`; a line's set is where it *fails* at 0/1 points; the root is `0 ≥ 1`, which fails
everywhere. A line `Σ c_i x_i ≥ d` splits as `Σ_{Alice} c_i x_i < d − Σ_{Bob} c_i x_i`, a triangle for every split (`failSet_isTriangle`).
An axiom line fails exactly where its clause is falsified (leaf). An added line fails only where one premise fails; a scaled one where its
premise fails; a rounded one where its premise fails (on 0/1 points rounding is sound, `holds_round_bp`). Children are taken from a
shortest derivation (`Nat.find` on a height-indexed derivation `CPRh`), which gives the rank.

**Size relation:** `size ≤ |P|`, exactly; no constant, no polynomial blow-up, for every split. Consequences **[Lean]**:
`cp_lower_of_protocol` (hardness `S` under one split ⇒ every refutation has `≥ S` lines), `crossingCost_of_triangleHard`,
`n2_of_n2Protocol` (`N2Protocol F b ⇒ Card.N2 F (1/2) b`), `cp_not_polyBounded_of_protocol`. With `crossingCost_iff_size` (p9.29) the
card's N2 is exactly a size bound, and protocol hardness implies it. **N2 has become exactly "protocol hardness"** in the sense that the only
open input of the card on the CP side is now a protocol lower bound; the converse (CP hardness ⇒ triangle-dag hardness) is not claimed,
see 10.3.

### 10.3 D6's syntactic-versus-semantic note, checked

D6's LiftingNP note says GGKS prove their bound "for semantic triangle-dags, which contain the syntactic integer-coefficient lines used here".
The direction used is: a lower bound for the *larger* class (all triangle-dags) gives a lower bound for the *smaller* one (D6's syntactic CP).
That direction is correct and is now the theorem `cp_to_triangleDag` **[Lean]**. The converse direction fails in general: Filmus-Hrubeš-Lauria
(STACS 2016) give a CNF with polynomial semantic-CP refutations whose syntactic-CP refutations need `2^{n^{Ω(1)}}` lines **[sourced]**. So a
triangle-dag lower bound is a *sufficient* condition for N2(CP), not known to be equivalent for random 3-CNF **[reading]**. A second passage
D6 flags (search of the lifted CNF `F∘g` versus the composed search `S_F∘g^n`) is not needed here, since our statements are about the CNF's own
search problem; it is not formalised.

### 10.4 The exact open statement (`V9PNP/OpenStatement.lean`, Mathlib only)

```lean
-- φ : Fin m → Fin 3 → Fin n × Bool   (clause j, position k: variable and sign)
def FalsifiesClause φ z j := ∀ k, z (φ j k).1 ≠ (φ j k).2
def Unsat φ := ∀ z, ∃ j, FalsifiesClause φ z j
def IsTriangle s T := ∃ a b : (Fin n → Bool) → ℚ, (a reads only {v | s v}) ∧ (b reads only {v | ¬ s v}) ∧ T = {z | a z < b z}
structure TriangleDag φ s  -- nodes, triangles, root = univ, leaves name a falsified clause, inner nodes covered by two lower-rank nodes
def TriangleHard φ s (S : ℝ) := ∀ D : TriangleDag φ s, S ≤ D.nodes.card
def frac m n p := #{φ | p φ} / #(Fin m → Fin 3 → Fin n × Bool)

def RandomThreeCNFTriangleHard : Prop :=
  ∃ Δ : ℕ, ∃ ε : ℝ, 0 < ε ∧
    Tendsto (fun n => frac (Δ * n) n fun φ =>
      Unsat φ ∧ ∃ s, TriangleHard φ s ((2 : ℝ) ^ ((n : ℝ) ^ ε))) atTop (𝓝 1)
```

In words: for some density `Δ` and `ε > 0`, a uniformly random 3-CNF with `Δn` clauses on `n` variables is, with probability `→ 1`,
unsatisfiable and has a split of its variables under which every triangle-dag for its falsified-clause search has at least `2^{n^ε}` nodes.
`Unsat` is included so that hardness is not vacuous (a satisfiable formula has no triangle-dag at all). Proved consequence **[Lean]**
(`randomCP_of_N2`): w.h.p. the formula is unsatisfiable and every D6 CP refutation has `≥ 2^{n^ε}` lines. **[open]**: the statement itself.
Known: true with width `Θ(log n)` in place of 3 (Sokolov 2024, Theorem 1.3: every *semantic* CP proof has size `2^{Ω(n)}` w.h.p. for
`Δ ≥ c log n` **[sourced]**). Proposing it to google-deepmind/formal-conjectures needs the first author's explicit word; nothing was sent.

## 11. The reductio (D6's method): break ¬N2 down, then rebuild upward (added 2026-12-06)

*D6's method, as the first author clarified it: assume the negation of the open step, push consequences one checked link at a time until
either a statement known false appears (a contradiction) or the simplest statement equivalent to the open step is reached; then rebuild the
chain upward in readable steps.*

### 11.1 Down: the chain in Lean (`V9PNP/Reductio.lean`, all **[Lean]**, `hypsOn` empty except where the open statement is a hypothesis)

| link | statement | Lean |
|---|---|---|
| ¬N2 | for every `Δ` and `ε > 0`, the share of random 3-CNFs that are unsatisfiable *without* a CP refutation of `< 2^{n^ε}` lines does not tend to 1 | `notRandomCP_iff` (exact unfolding of `¬ RandomCPHard`) |
| L0 | at one instance, "no size bound `S`" is exactly "a CP refutation with `< S` lines" (`ShortCP φ S`) | `link0`, `cpHard_iff` |
| L1 | `ShortCP φ S` ⇒ `φ` unsatisfiable (soundness, via the protocol) | `link1` |
| L2 | `ShortCP φ S` ⇒ under **every** split, a triangle-dag with `< S` nodes | `link2` (= `cp_to_triangleDag`) |
| L3 | ⇒ no split makes `φ` triangle-hard at `S` | `link3` |
| R | ¬N2(CP) ⇒ ¬`RandomThreeCNFTriangleHard` | `notRandomCP_imp_notTri` |
| E | the card's N2 is exactly a CP size bound | `crossingCost_iff_size`, `n2_iff_size` |

### 11.2 Where it stops: outcome (b), no contradiction

The deepest proved consequence of ¬N2 is: *random 3-CNFs at linear density have (with probability not tending to 0) small triangle-dags
under every split.* Is that known false? Checked against what is known **[sourced]** unless marked:

* Triangle-dag / semantic-CP lower bounds are known for random `Δ`-CNF with `Δ ≥ c log n` (Sokolov 2024 Thm 1.3; HP17, FPPR17/JACM 2022),
  and for lifted constant-width formulas (GGKS). Neither is about random 3-CNF, so neither contradicts L3. Turning a width-3 random formula
  into a width-`log n` random one without losing CP size is not a known reduction **[reading]**; the JACM version of FPPR introduces its result as
  the first CP lower bound for random `k`-SAT, "provided k is large enough" (`k = Θ(log n)`).
* Constant width is stated as open after Sokolov (section 9, Risse 2026 **[sourced]** there).
* We found no source giving short CP refutations of random 3-CNF at linear density, so ¬N2 is not known *true* either; our search was not
  exhaustive **[reading]**.

So **no link reaches a statement known false**. The chain ends at outcome **(b)**: the simplest statement *proved equivalent* to N2 is the
size form (E: "every CP refutation of the instance has `≥ 2^{n^ε}` lines", equivalently `¬ ShortCP`), and the cleanest statement that
*implies* it is `RandomThreeCNFTriangleHard` (10.4). Equivalence of the two is not known (10.3).

**Barriers.** Relativization concerns statements about oracle machines; N2 is a combinatorial statement about one proof system on one
distribution, and lower bounds of exactly this kind are proved (log-width case), so relativization does not block it **[reading]**. Natural
proofs (Razborov-Rudich) concern circuit lower bounds; their proof-complexity counterpart is that feasible interpolation fails for strong
systems under cryptographic assumptions (Extended Frege: Krajíček-Pudlák 1998, **[secondary]**, see 12). Cutting planes, syntactic and
semantic, *has* feasible interpolation via monotone real circuits (Pudlák 1997; Hrubeš 2013 and FHL 2016 abstracts **[sourced]**), so that
barrier does not apply to N2 **[reading]**. The barriers do apply to the step after N2: NP ≠ coNP needs superpolynomial lower bounds for
*every* proof system (Cook-Reckhow 1979 **[recalled]**), including Frege and EF.

### 11.3 Up: the chain rebuilt in plain words

1. **The question.** Is there, for a random 3-CNF formula with many clauses, a short certificate that it has no solution? (NP ≠ coNP
   says: for *some* unsatisfiable formulas, never in *any* proof system.) **[classical]**
2. **One proof system.** Cutting planes writes clauses as inequalities over 0/1 variables and adds, scales and rounds them until `0 ≥ 1`.
   N2 says: for random 3-CNFs this always takes at least `2^{n^ε}` lines. **[open]**
3. **Each line is a cut.** Split the variables between two people. Where a line fails is a "triangle": Alice computes one number from
   her half, Bob one from his, and the line fails exactly when hers is smaller. **[Lean]** (`failSet_isTriangle`)
4. **A proof is a search game.** Read backwards, the refutation is a map: start at `0 ≥ 1` (fails everywhere), and from any line that
   fails at the input step to a premise that also fails, until reaching a clause the input falsifies. The map has one stop per line.
   **[Lean]** (`cp_to_triangleDag`, `size ≤ |P|`)
5. **So hard games give long proofs.** If every such map, under some split, needs `2^{n^ε}` stops, every refutation needs that many
   lines; and the card turns that into "cutting planes is not polynomially bounded". **[Lean]** (`cp_lower_of_open`, `randomCP_of_N2`,
   `cp_not_polyBounded_of_protocol`)
6. **What is left.** Exactly one sentence: `RandomThreeCNFTriangleHard`. It is known for clause width `log n`, not for width 3. **[open]**
7. **What it would not give.** Neither NP ≠ coNP (other proof systems remain) nor P ≠ NP. **[classical]**

## 12. Why 0 = 1 is not a route (added 2026-12-06; no new claims)

* **D6 R.12c** **[classical]**: in the natural numbers 0 ≠ 1, and a proof of 0 = 1 there would prove every statement, P = NP and P ≠ NP
  alike, so it separates nothing; NP = coNP would not give P ≠ NP (P = NP implies NP = coNP; the useful direction is NP ≠ coNP ⇒ P ≠ NP,
  which is `np_ne_conp_imp_p_ne_np` here, **[Lean]**). The trivial model (`trivialModel`, `r12c_not_derivable`, **[Lean]**) shows the
  card's skeleton cannot derive P ≠ NP from NP = coNP.
* **D6 R.5a** **[Lean]** (in D6): 0 = 1 holds in exactly one commutative ring, the zero ring (Mathlib `subsingleton_iff_zero_eq_one`);
  without `1/2` the link `4 = 0` splits off (Z/2). Reading "O1: 1 = 0" as "P = NP" therefore has no content in the classical setting: it would
  be the inconsistent theory, not a statement about machines.
* **D6 Part X care point (claim X.72a)**: "O1 does not fail for any describable instance" is O1 itself, not a weaker side statement; and
  READINGS: supplying O1 is assuming it, and only if the base theory refutes it does the system collapse to the 0 = 1 of R.12c.
* **Goedel, honestly.** Completeness (1930) **[classical]**: a first-order sentence true in every model of a theory is provable from it; so
  "P ≠ NP holds in every model of ZFC" is the same as "ZFC proves P ≠ NP". Incompleteness **[classical]**: a consistent, effectively
  axiomatised theory containing arithmetic leaves some sentences undecided and does not prove its own consistency; whether P versus NP is
  independent of ZFC is open — no result we know of shows it **[reading]**.
* **Weak theories, what is actually proved.** Razborov 1995 (Izvestiya Math. 59:1, 205-227; abstract and introduction read on
  krajicek's mirror **[sourced]**): *if strong pseudorandom generators exist*, then `S^2_2(α)` cannot refute "α encodes a circuit of size
  `n^{log* n}` for SAT" (more generally, size `t(n) ≥ n^{ω(1)}` for any explicit function, given generators secure against size `2^{n^ε}`);
  for `S^1_2(α)` under a weaker assumption (generators secure against `n^ε`-depth circuits); and *unconditionally* for a "split" system that
  proves exponential lower bounds for constant-depth circuits. These are conditional (except the split system) unprovability results for
  circuit lower bounds in fragments of bounded arithmetic, not independence of P ≠ NP from ZFC. Krajíček-Pudlák 1998 (Inform. Comput. 140,
  82-94) **[secondary]** (read through Jeřábek's summary and bibliographic entries, paper not opened): if RSA is secure, `S^1_2` does not
  prove a weak consequence of Fermat's little theorem (equivalently it separates `S^1_2` from stronger bounded arithmetic) and Extended Frege
  has no feasible interpolation. It is a barrier for interpolation-based lower bounds for EF, not a statement about N2 or ZFC.
