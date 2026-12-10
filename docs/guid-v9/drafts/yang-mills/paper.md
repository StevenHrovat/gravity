# GUID v9 / Yang-Mills: from the hand-over side to the card's open step

*GUID v9 series, paper 1 of 7. Revision 8 (2026-12-07: adds section 0d, the note linking Draft 6's O1 to `NeutralGap`, the first author's readings, rows v9.43 to v9.48, and questions Q14 to Q16; no file of the Lean project is changed). Revision 7 (2026-12-07: adds section 0c, the sector correction and the obstruction map from the MOI-37 runs; rows v9.39 to v9.42; the named open step is restated as the singlet-sector condition with `HandoverSide` as the flux-side piece shown insufficient; section 5 and section 9 updated; section 8a re-checks axioms of the new files; no file of the Lean project is changed). Revision 6 (2026-12-06: adds v9.38, section 0b, the hand-over constant as an angle, `V9YM/Angle.lean`; an exact restatement, no new content toward the gap). Revision 5 (2026-12-06: adds section 0a, the honest spine, cited to file:line, section 8, the axiom re-check, and section 9, the running list of unresolved questions; no Lean file changed). Revision 4 (section 5a: from the chain form to `FineOneBox`; rev. 3 closes the grid lemma `GridPathSum`; rev. 4, section 5b, splits `FineStructureByPaths` into its parts, discharges all but the shell influences, and reduces `FineOneBox` to one shell bound). Grows from Draft 6 of GUID v8 (D6, Part III and Part X, claims III.5.6, III.5.9, III.10d/e,
III.13b, X.57, X.57b). Working draft, 2026-12-05. Every result carries a mark. The Lean project is
`guid-v9/yang-mills` (Lean `v4.34.0`, Mathlib `v4.34.0`, as D6's `docs/mass-gap/formal`). Paths are relative to it.*

**Plug in here.** Gives: the D6 Yang-Mills card's open step `YMOneBox` *derived* from the named kernel hypothesis
`HandoverSide`, for the physical slab ratios, with no free cost function left (slab: `d ≤ 14` continuations; box with seam:
`d ≤ 7`) **[Lean]**; D6's `FineOneBox` from one named shell bound on the actual Wilson box law (no `HandoverSide` needed), or from
`HandoverSide` and shell domination by paths; cells, block law, covariance and off-shell influences all discharged; the 1D
chain closed **[Lean]**; the full relation between `HandoverSide` and `HandoverSideRunning` **[Lean]**; a finite model with
an exact threshold for `HandoverSide` **[Lean]**. Needs: D6 III.1 to III.5 and X.2 (the container), the copied D6 modules
**[Lean]**. Route: the exact route of D6, stop 3, one link further. VIBE: three hand-over slabs press the factor to
`(√2 − 1)^3`, cost `3 log(1 + √2) = 2.644 > log 14 = 2.639` **[Lean]**.

**Scope correction (rev. 7).** Everything in the *Gives* paragraph above lives on the **centre-flux side** (twist, torelon, the
charged sectors `e ≠ 0`). The Clay mass gap is a **centre-singlet (glueball)** quantity. A floor on the flux side does not by itself
give the singlet gap, and section 0c exhibits a finite model class in which the two come apart. **The open step is therefore, as of rev. 7:**

> **Open step (rev. 7, one line).** For the Wilson box law, uniformly in cutoff and volume, the centre-neutral sector has a spectral gap above the
> vacuum, i.e. there is *no massless neutral mode* (`NeutralGap`, prose name, no Lean definition yet) **[open]**; `HandoverSide` is the flux-side piece
> and is **not** sufficient for it (section 0c).

**What this paper is not.** It is not a proof of the Clay Yang-Mills problem, nor of O1, nor of the singlet gap. The open step is still open. It
is narrower and sharper than before (section 5), and, after rev. 7, correctly located: the flux-side results below do not reach the Clay quantity.

## 0. What closed, in one table

| # | Claim | Mark | Lean |
|---|---|---|---|
| v9.1 | On the full running set, `HandoverSideRunning` is `HandoverSide` | **[Lean]** | `V9YM/Relations.lean`, `handoverSideRunning_univ_iff` |
| v9.2 | `HandoverSide` ⇔ `HandoverSideRunning` for every family of running sets | **[Lean]** | `handoverSide_iff_forall_running` |
| v9.3 | `HandoverSideRunning` is antitone in the running set; true on the empty set for every kernel | **[Lean]** | `handoverSideRunning_anti`, `handoverSideRunning_empty` |
| v9.4 | `HandoverSide` is monotone in the factor and survives restriction to a sub-family of cutoffs | **[Lean]** | `handoverSide_mono_factor`, `handoverSide_cutoff_restrict` |
| v9.5 | A certificate `‖Z_e‖ ≤ u Z_0` is the same as a bound on the ratio `‖Z_e‖/Z_0` (both directions) | **[Lean]** | `V9YM/Bridge.lean`, `ratio_le_of_cert`, `cert_of_ratio_le` |
| v9.6 | Under `HandoverSide`, the `3 L_h` slab ratio is `≤ (√2 − 1)^3 = e^{−3 log(1+√2)}` at every outside of every cutoff | **[Lean]** | `slabRatio_le`, `exp_neg_three_log` |
| v9.7 | **`HandoverSide` gives the D6 card's open step `YMOneBox`** for the input built from the physical slab ratios, every `d ≤ 14` | **[Lean]** | `cardInput`, `card_open_of_handoverSide` |
| v9.8 | Hence the card's conclusion (decay at a positive rate, summable path sum) for the physical slab ratios | **[Lean]** | `card_concl_of_handoverSide` |
| v9.9 | Box geometry: `HandoverSide` on three box layers + seam cost `δ ≤ 1/25`: ratio `≤ 1/7.45`, card open step for `d ≤ 7` | **[Lean]** | `three_boxes_seam_num'`, `boxRatio_le`, `card_open_of_handoverSide_seam`, `card_concl_of_handoverSide_seam` |
| v9.10 | The v9 card (`Problem`, `OpenStep "HandoverSide"`): input = kernels, open step = `HandoverSide`, conclusion = v9.8 | **[Lean]** | `V9YM/Card.lean`, `card`, `card_holds` |
| v9.11 | Toy kernel `K_t = 1 + t[y = x]` on `ZMod N`: `‖Z_e‖ = t/N`, `Z_0 = 1 + t/N` (`e ≠ 0`) | **[Lean]** | `V9YM/Toy.lean`, `secN_ordered`, `norm_secN_ordered`, `sec0N_ordered` |
| v9.12 | Exact threshold: `HandoverSide` for a family of toy kernels ⇔ every `t_i ≤ N/√2` (`N ≥ 2`); satisfiable (`t = 0`) | **[Lean]** | `handoverSide_ordered_iff`, `threshold_eq`, `handoverSide_uniform` |
| v9.13 | The running form is strictly weaker: a frozen family (`t_n = n`) violates `HandoverSide` but satisfies `HandoverSideRunning` on a running set | **[Lean]** | `frozen_separates` |
| v9.14 | Dependency map: every v9 theorem rests only on `propext`, `Classical.choice`, `Quot.sound`; open steps appear only as hypotheses | **[Lean]** (checker output) | `V9YM/DepMap.lean`, `depmap.log` |
| v9.15 | Transitive reduction of the project's dependency DAG (493 constants, 2228 direct edges, 1221 implied by longer paths; theorem layer 431 nodes, 1919 edges, 1013 implied) | **[Lean]** export + script, cross-checked | `scripts/ExportDAG.lean`, `scripts/reduce.py`, `scripts/layer.py`, `dag/CHAIN.md` |
| v9.16 | `d = 7` in v9.7/v9.9 covers the non-backtracking paths of `Z^4` (`2·4 − 1` continuations), which bound `μ_4 ≈ 6.77` | **[classical]** (the counting), **[reading]** (that the card's `d` is this count) | — |
| v9.17 | `HandoverSide` uniformly in the cutoff for the SU(2) Wilson hand-over slab | **[open]** | — |
| v9.18 | The chain form implies `FineOneBox` | **[open]**, reduced to v9.24 (v9.30), and v9.24 to its shell part (v9.34); `FineOneBox` itself reduced to one shell bound (v9.35) **[Lean]** | — |
| v9.19 | Path tail `Σ_{m≥n} x^m = x^n/(1−x)`; monotone in `x` | **[Lean]** | `V9YM/PathCount.lean`, `hasSum_tail`, `tail_mono` |
| v9.20 | Path domination + numeric path sum ⇒ D6's `OneBoxSum` (any finite geometry); shell decomposition | **[Lean]** | `oneBoxSum_of_paths`, `sum_le_shells` |
| v9.21 | `InfluenceByPaths` / `PathDominated`: the Wilson box influences are bounded by the path tail of the slab ratios | **[open]** (the identification; D6 III.5.4 reads it, **[paper]**) | `InfluenceByPaths`, `PathDominated` (definitions) |
| v9.22 | `HandoverSide` + v9.21 ⇒ path domination at `ρ = (√2−1)^3`, every `d ≤ 14`; with a numeric path sum ⇒ `OneBoxSum` | **[Lean]** | `pathDominated_of_handoverSide`, `oneBoxSum_of_handoverSide` |
| v9.23 | **1D chain closed**: one-site box on a chain of any length, `d = 1`: `HandoverSide` + v9.21 ⇒ `OneBoxSum` with `λ = 1/2`, `γ = 1/2` (path sum `≤ 0.30`) | **[Lean]** | `chain_shell_card`, `chain_pathSumBelow`, `chain_oneBoxSum_of_handoverSide` |
| v9.24 | `FineStructureByPaths`: `FineOneBox`'s structural part verbatim (cells, block spec of the lifted Wilson measure, covariance, `IsInfluenceBoundOn`) for every admissible box, with `OneBoxSum` replaced by v9.21 at `d = 7` | **[open]**, all parts but the shell influences discharged (v9.31 to v9.34) | `V9YM/Grid.lean` (definition) |
| v9.25 | `GridPathSum`: in every coarse volume a box (`|Λ₀| ≤ n_max`, diameter `≤ D₀`) with path sum at `7ρ₀` below `γ|Λ₀|` | **[Lean]** at `d = 7`, `D₀ = 10^8 − 1`, `n_max = 10^32`, `λ = 10^{−8}`, `γ = 1/2` (v9.29); earlier estimate `L ≈ 1.3·10^5` **[numerical]** only | `GridPathSum` (definition); `V9YM/GridSum.lean`, `gridPathSum_closed`; `numerics/grid_cube.py` |
| v9.26 | **`HandoverSide` + v9.24 + v9.25 ⇒ `FineOneBox T`** (D6's statement, unchanged) | **[Lean]** | `fineOneBox_of_paths` |
| v9.27 | A one-site box cannot satisfy the grid path sum at the hand-over rate (`d = 7`, any `λ ≥ 0`, `γ < 1`, `M ≥ 2`): two axis neighbours give `2·7ρ₀/(1−7ρ₀) > 1.9` | **[Lean]** | `not_pathSumBelow_single`, `siteDist_single`, `rho_ge` |

| v9.28 | Cube bound on any torus `(ZMod M)^4`, `1 ≤ L ≤ M`, wrap-around included, no condition on `M` beyond `M ≥ L`: if `0 ≤ t < 1`, `λ ≥ 0`, `7ρ₀e^λ ≤ t^8`, the cube's path sum is `≤ e^{λ(L−1)}/(1−7ρ₀) · 4L³·2t⁴/(1−t⁴) · ((1+t)/(1−t))⁴` | **[Lean]** | `cube_pathSum_le`, `depth_le`, `boxReach_cube_le`, `sum_cyc_le`, `sum_prod_cyc` |
| v9.29 | **`GridPathSum 7 (10^8 − 1) (10^32) (1/10^8) (1/2)`**: cube of side `10^8` when `coarseSide j ≥ 10^8`, the whole torus (empty outside) otherwise | **[Lean]** | `gridPathSum_closed`, `box_exists`, `cube_pathSumBelow`, `univ_pathSumBelow`, `hy_num` |
| v9.30 | **`HandoverSide` + `FineStructureByPaths T N Kh 7 (10^8 − 1) (10^32)` ⇒ `FineOneBox T`** (`hypsOn` = exactly these two) | **[Lean]** | `fineOneBox_of_handoverSide_identification` |

| v9.31 | Cell geometry: the block map `x ↦ ⌊x_i/ℓ_k⌋` (fine torus of side `2(j+1)ℓ_k` to coarse torus of side `2(j+1)`) satisfies D6's `CellGeometry` with `c₀ = c₁ = 1`; cyclic estimates `ℓ·cyc_M + 1 ≤ cyc_N + ℓ`, `cyc_N ≤ ℓ·cyc_M + ℓ`, wrap-around included | **[Lean]** | `V9YM/Cells.lean`, `cellGeometry_blockCell`, `mul_cyc_block_le`, `cyc_le_mul_cyc_block` |
| v9.32 | The block specification of the lifted Wilson measure (the DLR box law, regrouped by cells) and its gauge covariance | **[Lean]** in D6 (`ProofPhase/OneBox2`, copied unchanged this round) | `wilsonBlockSpec`, `wilsonBoxSpec_covariant`, `fineOneBox_of_wilsonOneBox` |
| v9.33 | Locality: the fine box law reads the outside only through the plaquettes touching the block; with block cells, every coarse link whose relative site is at sup distance `≥ 2` from the box has influence `0` on every admissible class | **[Lean]** | `V9YM/Shell.lean`, `gaugeSpec_congr`, `wilsonBoxSpec_influence_zero`, `blockCell_influence_zero` |
| v9.34 | **`WilsonShellByPathsAll ⇒ FineStructureByPaths`**: cells, block law, covariance, off-shell influences and off-shell path domination discharged; left: shell influences on the actual box law, dominated by the path tail | **[Lean]** (the implication); `WilsonShellByPathsAll` **[open]** | `fineStructureByPaths_of_shell` |
| v9.35 | **`WilsonShellBound T C L` ⇒ `FineOneBox T`** for `C ≥ 0`, `L ≥ 436 C`, `L ≥ 1` (cube of side `L`, whole torus in smaller volumes, `λ = 1/L`, `γ = 1/2`, `D₀ = L − 1`, `n_max = L^4`); in particular `WilsonShellBound T (L/436) L ⇒ FineOneBox T`. Shell of a cube on `(ZMod M)^4`: `≤ (L+2)^4 − L^4 ≤ 80L^3` sites | **[Lean]** (the implication); `WilsonShellBound` **[open]** | `V9YM/ShellBox.lean`, `fineOneBox_of_shellBound`, `fineOneBox_of_shellBound_linear`, `cube_shell_oneBoxSum`, `shell_sub_cubeX` |
| v9.36 | **`HandoverSide` + `WilsonShellByPaths T N Kh 7 L` ⇒ `WilsonShellBound T (3·24^4) L`**; hence ⇒ `FineOneBox T` for `L ≥ 436·3·24^4 = 433 963 008` (the path tail over any box is `≤ 3·24^4`) | **[Lean]** (the implications); `WilsonShellByPaths` **[open]** | `shellBound_of_paths`, `sum_tail_le`, `fineOneBox_of_handoverSide_shellPaths` |
| v9.37 | 1D chain of slabs, `N = 2`: a change of both end faces moves the mean of any `f` of the relative centre twist by at most the sector ratio times `|f(0) − f(1)|`; through `n + 1` hand-over slabs, under `HandoverSide`, by at most `(√2 − 1)^{n+1}|f(0) − f(1)|` | **[Lean]**; that this twist carries the gauge-invariant influence across a slab is **[reading]**, its identification with the Wilson box influences **[open]** | `V9YM/Twist.lean`, `secN_two`, `twistMean_influence`, `chain_twistMean_influence` |
| v9.38 | **The hand-over constant as an angle.** With `θ = arctan(Z_tw/Z)` (`0 < Z_tw < Z`): electric ratio `(Z − Z_tw)/(Z + Z_tw) = tan(π/4 − θ)`, twist angle + electric angle `= π/4`; `tan(π/8) = √2 − 1`; electric ratio `≤ √2 − 1` ⇔ `F_e ≥ log(1 + √2)` ⇔ `θ ≥ π/8`; for `N = 2` a pointwise twist ratio `c` with `arctan c ≥ π/8` gives `HandoverSide` | **[Lean]** (exact restatement; supplies nothing toward the gap) | `V9YM/Angle.lean`, `tan_pi_div_four_sub`, `tan_pi_div_eight`, `elecRatio_eq_tan`, `twistAngle_add_elecAngle`, `elecRatio_le_iff_angle`, `log_le_elecF_iff_angle`, `handoverSide_of_twistAngle` |

| v9.39 | **Sector scope.** `HandoverSide` quantifies over nontrivial sectors `e ≠ 0` only (`ElectricSUNPress.lean:177-178`, the docstring at `:25-26`): it bounds the centre-flux (charged-sector) ratios `‖Z_e‖/Z_0`. The Clay gap is a statement about the centre-neutral sector. So the flux-side floor does not by itself give the singlet gap | **[reading]** (a statement of scope, read off the definition); physics comment on matter in section 0c.1 is **[reading]**, no source re-read | `ProofPhase/Unified/ElectricSUNPress.lean:177` |
| v9.40 | **Wilson `Z₂` single-link influence versus the slab ratio.** `linkInf β 1 = tanh(2β)/2 = t/(1+t²)` (`t = tanh β`); `tanh(2β)/2 ≤ tanh β` (one-plaquette scale); for `0 < t ≤ √2 − 1` and `A ≥ 2`, `t^A < t/(1+t²)`; at `t = √2 − 1` the influence is `√2/4`, and `6(d−1)·√2/4 > 1` for every `d ≥ 2` | **[Lean]** (six theorems, no `sorry`; elementary one-link facts, **not** a statement about the SU(2) box law); that `t^A` is the electric ratio of an area-`A` slab (2D `Z₂`, brute force) is **[numerics]** from `ym-c-exploration`, not re-run here | `/workspace/ym-endface/WilsonLocal.lean`: `linkInf_one:27`, `half_tanh_two_eq:30`, `half_tanh_two_le_tanh:36`, `area_break:47`, `selfdual_inf:57`, `column_fails:66` (helper `sqrt2_sub_one_le:43`) |
| v9.41 | **What a neutral Dobrushin condition would buy, and what positivity does not.** Markov kernel with Dobrushin coefficient `≤ c`: oscillation of every observable contracts by `c` per step, so `NeutralDobrushin (c ≤ 1 − ε)` would give geometric neutral decay. A positive spectrum (`w_i, μ_i ≥ 0`) makes every correlator `Σ w_i μ_i^n` log-convex, so the effective decay rate is nonincreasing: it bounds the gap from **above**; the constant correlator (zero gap) is allowed | **[Lean]** (abstract, finite; nothing about the Wilson measure) | `/workspace/ym-endface/NeutralRP.lean`: `osc_step:41`, `osc_iter:73`, `neutral_decay:83`, `logconvex:94`, `ratio_mono:111`, `const_corr:119` |
| v9.42 | **Two-layer toy: a critical neutral layer drives the singlet gap to `0` with a floored flux gap, positive transfer matrix, simple vacuum.** At `K = K_c`, `ε = 0.2`: singlet gap `g_even · m_s ≈ 0.70` (`0.719, 0.709, 0.704, 0.701, 0.699` for `m_s = 6…14`; `g_even = 0.0499` at `m_s = 14`), flux gap `g_odd = 0.353–0.354` (`0.416` at `ε = 0`, `0.254–0.257` at `ε = 0.6`). Uniqueness does not rescue it: projected to the `Z₂'`-even sector, `g_even · m_s = 6.28–6.33`; with a symmetry-breaking field `δ`, `g_even` is positive but `→ 0` as `δ → 0` (`δ = 0.01`: `0.175, 0.196, 0.220` for `m_s = 10, 12, 14`; `δ = 0.1`: `1.19`) while `g_odd` stays `0.34–0.35`. Away from criticality (ordered layer, symmetric sector) the singlet gap is `1.43`, above the flux gap `0.33` | **[numerics]** (Lanczos/dense, `/workspace/ym-endface/num/`); positivity of the transfer matrix: minimum eigenvalue `> 0` checked at `m_x = 3`, `m_s = 4`, `ε ∈ {0, 0.2, 0.6}` (`psdcheck.log`) **[numerics]**, and for all sizes by a Schur-product argument **[reading]**; a **two-layer toy**, so a non-implication inside the hypothesis class, **not** a statement about Yang-Mills | `num/uvac.py`, `uvac_run.py`; `uvac_crit_e0.log`, `uvac_crit_e02.log`, `uvac_crit_e06.log`, `uvac_critz2.log`, `uvac_dscale.log`, `uvac_delta.log`, `uvac_z2.log`; `twolayer.log`, `psdcheck.log` |

| v9.43 | **O1 is the flux-side piece; `NeutralGap` stays open on top.** D6's O1 (III.5.6) is `F_e(L) − 2C > log μ_4` at one box of fixed physical size, Lean form `FineOneBox` (III.5.9). It is built on the electric flux cost `F_e`, so it lives on the flux side. The sector correction (section 0c, v9.39) says the flux side alone is not sufficient for the neutral (glueball) gap. So O1 sharpens the flux piece, and `NeutralGap` is the open step on top of it. A starting-validity check of O1 (non-vacuity plus the strong-coupling base case) is in progress at `/workspace/o1-start/`; no results are claimed | **[reading]** (scope of O1, read off D6 III.5.6 / III.5.9 and section 0c); O1 itself and `NeutralGap` remain **[open]** | D6 `docs/paper/D6/draft/03-part-III-yang-mills.md` (III.5.6, III.5.9); section 0d.1 |
| v9.44 | **Colour with anti-colour (Elitzur / singlet selection).** Physical observables are gauge singlets **[classical]** (Elitzur's theorem). This locates the gap in the centre-neutral sector but does not give it: 4D U(1) has a Coulomb (nonconfining) phase (Guth 1980, Phys. Rev. D 21, 2291) with a massless photon (Froehlich and Spencer 1982, Commun. Math. Phys. 83, 411). The real SU(N) difference is that there is no single neutral gluon (the gluon is adjoint), so the lightest singlet needs at least two gluons; masslessness of that bound state is the open step | **[classical]** (Elitzur; Guth; Froehlich–Spencer); the SU(N) reading **[reading]**; masslessness of the bound state **[open]** | section 0d.2 |
| v9.45 | **Mirrored +i/−i pairs as instanton–anti-instanton pairs.** Topological charge ±1, θ-weights `e^{±iθ}`. Precedent: in 3D compact U(1), tunneling events (monopole-instantons) give the gap (Polyakov 1977, Nucl. Phys. B 120, 429; Goepfert and Mack 1982, Commun. Math. Phys. 82, 545) **[classical]**. In 4D Yang-Mills this is not established **[open]**. Virtual quarks: pure Yang-Mills has no quark field, and lattice pure SU(3) shows no string breaking, so the reading applies only to fields the theory contains | **[reading]** (the identification); 3D U(1) **[classical]**; 4D and the virtual-quark restriction **[open]** / **[reading]** | section 0d.2 |
| v9.46 | **Reflection (no quadrant 3 without quadrant 1; the pair gives the real) is reflection positivity.** It gives the Hilbert space and the transfer matrix (`NeutralRP.lean`, `osc_step`, `neutral_decay`), and the SU(2) Wilson loop has a real trace `2 cos φ` **[classical]**. It does not give the spectral spacing | **[reading]** (the identification); the Lean facts of v9.41; the SU(2) trace **[classical]** | section 0d.2 |
| v9.47 | **Tick and `TickGap`.** D6 I.6 gives the tick no value; `1/c` is not dimensionless (s/m). A fixed tick means a fixed lattice spacing; the remaining question is then `TickGap`: 4D SU(N) on a fixed lattice has a neutral gap at every coupling, uniformly in volume **[open]**, proved only in the strong-coupling / Doeblin region. D6 I.6 itself says that survival of the rate as the tick shrinks is what is open in Yang-Mills. The tick / fixed-physical-size definition question folds into O1's quantifier as a **[reading]**. The energy floor `h/T` (D6 measurement rule, resolution `1/T`) restates `NeutralGap`: the neutral sector never uses quanta below a fixed `m` as `T → ∞` | **[reading]**; `TickGap` **[open]** | D6 I.6, `docs/paper/D6/draft/01-part-I-dmp.md`; section 0d.2 |
| v9.48 | **The π-halving chain.** Identities: `e^{iπ} = −1` (Euler; `q3_is_q1_flipped` in sector-map form), `r = e^{iπ/2}`, `e^{iπ/4}` has equal real and imaginary parts, `tan(π/8) = √2 − 1` (Kramers–Wannier self-dual point, where `column_fails` stops the per-tick method), and a whole number of one-radian steps never closes a turn (`nat_ne_two_pi_mul_int`). Twelve theorems, axioms `[propext, Classical.choice, Quot.sound]` (`q3_is_q1_flipped` on `propext` alone) | **[Lean]** (the identities); the chain π, π/2, π/4, π/8 (flip, `r`, real = imaginary, strong = weak) is **[reading]**; ħ is per radian (`h` per full turn), not any of these fractions; no bearing on the gap | `/workspace/pi-chain/PiChain.lean` |

All **[Lean]** rows: `#print axioms = `[propext, Classical.choice, Quot.sound]`, `restsOn` empty (`depmap.log`). v9.38: axioms checked directly, file not yet in `depmap.log` (section 0b). v9.40 and v9.41 are standalone files outside the Lean project (`/workspace/ym-endface/`, Mathlib only), not in `depmap.log`: axioms checked directly on 2026-12-07 (section 8a). v9.48 is likewise standalone (`/workspace/pi-chain/PiChain.lean`, built against this project's Mathlib, not in `depmap.log`): axioms as in `/workspace/pi-chain/build.log`.

## 0a. The honest spine (rev. 5; every citation re-checked against the files on 2026-12-06)

This card has one proved floor, one named open step, and a positivity that is present but not used. Positivity is **not** the
glue of the series; the floor/ledger is. Paths are relative to `guid-v9/yang-mills`.

**(F) The floor, proved [Lean].** The ledger of `ProofPhase/Unified/Ledger.lean`: a lossy chain `Pays M c δ n`
(`M (i+1) ≤ e^{δ − c i} M i`, `Ledger.lean:77`) gives `M n ≤ e^{nδ − Σc} M 0` (`ledger`, `:84`), decay at rate `κ − δ` when every
cost is `≥ κ` (`decay`, `:90`), and summability when `δ < κ` (`summable_of_gap`, `:100`); contractions compose into such a chain
(`pays_of_submul`, `:175`). This is what turns "cost above floor" into a rate (`rate_of_costAboveFloor`, `:193`). In this card the
chain is the path sum `pathSum` of the slab ratios: `pathSum_pays` (`Unified/YangMills.lean:136`) shows it `Pays` with cost `Fe` and floor
`log μ` (`μ = |D|`, the path entropy), and `ym_instance` (`:161`) concludes decay at `κ − log μ > 0` and summability from the single
hypothesis `YMOneBox` (`:150`). The floor is clean: nothing in it is open.

**(O1) The open step of the flux side (rev. 7: this is no longer the whole open step for the Clay gap; see section 0c).** `HandoverSide N Kh` (`ProofPhase/Unified/ElectricSUNPress.lean:177`; unfolded in the iff at `:184`):
for every cutoff, nontrivial sector `e` and end-face outside, `‖Z_e‖ ≤ (√2 − 1) · Z_0` for the hand-over slab kernel. The v9 card is
`card` (`V9YM/Card.lean:55`) with `OpenStep "HandoverSide …" (HandoverSide I.N I.Kh)`; `card_holds` (`:65`) is the card read once:
`HandoverSide ⇒ Concl`. The next layer down (the route to D6's `FineOneBox` without `HandoverSide`) is `WilsonShellBound`
(`V9YM/Shell.lean:116`), also open. `HandoverSide` is not proved for any Wilson kernel; the SU(2) kernel statement is for finite face
spaces and the finite end-face reduction is not formalised (section 5).

**The hand-over rate.** `selfdual_cost : −log(√2 − 1) = log(1 + √2)` (`Unified/Encoder.lean:250`), `≈ 0.881`. D6's proved SU(2) per-box
statement is `su2_handover` (`ProofPhase/Crossover/HandOver.lean:71`): `log(1 + √2) ≤ max (twistF …) (elecF …)`. Note exactly what this is:
a lower bound on the **larger of the twist and electric costs**, not on the electric cost alone; the electric cost alone is
`HandoverSide`. (An earlier internal note called this `sun_handover`; no declaration of that name exists. The name is `su2_handover`.)
`handover_below_floor` (`Unified/YangMills.lean`, docstring at `:40`) records why the step stays open: `0.881 < log μ` once `μ ≥ 3`, while
`μ_4 = 6.77` (classical). The v9 trick is to press three slabs: `3 · 0.881 = 2.644 > log 14 = 2.639` (v9.7).

**Positivity: present, loose, not wired in.** Reflection (Osterwalder-Seiler) positivity of the SU(2) Wilson measure is proved per box in
the copied `Positivity/` library: `wilson_rp` (`Positivity/Wilson.lean:164`), `wilson_rp_SU2` (`Positivity/Concrete.lean:72`), with Gram and
Cauchy-Schwarz forms (`wilson_rp_gram`, `wilson_rp_cs`). No v9 declaration uses it: no `V9YM/*.lean` imports `Positivity.*`, and the
project's dependency DAG (`dag/edges.tsv`, 493 constants) has 0 edges into `wilson_rp`, and only two `Positivity.*` nodes, both Haar-measure
instance lemmas. So on this card positivity is available (and `#print axioms` of `wilson_rp_SU2` is standard, section 8) but **not a
link of the proved chain**. [reading, elementary, not Lean] Positivity of the kernel gives the trivial side `‖Z_e‖ ≤ Z_0`
(ratio `≤ 1`, by the triangle inequality for a nonnegative kernel); the open content is the quantitative `√2 − 1`, which reflection
positivity alone does not supply. Whether the reflected form can be made to give it is question Q5 below. (Rev. 7: in the abstract, positivity cannot give a *lower* bound on any gap, v9.41, `NeutralRP.lean:94, 111, 119`.)

**The act-doubling route is separate.** D6 also has a floor route by the act-doubling recurrence `z(n+1) ≥ 2 z(n) − c`
(`su2_gap_of_doubling_defect`, `ProofPhase/Flip/Floor.lean:312`). The v9 paper does **not** use it: that declaration is not a node of the v9 DAG
(0 hits in `dag/nodes.tsv` and `dag/edges.tsv`). It is not the v9 open step and no Lean statement links it to `HandoverSide`.

**GG (gate-crossing act).** [reading] The card's quantifier ranges over a literal expected outside: `Outside N Xf = Σ i, {e // e ≠ 0} × Xf i × Xf i`
(`V9YM/Bridge.lean:132`), i.e. the cutoff, the sector and the two end faces, and `slabRatio` (`:136`) is the cost the gate charges at each
`ω`. That is the structure GG needs (an explicit expected Outside against which the crossing is priced); whether "GG" as defined in the
v8/D6 text is exactly this is a naming claim for the user to confirm, not a Lean fact.

**Summary table (per card).** floor clean; O1 (flux side) one named statement, **insufficient for the singlet gap** (rev. 7, section 0c), with the singlet-sector condition as a second, separate open step; positivity loose (RP proved, unwired, and in the abstract it only bounds the gap from above, v9.41); GG applicable.

**Not a Clay proof.** `HandoverSide` is open. Nothing here proves the Clay Yang-Mills existence-and-mass-gap statement, nor O1, nor O2 to O4
(continuum limit, non-triviality, other groups). What is proved is the implication structure and the floor beneath it.

## 0b. The hand-over constant as an angle (rev. 6; v9.38)

**What it is.** An exact algebraic restatement of the existing constant `√2 − 1`. It does **not** supply the gap, does not
touch `HandoverSide`'s open content, and adds no hypothesis.

Write the twist ratio of a box as a tangent, `Z_tw/Z = tan θ`, with `θ = arctan(Z_tw/Z) ∈ (0, π/4)` (`twistAngle`). Then the
't Hooft / hand-over duality `r ↦ (1 − r)/(1 + r)` (`elec`, the map behind `elecF_eq_dual`, `ProofPhase/Flip/Floor.lean:111`) is
the reflection `θ ↦ π/4 − θ` of angles:

* `(Z − Z_tw)/(Z + Z_tw) = tan(π/4 − θ)` (`elecRatio_eq_tan`); twist angle + electric angle `= π/4`, an eighth of a turn
  (`twistAngle_add_elecAngle`).
* The fixed point is `θ = π/8` (a sixteenth of a turn), and `tan(π/8) = √2 − 1` (`tan_pi_div_eight`).
* Hence `‖Z_e‖/Z_0 ≤ √2 − 1` ⇔ `F_e ≥ log(1 + √2)` ⇔ **`θ ≥ π/8`** (`elecRatio_le_iff_angle`, `log_le_elecF_iff_angle`).

**`HandoverSide` for SU(2), restated.** For `N = 2` the card's open step reads: *at every cutoff and every end-face outside, the
hand-over slab's twist angle is at least `π/8`*. The Lean statement is the sufficient direction: a pointwise twist ratio `c` with
`arctan c ≥ π/8` gives `HandoverSide 2 Kh` (`handoverSide_of_twistAngle`, through `handoverSide_of_twist` and `cstarN_two`). The
converse (pointwise sharpness of the `N = 2` sector bound) is elementary but not written in Lean. The same map is the
Kramers–Wannier map `tanh β* = e^{−2β}` (one `Z_2` bond: `r = e^{−2β}`, electric ratio `tanh β`), so `π/8` is its self-dual point
**[classical]**; reading the hand-over slab as an effective `Z_2` centre bond on the confining side of that point is **[reading]**.

**Scope.** The "eighth of a turn" here is specific to the `Z_2` centre (`N − 1 = 1`). For general `N`, the II.13.3 map
`x ↦ (1 − x)/(1 + (N − 1)x)` becomes `θ ↦ arctan √(N−1) − θ` in `w = √(N−1)·x = tan θ`; for SU(3) the angle `arctan √2` is not a
rational fraction of a turn **[paper]** (elementary; not in Lean). The `N ≥ 3` Lean bound `rhoN` keeps the target `√2 − 1` and is
not sharp there (`ElectricSUN.lean:281`). Whether the SU(2) slab's angle actually is `≥ π/8` uniformly in the cutoff is v9.17,
exactly as open as before (section 9, Q1, Q9).

**Build.** Compiled standalone on 2026-12-06 (`lake env lean`, out-of-memory priority raised so it would be killed first;
`rh-v9-build` untouched). `#print axioms` for every theorem of `V9YM/Angle.lean`: `[propext, Classical.choice, Quot.sound]`. The file
is not yet imported by `V9YM.lean`, so `depmap.log` (v9.14) does not cover it; re-run the dependency map once the other build frees memory.

## 0c. The sector correction and the obstruction map (rev. 7)

Marks as in the table: **[Lean]** machine-checked, **[numerics]** computed, **[reading]** argued, not checked. Nothing in this section is a
statement about the actual SU(2) or SU(3) Yang-Mills measure beyond what the Lean theorems say literally; the toy results are
non-implications within a hypothesis class.

### 0c.1 Sector correction

`HandoverSide` (`ElectricSUNPress.lean:177`, `twistCertN … e` for `e ≠ 0`) and the twist floor of section 0b / v9.37 control the
**centre-flux** sector: the ratios `Z_e/Z_0` of the charged sectors, the twist or torelon energy. The Clay mass gap is a statement about the
**centre-singlet** sector: the spectrum of the Hamiltonian on neutral states above the vacuum (the glueball). Stated plainly: **the flux-side floor
does not by itself give the singlet gap.** v9.8 (the card's conclusion) is a decay of the path sum of the slab ratios, which are flux-side
quantities; it is not a mass gap in the Clay sense, and the paper never claimed so, but the earlier "Plug in here" wording did not say where the
step to the singlet sector sits. It sits in the open step.

[reading, standard physics, no source re-read for this paper] On matter: the weak bosons `W`, `Z` are colour singlets and do not touch the `SU(3)`
centre. What breaks the colour centre in nature is **dynamical fundamental matter** (quarks): flux strings then break and Wilson loops go to a
perimeter law instead of an area law. Pure Yang-Mills, the Clay setting, has an exact centre symmetry, so the flux sector and the neutral sector
are genuinely separate sectors there, and a result on one is not a result on the other.

[reading] Which D6 statements are on which side: `su2_gap_of_doubling_defect` (`ProofPhase/Flip/Floor.lean:312`) is stated for "every centre-even slice
observable", i.e. singlet-type, but under an unproved act-doubling hypothesis and by a route this paper does not use. `WilsonShellBound`
(`V9YM/Shell.lean:116`) and `FineOneBox` are stated on D6's gauge-admissible class (`ActAdm`, `ProofPhase/OneBox/Criterion.lean:58`): gauge-invariant
functions, so neutral in form. Gauge-invariant is not the same as centre-neutral (a Polyakov loop is gauge-invariant and centre-charged), so even
this is a reading. Both `WilsonShellBound` and `FineOneBox` are therefore the more promising *formulations* of the neutral-side condition, whereas
the route from `HandoverSide` to them (v9.21, v9.36) passes through the identification `InfluenceByPaths`, which is open and which 0c.2(b) shows
is not a per-slab comparison one can expect to hold.

### 0c.2 The obstruction map (MOI-37 runs; `/workspace/ym-endface/`)

**(a) A unique vacuum does not rescue "reflection positivity + flux floor ⇒ singlet gap."** **[numerics]**, two-layer toy
(`num/uvac.py`): a centre-odd flux layer (`m_x = 3`, the flux toy of `num/flux.py`, whose flux gap alone is `0.416`; `0.391` at `m_x = 4`, `twolayer.log`) coupled by an energy-energy term of strength `ε` to a neutral
layer (a 2D Ising transfer matrix of periodic width `m_s`, isotropic coupling `K`, `K_c = ½ log(1+√2) = 0.44069`). The coupled transfer matrix is positive, so in every finite size the
top eigenvalue is simple (Perron-Frobenius, exact) and the positive spectrum is the RP-type property that is available. At `K = K_c`:

| `ε` | flux gap `g_odd` | singlet gap `g_even`, `m_s = 6 … 14` | `m_s · g_even` | source |
|---|---|---|---|---|
| 0 | 0.416 | 0.1325 … 0.0562 | 0.795 … 0.787 | `uvac_crit_e0.log` |
| 0.2 | 0.353–0.354 | 0.1199 … 0.0499 | 0.719 … 0.699 | `uvac_crit_e02.log` |
| 0.6 | 0.254–0.257 | 0.0899 … 0.0347 | 0.539 … 0.485 | `uvac_crit_e06.log` |

So the flux gap is floored (`≥ 0.25` in these runs) while the singlet gap is `≈ 0.7/m_s` and shrinking with size. Uniqueness of the vacuum does not
help: (i) projecting to the symmetric (`Z₂'`-even) sector at `ε = 0.2` still gives `m_s · g_even = 6.28–6.33` for `m_s = 6…14` (`uvac_critz2.log`), still `→ 0`;
(ii) breaking the layer's symmetry by a field `δ` makes the vacuum unique, but then `g_even` is positive only because `δ > 0`: it goes `→ 0` as `δ → 0`
(`δ = 0.01`: `0.1747, 0.1962, 0.2196` at `m_s = 10, 12, 14`; `δ = 0.03`: `0.477–0.594`; `δ = 0.1`: `1.19`; `uvac_dscale.log`), with `g_odd` unchanged at `0.34–0.35`.
Away from criticality the symmetric sector is gapped: ordered layer, symmetric sector, singlet gap `1.428` against flux gap `0.334` (`uvac_z2.log`); disordered
side `K/K_c = 0.6`: `0.82` (`uvac_crit_e0.log`). The numbers `0.79` and `6.28–6.33` are close to `2π·(1/8)` and `2π·1`, the Ising scaling dimensions
(`1/8`, `1`) over the length; that is a consistency observation **[reading]**, not used. **What this shows:** within the class "positive transfer matrix,
simple (or symmetric) vacuum, floored flux gap" there is no implication to a singlet gap. It is a two-layer toy, so a **non-implication within the hypothesis class**,
**not** a statement that Yang-Mills has a massless neutral mode, and not a statement that its flux and neutral sectors decouple. The ordered-layer runs
(`twolayer.log`: singlet gap `1e-5`, flux gap `0.39 → 0.20` for `ε = 0 → 0.6`) are a different phenomenon (degenerate vacua) and are not the claim.

**(b) In Wilson `Z₂`, "link influence ≤ slab twist ratio" holds only at the single-plaquette scale.** **[Lean]** for the inequalities, **[numerics]/[reading]** for
the identification of the slab ratio. With `t = tanh β`: the influence of one staple flip on one link is `t/(1+t²)` (`linkInf_one:27`, `half_tanh_two_eq:30`),
which is `≤ t`, the one-plaquette electric ratio (`half_tanh_two_le_tanh:36`). But for `0 < t ≤ √2 − 1` and every `A ≥ 2`, `t^A < t/(1+t²)` (`area_break:47`):
in the **whole `HandoverSide` window** the influence of one link exceeds the electric ratio of every slab of area `≥ 2`, if that ratio is `t^A` (2D `Z₂`, brute force,
`ym-c-exploration`; not re-run). So an argument that charges each slab its sector ratio per link (the v9.37 / "next concrete target" Dobrushin-chain picture of
section 5b) compares local influence `~ t` with slab ratio `~ t^A` and cannot work as a per-slab comparison at box scale. This does **not** refute v9.21
(`InfluenceByPaths`), whose right-hand side uses the fixed bound `ρ = (√2−1)^3`, not the actual ratio; it removes the heuristic support for it.

**(c) The window where the hole sits.** **[Lean]** at the self-dual edge, **[reading, elementary]** elsewhere. At `t = √2 − 1` the link influence is `√2/4 ≈ 0.354`
(`selfdual_inf:57`) and the link Dobrushin column `6(d−1)·√2/4` exceeds `1` for every `d ≥ 2` (`column_fails:66`; the count `6(d−1)` is stated in the file's docstring without derivation; it matches the number of links sharing a plaquette with a
given link, **[reading]**). Solving `6(d−1)·t/(1+t²) < 1` by hand (not Lean): `d = 2`: `t < 0.1716`; `d = 3`: `t < 6 − √35 = 0.0839`;
`d = 4`: `t < 0.0557`. So Dobrushin's condition needs `t < 0.084` (at `d = 3`; `0.056` at `d = 4`) while `HandoverSide` allows `t ≤ 0.414`. The Lean file proves failure at the edge only;
failure on the whole interval `[threshold, 0.414]` follows from monotonicity of `t/(1+t²)` on `[0,1]` (elementary, not Lean). **That interval is where the real hole sits:** the regime that is
neither perturbatively weak nor covered by the flux floor.

**(d) The missing ingredient** is "no massless neutral mode", which *is* the singlet gap. **[Lean]** for the abstract part, **[reading]** for the conclusion. `NeutralRP.lean`
shows the implication direction (`osc_iter:73`, `neutral_decay:83`: a neutral Dobrushin coefficient `≤ 1 − ε` would give geometric decay of every neutral observable) and that positivity
supplies none of it (`logconvex:94`, `ratio_mono:111`: positivity gives an upper bound on the gap; `const_corr:119`: zero gap is allowed). Together with (a), the neutral-sector condition is not derivable
from the flux side plus positivity; it has to be proved on its own, and by (c) not by a weak-coupling Dobrushin argument alone.

### 0c.3 What was downgraded or relabelled in rev. 7

* The "open step" is no longer `HandoverSide` alone. `HandoverSide` is the flux-side piece; the open step is the singlet-sector condition (`NeutralGap`, header, section 5).
* v9.37's reading ("the twist is what carries the gauge-invariant influence across a slab") is **downgraded**: it remains **[reading]**, now with the per-slab comparison of 0c.2(b) showing it cannot hold link by link
  in `Z₂`. The 1D chain theorem itself (a statement about the relative twist) is unchanged **[Lean]**.
* v9.21 (`InfluenceByPaths`) stays **[open]**; its "heuristic support from D6 III.5.4" is withdrawn as support.
* The v9.8 conclusion is restated as what it is: decay of the flux-side path sum, not a Clay mass gap.
* Section 5b's "next concrete target" (Dobrushin-type estimate via disagreement chains charged the sector ratio) is **withdrawn as a next step**: 0c.2(b),(c) say it does not close.
* Nothing proved earlier is retracted; no Lean file of the project changed.

## 0d. Draft 6's O1 and the first author's readings (rev. 8)

Marks as in the table. Nothing in this section closes `NeutralGap` or O1. The Lean identities of v9.48 are machine-checked; the rest is scoped reading, classical precedent, or a named open step. No file of the Lean project is changed. A starting-validity check of O1 is noted only as work in progress: no results are claimed.

### 0d.1 O1 and `NeutralGap`

Draft 6's one-box statement (III.5.6, source `/workspace/repos/d6full/docs/paper/D6/draft/03-part-III-yang-mills.md`) is:

> **(O1)** At one box of fixed physical size, `F_e(L) − 2C > log μ_4`, with `C` a bound on the neutral excess act `c(kL)` on every multiple of `L`; in its Lean form, `FineOneBox` (III.5.9), uniformly over every boundary condition. **[open]**

O1 is built on the electric flux cost `F_e`. That is the flux side (the charged-sector ratios, the twist or torelon energy). Rev. 7's sector correction (section 0c, v9.39) says that the flux side alone is not sufficient for the centre-neutral (glueball) gap: a floor on `F_e` or on `HandoverSide` does not by itself give `NeutralGap`. `FineOneBox` is, as already noted in 0c.1, the more promising *formulation* of a one-box condition, but even there gauge-invariant is not the same as centre-neutral, and the route from `HandoverSide` to `FineOneBox` still passes through the open identification `InfluenceByPaths`.

So O1 sharpens the flux piece: it is the one-box, fixed-physical-size form of the flux-side statement, with the excess act kept. `NeutralGap` stays the open step on top of it. Folding the tick / fixed-physical-size definition question into O1's quantifier (section 0d.2, Tick) does not add a new open step; it makes explicit what "fixed physical size" means, and is marked **[reading]**.

A starting-validity check of O1 — that the box is well-posed (non-vacuity: the hypotheses can be met) and that the statement holds in the strong-coupling (Doeblin) region — is in progress at `/workspace/o1-start/`. No results are claimed here. Such a check, if completed, would show that the open base case is a real question about real boxes, not a vacuous one. It would not prove O1 in general, and it would not reach `NeutralGap`.

### 0d.2 Readings (first author)

The following are the first author's readings. Each is marked **[reading]**. The exact part that holds, and the care point, are stated with it. None of them is a proof of the gap.

**Colour with anti-colour.** Physical observables are gauge singlets: Elitzur's theorem / singlet selection **[classical]**. This locates the Clay gap in the centre-neutral sector, which is the sector correction of section 0c, but it does not give the gap. The counter-example is 4D compact U(1), which has a Coulomb (nonconfining) phase with neutral states (Guth 1980, Phys. Rev. D 21, 2291) and a massless photon (Froehlich and Spencer 1982, Commun. Math. Phys. 83, 411) **[classical]**. The real SU(N) difference is that there is no single neutral gluon (the gluon transforms in the adjoint, which is nontrivial for `N ≥ 2`), so the lightest singlet needs at least two gluons. That the bound state is massive is exactly `NeutralGap`, and remains **[open]**.

**Mirrored +i/−i pairs.** The reading identifies these with instanton–anti-instanton pairs: topological charge ±1, weighted in the θ-vacuum by `e^{+iθ}` and `e^{−iθ}`. They are pure gauge-field energy, contain no quarks, appear in pairs, and cancel. The classical precedent is three-dimensional compact U(1), where tunneling events (monopole-instantons) give the photon a mass and confine charges (Polyakov 1977, Nucl. Phys. B 120, 429; proved on the lattice for all couplings by Goepfert and Mack 1982, Commun. Math. Phys. 82, 545) **[classical]**. In four-dimensional Yang-Mills it is not established that a gas of these pairs keeps the neutral sector massive **[open]**. On virtual quarks: the reading applies only to fields the theory already contains. Pure Yang-Mills has no quark field, and lattice simulations of pure SU(3) show no string breaking (the flux tube keeps an area law at every distance measured; string breaking appears once dynamical quarks are put in). That restriction is the same check as in section 0c.1 and Q13.

**Reflection (no quadrant 3 without quadrant 1; the pair gives the real).** This is reflection positivity. Pairing a configuration with its mirror image yields a real, non-negative number, and that is how the theory gets its Hilbert space and its transfer matrix. The Lean facts already used are `osc_step` and `neutral_decay` in `NeutralRP.lean` (v9.41). The exact SU(2) illustration is the Wilson loop: its eigenvalues are `e^{+iφ}` and `e^{−iφ}`, so its trace is `2 cos φ`, which is real **[classical]**. Reflection positivity guarantees that the real, physical side exists and is consistent. It does not give the spectral spacing: the transfer matrix's second eigenvalue has to stay strictly below the first, uniformly as the lattice is refined, and that is `NeutralGap` again. v9.41 already records that a positive spectrum alone allows a zero gap.

**Tick.** D6 I.6 ("The quantum of assertion and the tick", `/workspace/repos/d6full/docs/paper/D6/draft/01-part-I-dmp.md`) says the tick frequency is "given … at G0". It gives no value, and never mentions `1/c`. `1/c` is not dimensionless: it is seconds per metre (an inverse speed). If one sets `c = 1`, then `1/c = 1`, which is dimensionless but carries no scale, and a mass cannot be built from `c` and `ħ` alone. A fixed tick, taken as a G0 starting condition, means a fixed lattice spacing that never shrinks. That removes the continuum limit, which is half of what makes the Clay problem hard, but it does not close the gap. The remaining question is then `TickGap`: 4D SU(N) on a fixed lattice has a neutral gap at every coupling, uniformly in volume **[open]**. This is proved only in the strong-coupling / Doeblin region (D6 I.6, `contracts_of_doeblin`); beyond that threshold the per-tick rate no longer controls the sum over neighbours (`column_fails`, v9.40). D6 I.6 itself states the limit plainly: the quantum does not give "control of the sum over many neighbours, nor survival of the rate as the tick shrinks. That is exactly what is open in Yang-Mills." The definition question — what sets the "fixed physical size" of O1's box — folds into O1's quantifier as a **[reading]**, not as a new open step (section 0d.1). The energy floor `h/T`, reading D6's measurement rule (resolution floor `1/T`, with `T` the time extent of the box) as a smallest energy step, restates `NeutralGap`: a massless mode can sit at that floor, and as `T → ∞` one has `h/T → 0`; `NeutralGap` says the neutral sector never uses those ever-smaller quanta, and stays above a fixed `m` however long the box runs. Why it does not use them remains open.

**The π-halving chain.** π measures the turn; ħ converts action into turning (`e^{iS/ħ}`: one full turn of phase costs action `h`, one radian costs ħ). They are not competing for the same slot. In Draft 6's sector map the exact identities, all **[Lean]** in `/workspace/pi-chain/PiChain.lean` (twelve theorems; axioms `[propext, Classical.choice, Quot.sound]`, with `q3_is_q1_flipped` on `propext` alone; file not in the Lean project), are:

* π (flip): `e^{iπ} = −1` (Euler's identity). This is `q3_is_q1_flipped` in sector-map form: quadrant 3 is quadrant 1 multiplied by `e^{iπ}`.
* π/2 (`r`): `r = e^{iπ/2} = i`, the quarter turn.
* π/4: `e^{iπ/4} = (1+i)/√2` has equal real and imaginary parts, and squares to `i`.
* π/8: `tan(π/8) = √2 − 1`, the Kramers–Wannier self-dual point (already `V9YM.Angle.tan_pi_div_eight`, v9.38), where `column_fails` stops the per-tick method (v9.40).

The chain π, π/2, π/4, π/8 (flip, `r`, real equals imaginary, strong equals weak) is the first author's **[reading]** of where π fits. ħ is per radian (`h` per full turn), not any of these fractions: an eighth of a turn is π/4, an eighth of π is π/8, and neither is a radian. A whole number of one-radian steps never closes a whole number of turns (`nat_ne_two_pi_mul_int`, from `irrational_pi`). The file's header, and this paper, say plainly that none of this bears on the gap: the self-dual point is where the per-tick method stops, not where the gap is proved.

## 1. The starting point (D6, as built)

D6 has three Lean forms of O1 for Yang-Mills, not one:

1. `FineOneBox` (III.5.9): one box of the SU(2) Wilson measure, influence bounds under every boundary condition, uniform in
   level and volume. It feeds `yang_mills_assembly_onebox`.
2. `YMOneBox Fe μ` (`Unified/YangMills.lean`): the D6 card's slot, for an *abstract* cost function `Fe` on outsides.
3. The sector form `μ ‖Z_e‖ ≤ Z_0` of `Unified/ElectricSUNPress.lean`, with the named kernel hypothesis `HandoverSide`
   (X.57): for every cutoff, nontrivial sector and end-face outside, `‖Z_e‖ ≤ (√2 − 1) Z_0` at the hand-over slab. D6 proves
   `HandoverSide` gives the sector form at `3 L_h` for `μ ≤ 14` (`O1_slab_of_handover`) and, with a seam, `μ ≤ 7`
   (`O1_box_of_handover_seam`).

D6 Part X states that the card's slot (2) is related to (1) "only in prose", and (2) is likewise not linked in Lean to (3):
the card takes `Fe` as free input.

## 2. The bridge: (3) gives (2) (claims v9.5 to v9.10)

Define the electric ratio of a kernel at an outside `ω = (i, e, x, y)` as `‖Z_e(x, y)‖ / Z_0(x, y)`. A certificate is
exactly a uniform ratio bound (v9.5). Pressing three hand-over slabs (D6 `twistCertN_kpow`) gives ratio `≤ (√2 − 1)^3`
everywhere (v9.6). Build the card input whose box weights are these ratios and whose cost is `3 log(1 + √2)`; the weight
condition `w ≤ e^{−Fe}` is v9.6, and `YMOneBox` holds because `(1 + √2)^3 = 7 + 5√2 > 14` (v9.7). The card's proved
structure then gives decay and summability for the physical ratios (v9.8). In the box with a seam, the same with ratio
`≤ 1/7.45` (`threeBox(√2 − 1, 1/25) ≤ 0.1342`) and `d ≤ 7` (v9.9).

The v9 card (v9.10) packages this in the D6 form layer: input = kernels, open step = `OpenStep "HandoverSide" …`,
conclusion = v9.8. Its dependency map (`hypsOn`) shows the conclusion rests on `HandoverSide` alone (slab) or on
`HandoverSide` + `SeamDefect` (box), and on nothing else.

## 3. The two named hypotheses (claims v9.1 to v9.4, v9.13)

`HandoverSide` is exactly "`HandoverSideRunning` for every running set" (v9.2), so the running form is a genuine weakening
only once the running set is fixed by the measure; on the empty set it says nothing (v9.3). Where it pays is the remnant
bound `RemnantMass` (D6 `O1_slab_running`, `O1_box_running`), which charges the non-running faces. The converse of D6's
`handoverSideRunning_of_handoverSide` fails (v9.13).

## 4. A finite model (claims v9.11 to v9.13)

The ordered kernel `K_t x y = 1 + t·[y = x]` on `ZMod N` is a uniform part plus an order weight `t` on the unmoved pair.
Its charged sector is `‖Z_e‖ = t/N` and its neutral sector `1 + t/N`. `HandoverSide` holds exactly when `t ≤ N/√2` for
every cutoff (v9.12). So the hypothesis is satisfiable, not vacuous, and fails once order grows: the toy shows the shape of
the frozen-face obstruction D6 describes (X.57b), not the Wilson measure.

## 5. Status: what closed, what the open step now is, the next target

**Closed [Lean].** v9.1 to v9.15, v9.19, v9.20, v9.22, v9.23, v9.25 to v9.37 (the implications; the named shell hypotheses stay open): the relation between the two named hypotheses is complete; the card's slot no longer
floats: it is derived from `HandoverSide` for the physical ratios; a finite model has an exact threshold; the dependency
map and the reduced DAG are published.

**The open step, rev. 7.** After the sector correction (section 0c) the open step for the Clay quantity is the singlet-sector condition:

  `NeutralGap`: for the Wilson box law, uniformly in cutoff and volume, the centre-neutral sector has a spectral gap above the vacuum (equivalently, connected
  correlations of centre-neutral observables decay at a uniform positive rate; a sufficient form is a neutral Dobrushin coefficient `≤ 1 − ε` for the neutral slab kernel, whose
  implication to geometric decay is `NeutralRP.lean:73, 83`)  **[open]**. Prose statement; no Lean definition for the Wilson measure yet.

`HandoverSide` below is the **flux-side piece**: it gives the card's conclusion (decay of the flux-side path sum), and section 0c shows it is not sufficient for `NeutralGap` (a
two-layer toy with a floored flux gap and a vanishing singlet gap; a Wilson-`Z₂` local-influence comparison that fails across its window). It stays on the page because it is proved to
imply what it implies and is a necessary-looking ingredient for a Wilson-box argument, not because it closes the gap. Whether it is *necessary* for `NeutralGap` is not claimed.

**O1, after the sector correction (rev. 8).** Draft 6's O1 (III.5.6; Lean form `FineOneBox`, III.5.9) is built on the electric flux cost `F_e`, so it is likewise flux side. Section 0d.1 records the scope: O1 sharpens the flux piece (one box of fixed physical size, excess act kept), and `NeutralGap` stays the open step on top. A starting-validity check of O1 is in progress at `/workspace/o1-start/`; no results are claimed. The first author's readings (section 0d.2) are marked **[reading]** and do not close the gap.

**The flux-side step, stated precisely.** For the SU(2) Wilson measure (`N = 2`), with `Kh i` the temporal-gauge transfer
kernel of the hand-over slab of fixed physical thickness `L_h` at cutoff `i` (end faces finite after a gauge/centre
reduction, centre acting on the far face), for every cutoff `i`, every nontrivial sector `e` and every pair of end faces
`(x, y)`:

  `‖Z_e^{(i)}(x, y)‖ ≤ (√2 − 1) · Z_0^{(i)}(x, y)`  (`HandoverSide 2 Kh`)  **[open]**

(or, in the box geometry, the same for three box layers together with seam cost `δ ≤ 1/25` per join; or the running
version with remnant `ε ≤ 1/50` and seam `δ ≤ 1/50`, D6 `O1_box_running`). Given it, the v9 card's conclusion follows in
Lean. Between that conclusion and `FineOneBox` stand only the shell influences of the actual Wilson box law (section 5b);
beyond `FineOneBox`, D6's O2 to O4 (line of constant physics and non-triviality, the continuum
field theory, other groups), all **[open]**. The finite end-face reduction of the SU(2) slab (compact group configurations
to a `Fintype` face space) is also not formalised: the D6 kernel statements are for finite face spaces.

## 5a. From the chain form to `FineOneBox` (claims v9.19 to v9.30)

**Why `HandoverSide` alone cannot conclude `FineOneBox`.** `FineOneBox T` is about the block specification of the
lifted SU(2) Wilson measure of the tuning `T`. `HandoverSide N Kh` is about an arbitrary family of finite kernels `Kh`;
nothing ties `Kh` to `T`. So every theorem with conclusion `FineOneBox T` must take an identification as input. v9 names
it as exactly what D6's path-counting prose (III.5.4, III.5.9) assumes: the influence numbers `κ` of the Wilson box are
bounded by the path tail of the slab ratios, `κ(u) ≤ Σ_{v∈Λ₀} (dρ)^{d(u,v)}/(1 − dρ)` for every uniform bound `ρ` on the
ratios (`InfluenceByPaths`, v9.21).

**What is proved.** The combinatorial half is a theorem: domination plus the numeric path sum gives D6's `OneBoxSum`
(v9.20), and `HandoverSide` supplies `ρ = (√2 − 1)^3` (v9.22). On a chain of boxes this closes outright: shells have two
positions, and the one-box sum is `≤ 2θ/((1 − θ)(1 − ρ)) ≤ 0.30 < 1/2`, `θ = ρ e^{1/2}` (v9.23). On `Z^4` with the
non-backtracking count `d = 7`, `fineOneBox_of_paths` (v9.26) concludes D6's `FineOneBox T` itself, with `hypsOn` =
`HandoverSide`, `FineStructureByPaths`, `GridPathSum`.

**The grid lemma, as proved.** `GridPathSum 7 D₀ nmax λ γ`: for every coarse volume `j` there is
`Λ₀ ⊆ (ZMod (coarseSide j))^4` with `1 ≤ |Λ₀| ≤ n_max`, `max_{u,u'∈Λ₀} siteDist(u, u') ≤ D₀` and

  `Σ_{u∉Λ₀} (Σ_{v∈Λ₀} (7ρ₀)^{siteDist(u,v)} / (1 − 7ρ₀)) · e^{λ·boxReach(Λ₀, u)} ≤ γ |Λ₀|`,  `ρ₀ = (√2 − 1)^3`, `γ < 1`.

A one-site box fails it (v9.27): at the hand-over rate `7ρ₀ ≈ 0.50` the path entropy of the first shell alone beats the
box. A cube works. Lean proves (v9.29)

  `gridPathSum_closed : GridPathSum 7 ((10^8 − 1 : ℕ) : ℝ) (10^8)^4 (1 / 10^8) (1/2)`  **[Lean]**

with `Λ₀ = {0, …, L−1}^4`, `L = 10^8`, when `coarseSide j ≥ L`, and `Λ₀ = ` the whole torus otherwise (outside empty,
`|Λ₀| = M^4 ≤ L^4`, diameter `≤ M − 1 ≤ L − 1`). The argument (v9.28), on `(ZMod M)^4` with the cyclic sup distance:

1. *Depth.* For `u` outside the cube and `v` in it, some coordinate `i` has `u_i ∉ {0, …, L−1}`, and then
   `cyc(u_i − v_i) ≥ min(L − v_i, v_i + 1) =: depth(v_i)`, both ways round the circle. This is where the torus enters, and
   it needs only `M ≥ L`: wrap-around can only shorten a distance to the nearer cube face, never below the depth
   (`depth_le`). No condition on `coarseSide j` is needed beyond the case split.
2. *Reach.* `boxReach(Λ₀, u) ≤ siteDist(u, v) + L − 1` for every `v` in the cube (triangle inequality, `boxReach_cube_le`).
3. *Product trick.* With `x = 7ρ₀`, `x^d e^{λd} ≤ t^{8d} ≤ s^{depth(v_i)} · ∏_k t^{cyc(u_k − v_k)}`, `s = t^4`, `d = siteDist(u,v)`.
   Summing `u` over the whole torus factorises: `Σ_a t^{cyc a} ≤ (1+t)/(1−t)` per coordinate (`sum_cyc_le`), and
   `Σ_{v∈cube} Σ_i s^{depth(v_i)} ≤ 4L³ · 2s/(1−s)` (`sum_depth_le`, `sum_cube_depth`).
4. *Numbers* (`hy_num`, `cube_pathSumBelow`). `t = 23/25` (so `(1+t)/(1−t) = 24`), `7ρ₀ ≤ 0.504` (from `ρ₀ ≤ 0.072`),
   `e^{10^{−8}} ≤ 1.01`, `0.504 · 1.01 ≤ (23/25)^8 ≈ 0.513`; `e^{λ(L−1)} ≤ e < 2.72`; total
   `≤ 2.72 · (1/0.496) · 4L³ · 5.06 · 24⁴ ≈ 3.7·10^7 L³ ≤ L⁴/2` at `L = 10^8`.

The constants are crude; `L = 10^8` (and so `n_max = 10^32`, `D₀ = 10^8 − 1`) is what the checked inequality gives, not an
optimum. The infinite-volume numerics (`numerics/grid_cube.py`, `L ≈ 1.3·10^5`) remain an estimate **[numerical]**; no
claim is made for that size. A sharper reach estimate (e.g. charging `boxReach` to the depth rather than adding `L − 1`)
would lower `L`, but is not needed for `FineOneBox`, which only asks for some finite `D₀`, `n_max`.

**The open inputs of `FineOneBox` after rev. 3** were `HandoverSide` and `FineStructureByPaths` (v9.30). Section 5b
splits the second.

## 5b. The parts of `FineStructureByPaths` (claims v9.31 to v9.37)

`FineStructureByPaths` asks, for every admissible box, (i) cells of physical size `L₁`, (ii) a block specification of the
lifted Wilson measure whose blocks are the box translates, (iii) its gauge covariance, (iv) influence bounds
`IsInfluenceBoundOn` with numbers `κ`, and (v) the path domination `κ(u) ≤ Σ_{v∈Λ₀} (7ρ)^{d(u,v)}/(1 − 7ρ)`.

* (i) is a theorem: the block map `⌊x/ℓ_k⌋` has `CellGeometry` with `c₀ = c₁ = 1` (v9.31). D6 never constructs a cell map;
  it only assumes one.
* (ii) and (iii) are D6 theorems in a module the earlier rounds had not copied (`ProofPhase/OneBox2`: `wilsonBlockSpec`,
  the DLR box kernel `exp(β Σ_{p touching the box} Re tr U_p) × Haar` regrouped by cells, and
  `wilsonBoxSpec_covariant`) (v9.32). D6 also has `WilsonOneBox ⇒ FineOneBox`, which this round uses.
* (iv) splits by locality (v9.33). The box law reads the outside only through the plaquettes touching the box. With block
  cells a plaquette moves the coarse site by at most one step, so every coarse link at sup distance `≥ 2` from the box has
  influence exactly `0`. Only the **shell** (relative sites at distance `1`) can have nonzero influence.
* (v) off the shell is then trivial (`0 ≤` the tail). So `FineStructureByPaths` follows from its shell part
  `WilsonShellByPathsAll` (v9.34).

**One shell bound closes `FineOneBox`** (v9.35). Put a cube of side `L` in every volume that holds one (the whole torus
otherwise, where nothing is outside). Its shell has at most `(L+2)^4 − L^4 ≤ 80L^3` sites, the reach from a shell site
is `≤ L`, so with `λ = 1/L` the one-box sum is `≤ 2.72 · 80L^3 · C`, below `L^4/2` once `L ≥ 436 C`. The named
hypothesis:

  `WilsonShellBound T C L`: from some level on, in every volume with `coarseSide j ≥ L`, every coarse link in the shell of
  the cube has influence `≤ C` on the actual block-cell Wilson box law of the cube, on D6's gauge-admissible class.
  **[open]**

`fineOneBox_of_shellBound` (`hypsOn` = `WilsonShellBound` only) and `fineOneBox_of_shellBound_linear` (`C = L/436`)
**[Lean]**. Neither `HandoverSide` nor `GridPathSum` is used, and the reach estimate needs no sharpening: the shell route
never looks beyond distance `1`.

*How strong is it?* **[reading]** The trivial bound on the influence of one cell on the box is the number of block links,
`4L^4`; the hypothesis asks for `L/436`. For a massless field the influence of a boundary cell is its harmonic measure
summed over the box, which totals `|Λ₀|` over the shell (each interior site exits somewhere), so its shell average is about
`L/8`: the hypothesis asks for a factor of about 54 below the massless value, uniformly in the level. This matches D6's own
remark that a harmonic (photon-like) response forces `γ ≥ 1` (Saturation, section 5). It is a gap-type statement at the
cell scale, localised to the shell. It is not a weaker physics problem than `FineOneBox`, but a sharper statement of where
the physics sits.

**The path route** (v9.36). If the shell influences are dominated by the path tail of the slab ratios
(`WilsonShellByPaths T N Kh 7 L`, cubes only), `HandoverSide` bounds the tail over any box by `3 · 24^4`, which is a
shell bound with `C = 3 · 24^4`. So `HandoverSide` + `WilsonShellByPaths` with `L ≥ 433 963 008` gives `FineOneBox`
**[Lean]** (`hypsOn` = `HandoverSide`, `WilsonShellByPaths`).

**The 1D chain** (v9.37). The route the shell bound has to take is the standard one: influence through a chain of slabs
bounded by the product of their sector ratios. For the centre twist at `N = 2` this is a theorem. Between end faces
`(x, y)` the relative twist `k ∈ ZMod 2` has law `∝ K x (k +ᵥ y)`, and `‖Z_1‖/Z_0` is exactly its bias. So a change of end
faces moves `E f` by at most the ratio times `|f(0) − f(1)|`. Through `n + 1` hand-over slabs (`twistCertN_kpow`) it moves
it by at most `(√2 − 1)^{n+1}`. This is path domination in one dimension with `d = 1` and `ρ = √2 − 1` per slab
**[Lean]**. That the twist is what carries the gauge-invariant influence across a slab in temporal gauge is **[reading]**.
That the Wilson box influences on `Z^4` are dominated by sums over chains of such slabs (the Dobrushin / disagreement-path
step) is the open part.

**The open inputs of `FineOneBox`, after rev. 4.** Any one of the following (each implication is **[Lean]**; each named
input is **[open]**):

1. `WilsonShellBound T C L` with `0 ≤ C`, `1 ≤ L`, `436 C ≤ L` (`fineOneBox_of_shellBound`; `hypsOn` =
   `WilsonShellBound`);
2. `HandoverSide N Kh` + `WilsonShellByPaths T N Kh 7 L`, `L ≥ 433 963 008` (`fineOneBox_of_handoverSide_shellPaths`);
3. `HandoverSide N Kh` + `WilsonShellByPathsAll T N Kh 7 (10^8 − 1) (10^32)` (via `fineStructureByPaths_of_shell` and
   v9.30).

**Next concrete target (withdrawn as a next step in rev. 7, section 0c.2(b),(c): the per-slab Dobrushin-chain picture below does not close in `Z₂` across the `HandoverSide` window; kept for the record).** The shell influence of the actual box law: a Dobrushin-type estimate of how one boundary cell
moves the gauge-invariant box law, via disagreement chains of slabs, each charged its sector ratio (v9.37 is the
one-chain case). And `HandoverSide` for the SU(2) hand-over slab (v9.17).

## 5c. Cross-check against the earlier glueball / Standard Model estimates ([reading] and [numerics]; no Lean claim)

**[reading] What the earlier estimates are and what they can show.** The glueball and hadron estimates are in `gravity` (`docs/findings.md` MG6; `docs/mass-gap/README.md` sections 3.1a, 3.1b, 6; `docs/guid-v7/guid-v7.tex` hadron section). They are of two kinds. (a) The DMP loop rules for the glueball (2.51 and 5.01 in units of sqrt(sigma)) do not match the SU(2) lattice value 3.74(12) (Teper, hep-th/9812187, Table 1); they also take the mass gap as a postulate, so they cannot be evidence for it. (b) The own quenched lattice Monte Carlo reproduces published values within its errors (SU(3) 0++ 3.34(23) against 3.405(21) in Athenodorou-Teper, arXiv:2007.06422, eq. in section 5.1). That is a lattice computation at finite beta. It supports "a gap exists and scales"; it does not derive a continuum gap and is not independent evidence for `WilsonShellBound`. The 2++/0++ ratio is not computed in the earlier work. Published: 1.42(6) SU(3) and 1.46(9) SU(2) (Teper, Table 4), about 1.40 from Chen et al. (hep-lat/0510074). Physical units: 3.405 x 485(6) MeV is about 1.65 GeV (AT2020, section 5.2, r0 = 0.472(5) fm).

**[numerics] A cheap influence measurement (not a proof).** `numerics/shell_influence.py`, `run_shell_influence.sh`, `analyse_shell_influence.py`; output `numerics/shell_influence_results.json`, raw runs in `numerics/shell_runs/`. Open 4D box of side ell, boundary links frozen, SU(2) at beta = 2.3 (Kennedy-Pendleton heat bath plus overrelaxation; compact U(1) at beta = 2.0 as a massless control). Two runs differ by one boundary link (centre flip for SU(2), shift by pi for U(1)). The shift of the mean plaquette is binned by distance d. Since one link changes one plaquette-sum term by at most 12, the sum of |shift| over plaquettes divided by 12 is a lower bound for the influence constant of that observable only.

| ell | d=0 (3 plaq.) | d=1 (240 plaq.) | d>=2 | summed |shift|, 2-sigma-significant parts | S/12 |
|---|---|---|---|---|---|
| 4 | -0.307(3) | -0.0037(4) | consistent with 0 at 3e-4 | 1.80 | 0.150 |
| 6 | -0.281(2) | -0.0048(3) | consistent with 0 at 1.5e-4 | 1.99 | 0.166 |
| 8 | -0.275(2) | -0.0047(3) | consistent with 0 at 1e-4 | 1.96 | 0.163 |
| 10 | -0.273(2) | -0.0046(3) | consistent with 0 at 1e-4 | 2.73 | 0.227 |

What it shows: the response is the trivial local one (the plaquettes touching the flipped link and their neighbours); beyond d = 2 no shift is detected, at a level of about 1e-4 per plaquette. The significant part of the sum is flat in ell (about 1.8 to 2.0 for ell = 4 to 8; the ell = 10 value 2.7 comes from two 2-sigma bins at d = 5, 6 and is not clearly signal). If the influence constant stays near 0.2 as ell grows, then `436 * C <= L` holds from L of about 90 onward. That reading is conditional, uses only a lower bound on one observable, and says nothing about the supremum over observables that the Lean hypothesis uses.

What it does not show: the noise-aware upper figure (sum of |shift| + 2 error) grows with ell (2.7, 3.6, 6.6, 10.7), so the data does not exclude growth. The U(1) massless control does not show growth either (cos observable saturates at S/12 about 0.16; the sin observable, where a Coulomb tail would be visible, is at noise level, S_up 0.8 to 8.7). The instrument therefore does not separate massive from massless behaviour at these sizes and statistics. The earlier `boundary.py` runs (PREREG-BOUNDARY, c7b) found coupled-chain estimates that grow with ell and are vacuous for SU(2) beta = 2.3; those measure a different quantity (an upper estimate in a bi-invariant link metric). The two are not in conflict, and neither settles `WilsonShellBound`. Status: [open].

## 6. Notes on D6 (no copied D6 file is changed; these are notes only)

1. **Three Lean statements are called "O1".** (a) `FineOneBox T` (`OneBox/Fine.lean`, III.5.9): the Wilson block
   specification with influence bounds and `OneBoxSum`; the hypothesis of `yang_mills_assembly_onebox`. (b) `YMOneBox Fe μ`
   (`Unified/YangMills.lean`): the D6 card's slot, for an abstract cost `Fe`. (c) The sector form `μ‖Z_e‖ ≤ Z_0` of
   `Unified/ElectricSUNPress.lean`, which `HandoverSide` gives at `3 L_h`. D6 Part III says "In its Lean form O1 is
   `FineOneBox`" and Part X says the card's slot is related to `FineOneBox` "only in prose". As built in D6, no Lean
   theorem links any two of (a), (b), (c). After v9: (c) ⇒ (b) for the physical ratios (v9.7, v9.9); (c) ⇒ (a) given the
   identification v9.24 and the grid lemma v9.25 (v9.26); v9.25 is now proved (v9.29), so (c) ⇒ (a) given v9.24 alone (v9.30), and v9.24 reduces to its shell part (v9.34). Also, (a) follows from one shell bound without (c) (v9.35). Suggested reading: call (a) "O1", (b) "O1, chain form", (c) "O1,
   sector form".
2. **Two `kpow` conventions, off by one.** `ProofPhase.Unified.kpow K n = kchain (fun _ => K) n` with
   `Unified/JoinLossSlab.lean`'s `kchain` (`0 ↦ T 0`), so it is `n + 1` copies of `K`: "three slabs" in
   `O1_slab_of_handover` is `kpow (Kh i) 2`. `ProofPhase.Mixing.kpow K n` uses `Mixing/Chain.lean`'s `kchain`
   (`0 ↦ idK`), so it is `n` copies. Same names in two namespaces; a reader who opens the wrong one counts one slab off.
   v9 uses only `Unified.kpow` and states the count where it is used (`slabRatio`: `3 L_h`).
3. **Registry, not syntax.** `HandoverSide` is a transparent `def`; a theorem that states it unfolded (e.g. a bare
   `twistCertN … (√2 − 1)` hypothesis) is not caught by a name-based check. `hypsOn` is a map of *named* hypotheses only.

4. **Context: the formal-conjectures Yang-Mills statement, PR #7636.** Our fidelity review of the Yang-Mills statement in PR #7636 (`google-deepmind/formal-conjectures`,
   open and unmerged at upstream main `07633450`, 2026-12-07 03:06 CET, per `/workspace/ym-canonical/REPORT.md`) found two places where the structure asks for more than real Yang-Mills can satisfy:
   (A) the field `anomalous_tr_F_sq : anomalous_exponent tr_F_sq = 0` fixes the `Tr F²` short-distance exponent at `0`, whereas in 4D non-abelian gauge theory it is nonzero (`γ₀ = −2β₀`; Bochicchio-Pallante,
   JHEP 08 (2024) 145, as recorded in the review notes; **[reading]**, sources not re-read for this paper); (B) the quantum stress tensor is forced traceless for every model, contradicting the trace anomaly. (B) is
   **[Lean]**: `stress_energy_traceless` (`/workspace/ym-canonical/prcheck/Traceless.lean:31`) and `smeared_stress_traceless` (`:56`), no `sorry`, axioms `[propext, Classical.choice, Quot.sound]` (re-run 2026-12-07
   against the `fc` checkout, Lean `v4.33.1`). The review was posted as a public comment on the PR on 2026-12-07 (https://github.com/google-deepmind/formal-conjectures/pull/7636#issuecomment-7471785213); the fuller review notes (`ROUND2_REPORT.md`) are internal. Cited as context only: it concerns how
   the Clay statement is formalised, not the results of this paper.

## 7. Reproduce

`./check.sh` in `guid-v9/yang-mills`: `lake build` (9086 jobs; the copied D6 modules, now including `ProofPhase/OneBox2/{Lift,Wilson,Concrete}`, byte-identical to the source; 12 new v9 modules; 85 declarations in `depmap.log`), `depmap.log`, the DAG export
and both reductions (`dag/`). Sources copied from `StevenHrovat/gravity` at `d0593d0` (`docs/mass-gap/formal`), unchanged,
Apache 2.0.

## 8. Axiom check, re-run 2026-12-06 (rev. 5)

Fresh `#print axioms` (file `/workspace/ym-axcheck/AxCheck.lean`, run with `lake env lean` against the existing build, `nice 19`,
OOM score raised so the kernel would have killed this process first; the concurrent `rh-v9-build` build was not touched):

| Declaration | Axioms |
|---|---|
| `V9YM.card`, `V9YM.card_holds` | `[propext, Classical.choice, Quot.sound]` |
| `V9YM.card_open_of_handoverSide`, `V9YM.card_concl_of_handoverSide`, `V9YM.slabRatio_le` | same |
| `ProofPhase.Unified.ledger`, `decay`, `summable_of_gap`, `pays_of_submul` | same |
| `Positivity.wilson_rp_SU2` | same |
| `ProofPhase.Flip.su2_gap_of_doubling_defect` (not used by v9) | same |

`restsOn` is empty for all 85 declarations of `depmap.log` (built 2026-12-05 22:40 CET, after the last change to any `V9YM/*.lean`: newest source mtime
22:39, `V9YM.olean` 22:40); the `check.sh` grep finds no `sorry`, `axiom` or `native_decide` in `V9YM`, `ProofPhase`, `AreaLaw`, `Attempts`, `Positivity`,
`Influence`, `OneScale`. The "standard axioms only" statement is about the *Lean proofs*: it does not touch the open hypotheses, which appear as
hypotheses (`hypsOn`), not as axioms. Lean/Mathlib `v4.34.0` (`lean-toolchain`).

## 8a. Axiom check of the rev. 7 files (2026-12-07)

Targeted `lake env lean` runs (`yang-mills` toolchain `v4.34.0`; for `Traceless.lean` the `fc` checkout, `v4.33.1`), `nice 19`, `oom_score_adj = 1000`, free RAM checked first, the concurrent
`rh-v9-build` not touched; no errors or warnings; outputs in `/workspace/ym-axcheck/r7/*.out`:

| File | Declarations | Axioms |
|---|---|---|
| `/workspace/ym-endface/WilsonLocal.lean` | `linkInf_one`, `half_tanh_two_eq`, `half_tanh_two_le_tanh`, `sqrt2_sub_one_le`, `area_break`, `selfdual_inf`, `column_fails` | `[propext, Classical.choice, Quot.sound]` each |
| `/workspace/ym-endface/NeutralRP.lean` | `osc_step`, `osc_iter`, `neutral_decay`, `logconvex`, `ratio_mono`, `const_corr` | same |
| `/workspace/ym-canonical/prcheck/Traceless.lean` | `stress_energy_traceless`, `smeared_stress_traceless` | same |

`grep` finds no `sorry` in `/workspace/ym-endface/*.lean`. These files are standalone (Mathlib only, except `Traceless.lean`), not in the project's `lakefile.toml`, and not in `depmap.log` or the DAG.

## 9. Running list of questions not resolved (for the review)

Answered along the way (not open): (i) there is no declaration `sun_handover`; the proved hand-over lemma is `su2_handover`, a bound on the *max* of twist
and electric cost (section 0a). (ii) The act-doubling floor is not in the v9 chain. (iii) Positivity is not in the v9 chain (DAG check). (iv) The
trivial side of `HandoverSide` (`ratio ≤ 1`) is elementary; the content is the constant `√2 − 1`.

Open, to attack together:

* **Q0 (rev. 7). `NeutralGap`, the singlet-sector condition: the open step.** A formulation for the Wilson measure that is stateable in Lean, then a proof. Candidates: the gauge-invariant influence bound `WilsonShellBound` (`Shell.lean:116`), or a neutral Dobrushin coefficient (`NeutralRP.lean:73`). By section 0c it is not a consequence of the flux side plus positivity, and (c) says a weak-coupling Dobrushin argument covers only `t < 0.084`. No route known.
* **Q1. `HandoverSide` itself (v9.17), the flux-side piece (rev. 7: no longer the whole open step).** For the actual SU(2) Wilson slab, uniformly in the cutoff. I have no route to it;
  uniformly in the cutoff it is confinement's onset (D6's own wording). Needs a new idea, not more bookkeeping.
* **Q2. The finite end-face reduction.** Compact-group end-face configurations to a `Fintype` face space with a centre action: needed even to *state*
  `HandoverSide` for the real Wilson slab. Not formalised. This one is a tractable formalisation task, unlike Q1.
* **Q3. `WilsonShellBound T (L/436) L` (section 5b).** The shell influence on the actual block-cell Wilson box law. The numerics (5c) show a local response
  but cannot separate massive from massless behaviour at these sizes; the bound asks for a factor about 54 below the massless value, uniformly in level.
* **Q4. The identification of the chain form with the Wilson influences** (`InfluenceByPaths`, v9.21; the twist as carrier of gauge-invariant influence, v9.37 **[reading]**).
  Disagreement-path (Dobrushin-type) step on `Z^4`.
* **Q5. Can the proved reflection positivity be wired in at all?** Partly answered (rev. 7): in the abstract, a positive spectrum gives log-convex correlators and so only an upper bound on the gap, never a lower bound, and allows a zero gap (`NeutralRP.lean:94, 111, 119`, **[Lean]**). So positivity cannot supply `NeutralGap` or `√2 − 1` by itself. Still open: whether the reflected Gram form of `wilson_rp_gram_SU2` on the slab's end faces gives any quantitative control on `‖Z_e‖/Z_0` beyond the trivial `≤ 1`.
* **Q6. Is v9.16's `d = 7` the right continuation count for the card?** The counting is classical; that the card's `d` is the non-backtracking count of `Z^4`
  is a **[reading]**.
* **Q7. GG naming.** Confirm that "GG" in the user's definition is the expected-outside structure of `Bridge.lean:132` (section 0a, **[reading]**).
* **Q8. O2 to O4** (line of constant physics and non-triviality, continuum field theory, other groups): all open, out of scope for this card.
* **Q9. Is the SU(2) slab's twist angle `θ(L)` monotone in thickness, and does it cross `π/8` at a fixed physical `L_h` uniformly in
  the cutoff?** The angle form of Q1 (section 0b). Scoped, not attacked: needs (i) box-level to pointwise-outside, (ii) a uniform
  decrement of the twist step-scaling (`reach_of_noFixedPoint`, `Attempts/R3/MonotoneCrossing.lean:76`), (iii) lattice-artefact
  control on the line of constant physics.
* **Q10 (rev. 7). What extra structure rules the two-layer toy out for real Yang-Mills?** The toy has a floored flux gap, a positive transfer matrix, a simple vacuum and a vanishing singlet gap. Which genuine property of the Wilson measure (locality of the action, asymptotic freedom, a single gauge layer, the coupling between flux and neutral sectors being tied to the flux gap) is violated by the toy? Without an answer, the toy shows only that those properties are what the proof must use.
* **Q11 (rev. 7). The window `0.084 < t ≤ 0.414` in the 4D SU(2) Wilson box.** The Lean/elementary facts are for `Z₂` single links. Is there a box-scale influence statement for SU(2) in this window that is neither the weak-coupling Dobrushin regime nor the (open) flux-side `HandoverSide`? `Z₂`, `d = 3` versus `d = 4` thresholds (`0.084`, `0.056`) should be reconciled with the physical `d` before any claim.
* **Q12 (rev. 7). Is `t^A` the right slab ratio for the comparison in 0c.2(b)?** Taken from 2D `Z₂` brute force (`ym-c-exploration`), not re-run; the 4D SU(2) analogue is not computed.
* **Q13 (rev. 7). Dynamical matter.** The physical breaking of the centre (string breaking, perimeter law) is outside the pure-Yang-Mills statement; whether the flux-side floor has a role once matter is present is a physics question, not a Clay one, and is not attacked here.
* **Q14 (rev. 8). `TickGap`.** Does 4D SU(N) on a fixed lattice have a neutral gap at every coupling, uniformly in volume? This is the DMP-tick form of the open step (section 0d.2): a fixed tick removes the continuum limit but leaves the weak-coupling, infinite-volume question. Proved only in the strong-coupling / Doeblin region; D6 I.6 already names survival of the rate as the tick shrinks as what is open in Yang-Mills. Not attacked here.
* **Q15 (rev. 8). Instanton–anti-instanton pairs in 4D Yang-Mills.** In 3D compact U(1), tunneling events give the gap (Polyakov 1977; Goepfert and Mack 1982, section 0d.2). Does a gas of topological charge ±1 pairs keep the 4D neutral sector massive? Not established, and not attacked here.
* **Q16 (rev. 8). Starting-validity of O1.** Is O1's box well-posed (non-vacuous), and does the statement hold in the strong-coupling / Doeblin region? In progress at `/workspace/o1-start/`; no results claimed. A positive answer would not prove O1 in general and would not reach `NeutralGap`.
