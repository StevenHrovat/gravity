# Yang–Mills, the NoFixedPoint step: round 5 (2026-12-10)

Proof-approach group: Moin, with Claude Opus 5.5 and Gemini 4 Neon as advisors. Time-boxed attack on boundary candidate 1
of the consolidation paper (`docs/consolidation-2026-12/`, item L2). Tags: [Lean] = checked by Lean, axioms listed;
[certified] = interval arithmetic with outward rounding (mpmath.iv); [numerics] = floating point; [classical] = known, not re-derived.

## 1. The exact statements and where they stand

| Name | File | Status |
|---|---|---|
| `NoFixedPoint τ a b := ∀ θ ∈ Icc a b, θ < τ θ` | `V9YM/NoFixedPoint.lean` | named hypothesis, **open** for SU(2) in 4D |
| `chain` (NoFixedPoint + continuity + artefacts ≤ δ/2 + start ≥ a ⇒ crossing π/8 within N doublings at every cutoff, with the inputs of the hand-over card) | `V9YM/NoFixedPoint.lean` | [Lean] |
| `handoverSide_of_twistAngle` ⇒ `HandoverSide 2` | `V9YM/Angle.lean` | [Lean] (existing) |
| `fineOneBox_of_handoverSide_identification` (needs `CentreSym`, `FineStructureByPaths`) ⇒ `FineOneBox` (= D6's O1) | `V9YM/GridSum.lean` | [Lean] (existing); `FineStructureByPaths` is a named open hypothesis |
| **new** `handoverSide_of_noFixedPoint`, `fineOneBox_of_noFixedPoint`: the whole chain NoFixedPoint ⇒ HandoverSide 2 ⇒ FineOneBox | `V9YM/NoFixedPointFeed.lean` | [Lean], **compiled for the first time** (the wiring was an uncompiled `.txt` because the V9YM oleans were lost) |
| **new** `FixedPointReduction` (below) | `V9YM/FixedPointReduction.lean` | [Lean] |

The bypass is now wired to `FineOneBox` too, with no `NoFixedPoint` (`V9YM/BypassFeed.lean`, [Lean], axioms `[propext, Classical.choice, Quot.sound]`,
log `round5/axioms-bypass.log`): `handoverSide_of_continuum` (continuum angle `F J > π/8 + η` and `|arctan (c i J) − F J| ≤ η` at one doubling `J`, every
cutoff, plus the pointwise ratio `c i J` of the slab kernel ⇒ `HandoverSide 2`); `fineOneBox_of_continuum` (the same, plus `CentreSym` of the slabs and
`FineStructureByPaths` for the slabs at `J` ⇒ `FineOneBox`); `fineOneBox_of_confinement` (the continuum angle tends to a limit above `π/8 + η`, artefacts
`≤ η` at every doubling ⇒ `FineOneBox`). In the confinement form `CentreSym` and `FineStructureByPaths` are assumed at **every** doubling `J`, because the
crossing doubling is produced by the argument; `FineOneBox T` itself does not depend on `J`. Earlier, `NoFixedPointFeed.lean` wired the NoFixedPoint route
(`fineOneBox_of_noFixedPoint`) and the crossing hypothesis to `HandoverSide 2` (`handoverSide_of_crossing`). All other inputs stay open: the continuum angle
above `π/8 + η`, the artefact bound, the pointwise ratio, `CentreSym`, `FineStructureByPaths`.

Build: the V9YM project (`lakefile.toml`, Lean v4.34.0, Mathlib v4.34.0) was rebuilt in full on the box (9,086 jobs, success),
then the three new modules. Axioms (`V9YM/AxiomsRound5.lean`, log `round5/axioms-round5.log`): every theorem listed there depends
on `[propext, Classical.choice, Quot.sound]` only. No `sorry`, no `axiom`.

**Still assumed (not derived from the Wilson action), NoFixedPoint route:** NoFixedPoint, continuity of τ,
the artefact bound uniformly in the cutoff, the perturbative start, `CentreSym`, `FineStructureByPaths`, and implicitly the
existence of a cutoff-independent step map (a continuum limit). On the single-scale bypass route of §2, continuity of τ and the
perturbative start are not used; its inputs are the continuum angle at one doubling `J` and the artefacts at `J`.

## 2. What NoFixedPoint really asks for [Lean, `V9YM/FixedPointReduction.lean`]

- `noFixedPoint_iff_rises`: if the continuum angle is `f` of physical size, `τ (f x) = f (2x)`, and every angle of the stretch is
  attained by `f` (`Icc a b ⊆ f '' S`, the hypothesis `hsurj`; needed for ⇐), then
  NoFixedPoint ⟺ `f x < f (2x)` wherever `f x ∈ [a,b]`. `noFixedPoint_of_strictMono`: strict monotonicity suffices (same hypothesis).
- `not_noFixedPoint_of_plateau`, `fixed_of_constant`: one doubling plateau (a scale-invariant point, as in critical 2D Ising) kills it.
- **Bypass.** `cross_of_continuum`: if the continuum angle at one doubling `J` exceeds `π/8 + η` and the artefacts at `J` are `≤ η`,
  every cutoff crosses at `J`; no NoFixedPoint needed. `cross_of_confinement`: the same from a continuum limit `lim > π/8 + η`
  (for the 't Hooft criterion `Z_tw/Z → 1`, `lim = π/4`; `room_at_confinement`). Conversely,
  `continuum_reaches_of_uniform_cross`: cutoff-uniform crossing within `N` plus convergence forces the continuum angle to reach
  `π/8` at some `J ≤ N`. `pi_div_eight_lt_arctan_iff`: angle `> π/8` ⟺ ratio `> √2 − 1`.
- `ising_ratio_lt`: the classical critical-Ising square-torus value `2^{1/4}/(2+2^{1/4})` [classical] is `< √2 − 1` (the comparison is [Lean]).

**Consequence.** NoFixedPoint is sufficient, not necessary. What the card needs is: one finite physical size at which the
*pointwise* twist ratio used by `chain` (infimum over boundary configurations) exceeds `√2 − 1`, with artefacts controlled
uniformly in the cutoff at that size. For the box-averaged ratio `Z_tw/Z` that is a quantitative form of 't Hooft's
vortex-free-energy confinement criterion; the pointwise version is stronger (both advisors, independently).

## 3. A working instance in a gauge theory: 2D SU(2), heat-kernel action [certified]

`t = g²·Area/8`; doubling the box is `t → 4t`. With the heat-kernel action, decimation is exact, so the twist ratios are exactly
cutoff independent (artefacts η = 0).
- Torus ratio `r(t) = Σ(−1)^{n−1}e^{−tn²} / Σe^{−tn²}`: strictly increasing on `[0.1, 1.0]` (derivative numerator > 0 on all
  900 cells; lower bound 0.0404); `r(0.1) = 0.21716 < √2−1`, `r(0.3) = 0.44644 > √2−1`. (`round5/certify2d.py`, `.log`)
- Pointwise annulus ratio at `U = V = 1`, `c(t) = K_t(−1)/K_t(1) = Σ(−1)^{n−1}n²e^{−tn²} / Σn²e^{−tn²}`: strictly increasing on
  `[0.3, 1.0]` (2,800 cells, lower bound 0.161); `c(0.3) = 0.00828`, `c(0.8) = 0.47316`.
- **Every boundary at once (only at t = 0.8)**: `Z(U,−V)/Z(U,V) ≥ min K_t / max K_t ≥ 0.4731638 > √2 − 1` for all boundary holonomies
  `U, V` (4,000 interval cells in the class angle; no heat-kernel monotonicity assumed). (`round5/certify_pointwise.py`, `.log`)
  The bound rests on the annulus-kernel identity stated in `certify_pointwise.py`: `Z(U,V) = ∫ dg K_t(U g V⁻¹ g⁻¹)` (character
  orthogonality), twisted `Z(U,−V) = ∫ dg K_t(−U g V⁻¹ g⁻¹)`, with all sums over `n ≥ 1`; hence
  `Z(U,−V)/Z(U,V) ≥ min_g K_t(g) / max_g K_t(g) = min_φ K_t(φ) / K_t(0)`. The identity is [classical], not Lean-checked.
- So in 2D the crossing input of the bypass holds: crossing at one finite size, pointwise, η = 0. The pointwise crossing comes
  later than the averaged one (t ≈ 0.75 vs ≈ 0.27 [numerics], a factor ≈ 1.7 in box side) but it comes. Float scan: `round5/scan2d.py`.
- The 2D annulus ratio is an analogue, not the 4D slab ratio that `chain` consumes. What 2D does **not** say: anything about 4D. 2D confinement is classical and has no transverse gluons; the 4D boundary is an
  extensive field, not one holonomy. This instance only shows that the crossing input of the bypass/`HandoverSide 2` holds for a
  genuine gauge theory, not the later identification `FineStructureByPaths` ⇒ `FineOneBox`.

## 4. The obstruction, stated precisely

The open step is not "no fixed point" but: **(4D, SU(2), Wilson action) at some fixed physical slab size, the infimum over boundary
configurations of the twist ratio exceeds √2 − 1, with lattice artefacts bounded uniformly in the cutoff.** For the averaged ratio this
is a quantitative vortex-free-energy confinement statement plus continuum-limit control; Tomboulis's claimed proof of confinement for
all couplings via the vortex free energy (arXiv:0707.2179) was disputed by Ito and Seiler (arXiv:0711.4930, arXiv:0803.3019), so no
accepted proof exists to lean on. Positivity plus centre symmetry cannot suffice on their own (critical 2D Ising has both and a fixed
point below π/8, `NOFIXEDPOINT.md` in `ym-endface/`; 4D U(1) has a rigorously non-confining phase, Guth, Phys. Rev. D 21 (1980) 2291).

## 5. Next step (both advisors agree on the target, differ on the framing)

4D SU(2) at strong coupling: a boundary-uniform lower bound on the pointwise slab twist ratio by cluster expansion (Osterwalder–Seiler,
Ann. Phys. 110 (1978) 440), giving a fixed-cutoff 4D pointwise crossing at strong coupling, not every hypothesis of the bypass (its
continuum angle and cutoff-uniform artefacts). It does not cross the weak-coupling wall.
Disagreement: Opus thinks the pointwise infimum over rough boundaries is a definitional issue to fix in `chain` (regulate the boundary
class); Neon thinks it is a genuine extensive-boundary wall that the strong-coupling theorem should test first.

## Files
- `V9YM/NoFixedPoint.lean` (moved unchanged from the box-only `ym-endface/`), `V9YM/NoFixedPointFeed.lean`, `V9YM/FixedPointReduction.lean`,
  `V9YM/AxiomsRound5.lean`, `V9YM/BypassFeed.lean`, `V9YM/AxiomsBypass.lean`; `V9YM.lean` imports them.
- `round5/`: this note, 2D scripts and logs, axiom log. `ym-endface/`: the box-only working folder of 2026-12-06/10 (EndFace, FluxCard,
  Ising contrast test, numerics), preserved as is; its `NoFixedPoint.lean` has the same declarations as `V9YM/NoFixedPoint.lean`; only the header comment and the trailing `#print axioms` lines differ.
- Council record: StevenHrovat/council, `2026-12-10-round5-ym-fixed-point.md`.
