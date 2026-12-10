# D6 claim 0.9, the complex (rotation) reading (2026-12-10, round 9)

Tags: **[Lean]** compiled in `ComplexRotation.lean` and `TickCount.lean` (Mathlib only; axioms `[propext, Classical.choice, Quot.sound]`, `axioms-complexrotation.log`, `axioms-tickcount.log`); **[paper]** what D6 says (quoted); **reading**; **open**.
`CLAIMS.md` is not edited. Nothing here concerns actual GRH zeros or Yang-Mills ratios.

## 1. What the paper itself says [paper] (quotes; `docs/paper/CLAIMS.md`, `docs/paper/draft/10-part-X-one-assumption.md`, `docs/paper/D6/draft/02-part-II-machine.md`, `docs/unified/GRH-TO-O1.md`)
**Row 0.9:** "GRH's transport bound and O1's decay bound, as conditions on a sequence of ticks of one per-tick distance, cannot both hold on the same sequence, and each holds without the other (a statement about the two bounds; no implication between the problems is proved either way)".

**The complex picture is already in the paper (II.0, claim 0.25):** "In ordinary terms the machine is multiplication by complex numbers. Each step multiplies the carried amplitude by one number c with |c| <= 1: its modulus is the gate factor (the ledger cost is its minus log), its phase the rotation. A run multiplies its steps, so moduli multiply and phases add." II.0c: "multipliers on the unit circle never change the mass". II.0g: "On the reals the unit circle is 1 and -1". So the rotation/phase picture is paper text **[paper]**. That the phase is what GRH transports is not: X.2 below defines GRH's transport as a magnitude bound. (reading: the real model is the degenerate case where the unit circle is `±1`.)

**[paper] But the paper's "transport" in X.2 is a magnitude, not a phase.** Table in X.2: "GRH, multiplicative transport | d_N <= D uniformly: every tick loses little (factor at least e^{-D})"; "O1 | d >= kappa > log mu for every outside: every box loses a lot (factor at most e^{-kappa})". "The two are the lower edge and the upper edge of one band of factors, e^{-D} <= f <= e^{-kappa}, with kappa > log mu **[reading]** (claim X.15)." (the tag is the paper's) That is two bounds on ONE magnitude, which is why they clash.
X.11: "Take one sequence of ticks whose encoders stay at least theta > 0 from the lossless point (O1 at each tick). Then the Szego product, the carried margin, falls below every m > 0. A uniform margin and O1 at every tick cannot both hold **[Lean]**". X.12: "Lossless ticks transport a margin and fail O1. Factors 2^{-n}/(2 mu) satisfy O1 and transport nothing". X.14: "no known object has both the zero measure's Verblunsky steps and the box's sector ratios as its ticks, and no known result supplies either edge of the band: it is two open statements in one geometry **[open]**".

**Rotation in the paper's GRH discussion:** X.47: "The tick is an act at a DB, rotating. The first author's reading: the multiplicative transport is the tick operator. A tick is an act at a boundary, and its rotation is the encoder's half-turn **[reading]**". `GRH-TO-O1.md`: "The Szego recursion does factor the margin into ticks, but they are isometries ... `Delta = infinity` ... no contraction [classical]"; "contraction is the wanted decay in Yang-Mills and the harmless collapse of the margin in GRH"; "The two points of view are one rotation apart: the half-turn swaps the Szego and electric pictures ... But a symmetry exchanges pictures. It does not turn an upper bound on one encoder into a lower bound on another". And: "A *uniform margin* (`inf lambda > 0`) is false [for zeta's zero measure] ... Szego-Kolmogorov-Krein the product of the factors is `exp(integral log w_ac) = 0` [classical]".

## 2. Where the real-valued model diverged (reading, checked against the Lean sources)
1. **[reading] Transport and decay were both read off one magnitude.** X.11's "transport" is the carried margin (a product of Szego factors) and "O1" the size of the step; both are functions of the modulus only. (X.12's per-tick `TransportStep` `q <= f` and `DecayStep` `f <= rho` are NOT in conflict: they are jointly satisfiable, `transport_and_decay_compatible` in `Claim09.lean`; the exclusion is margin against decay.) The paper's II.0 separates the two roles of a complex step (modulus = cost, phase = rotation); row 0.9 never used the phase. The reals do have a phase, the sign `±1` (II.0g), so the clash is about putting transport on the magnitude, not about missing complex numbers (`real_sign_joint`, `magnitude_no_joint`).
2. **[Lean] X.11 is a statement about the modulus alone, and it is phase-blind.** Its Lean statement (`o1_ticks_kill_margin`) is: `theta <= |c_n| <= 1` at every tick (O1 at a tick is `c >= (mu - 1)/(mu + 1)`; the lossless point is `c = 0`) gives `prod (1 - c_n^2)` below every `m > 0`. The Szego factor `1 - |c|^2` has no phase in it.
3. **[reading, checked against `ETM/Complex.lean`, `Unified/Encoder.lean`, `GRHToO1.lean`] One tick has two moduli.** The tick has one distance `d`; its reflection (Verblunsky) coefficient has `|c| = tanh(d/2)` (lossless at `c = 0`) and its electric factor is `r = e^{-d} = (1 - |c|)/(1 + |c|)`; the Szego factor is `1 - |c|^2 = 4 r/(1+r)^2` (X.8, `szego_of_elec`; `szegoOfElec_eq`). O1's decay is the electric factor `r <= rho`, which is `|c|` LARGE (`|c| >= (mu - 1)/(mu + 1)`, a positive bound when `mu > 1`). X.11's `theta <= |c_n|` and `r_n <= rho` with `rho = (1 - theta)/(1 + theta)` say the same thing in two coordinates. But II.0's `encMach_fac` uses `|c|` itself as the step's gate factor (decay = `|c|` SMALL), the opposite direction. If the step's modulus is `r` (so that decay is O1), the margin clash holds (`margin_collapse_of_elec_decay`); if it is `|c|` as gate factor, decay and a uniform margin coexist (`margin_with_decay`). A throughline must say which modulus is "decay".

## 3. Lean results (`ComplexRotation.lean`; step `z n = r n * exp(phi n * I)`)
- **[Lean]** `joint`, `joint_mu`: `PhaseTransport` (each nonzero step is its modulus times the pure rotation `exp(phi n I)`; `norm_rot`: `|exp(phi I)| = 1`) and `ModDecay` (`rho < 1`, `|z n| <= rho`) / the paper's `DecayStepC` (`rho mu < 1`) hold together on one sequence at every step. `joint_mu`: for every `mu > 0` the constant modulus `1/(2 mu)` with ANY phases carries `PhaseTransport` and `DecayStepC` (for `mu <= 1/2` that modulus exceeds 1, outside II.0's `|c| <= 1`; `modDecay_of_decayStepC`: for `mu >= 1`, `DecayStep` forces `rho < 1`).
  Honest remark: `PhaseTransport` as a predicate on one step is the polar decomposition (true of every nonzero complex number), so the joint truth is not deep. The substance is the product:
- **[Lean]** `prod_step`, `prod_norm`, `prod_norm_le`, `prod_tendsto_zero`: `prod z_n = (prod r_n) * exp((sum phi_n) I)`; `|prod| = prod r_n <= rho^N -> 0` (for `0 <= r_n <= rho < 1`).
- **[Lean]** `arg_prod`, `unit_part_prod`: for `r n > 0`, `arg(prod z_n) = sum phi_n` exactly (mod `2 pi`, as a `Real.Angle`), and `prod / |prod| = exp((sum phi_n) I)`, whatever the moduli. Phase is carried exactly at every finite `N`.
- **[Lean]** `magnitude_no_joint`, `real_sign_joint`: unit modulus and `|z| <= rho < 1` clash on any single magnitude; real steps `s_n r_n` (`s_n = +-1`) carry the sign exactly and decay together.
- **[Lean]** `szego_phase_invariant`, `szegoOfElec_phase_invariant`: both margin factors ignore the phase.
- **[Lean]** `no_margin_of_lower_modulus` (Verblunsky coordinate, `0 < theta`, `theta <= |z_n| <= 1`; this is X.11 in Lean form): no uniform `prod(1 - |z_n|^2) >= m > 0`, for every phase sequence.
- **[Lean]** `szegoOfElec_eq`, `margin_collapse_of_elec_decay` (electric coordinate, `0 <= rho < 1`, `|z_n| <= rho`): modulus decay alone excludes a uniform margin `prod 4 r/(1+r)^2 >= m > 0`, for every phase sequence. This is X.11 as a statement about the modulus; the phase plays no role.
- **[Lean]** `margin_with_decay` (`|c|` as gate factor, II.0): `|z_n| = 1/2^(n+1)` and any phases give `|prod z_n| <= (1/2)^N` AND margin `prod(1 - |z_n|^2) >= 2/3` for all `N` (needs fast decay, `sum |z_n|^2 < infinity`, not an arbitrary `r_n <= rho`).

## 4. Honest limits
- **[Lean] (`margin_collapse_of_elec_decay`) The mechanism removes the clash only if transport is the phase and the step's modulus is the electric factor.** If GRH's "transport" stays the margin (X.2, X.11) the clash with modulus decay stays, as `margin_collapse_of_elec_decay` shows, whatever the phases are.
- **[Lean, `arg_prod`] The phase is lost in the limit.** `prod z_n -> 0`, and 0 has no argument (Lean's `arg 0 = 0` is a convention, not a phase). What is carried exactly is the unit part `prod / |prod|` at each finite `N`; `sum phi_n` need not converge.
- **[open]** Nothing shows GRH zeros or Yang-Mills ratios behave this way.** That the zero measure's Verblunsky steps (GRH) or the box's sector ratios (O1) are steps `r_n e^{i phi_n}`, with phase as GRH transport and modulus as O1 decay, is a reading (compare X.15, X.47), open as a statement about each object (X.14). The paper's own [classical] remark that zeta's zero measure has Szego product 0 sits in tension with "GRH side lossless" unless "lossless" means the isometric SU(1,1) steps and not the margin.
- **[reading]** Which modulus is the decay (item 3 of section 2) must be fixed before the mechanism is stated for a throughline.

## 5. DRAFT rows 0.9a / 0.9b, reshaped around count transport and uncertainty decay (2026-12-10)

**DRAFT rows, awaiting Steven's approval for `CLAIMS.md`.** `CLAIMS.md` and the paper files are not edited. This section replaces the
round-9 draft rows of this section (PR #101). Sections 1–4 above are kept as the record of round 9; where they call the phase "the
transport", the author's clarifications below take precedence: what GRH transports is the integer count.

### 5.1 Author clarifications 2026-12-10 (Steven Hrovat, quoted verbatim)

1. "What is transported by GRH is the dimensionless integer content. As in any DMP system, nothing about the content can be said other than it's Existence/Count. This is why the en/decode needs to have a base E0 meaning embedding to map to."
2. "That integer is the count yes. In gravitational GRH, it would be a, since the tick is 1/c. That is why UTC time can be used when referring to causality across a shared "Meaning time-line"."
   (Autocorrect: the "a" was meant to be "s", for seconds; the author, same day: "That was autocorrect 😂 I meant "s", for seconds :)".)
3. "Decay is equal to a step forward in causality, so the uncertainty of this moment decays into certainty and thus a tick happens."

The author confirmed the reading below with "Sounds right" (2026-12-10).

### 5.2 The reading (reading, confirmed by the author 2026-12-10)

- **One tick, two sides.** Each tick is a step forward in causality. It resolves part of the open uncertainty into certainty. So the
  still-open uncertainty shrinks, and what has resolved adds one to the integer count. Transport (the count grows) and decay (the
  uncertainty shrinks) are two sides of the same tick and hold together at every step.
- **Formal stand-in.** The modulus factor of the complex step, `r = (1 - |c|)/(1 + |c|)` (the electric factor, section 2 item 3), stands in
  for the remaining uncertainty of a tick. After `N` ticks the remaining uncertainty is `∏ r_n ≤ ρ^N → 0` for `0 ≤ r_n ≤ ρ < 1`, and the
  resolved part, in bounded form `1 - ρ^N`, is monotone and tends to `1` **[Lean, `TickCount.lean`]**.
- **The count.** The count after `N` ticks is `N`, a dimensionless integer; each tick adds one **[Lean, `TickCount.lean`]**.
- **Units (prose, not formalised).** In gravitational GRH the tick is `1/c`. `1/c` has units seconds per metre, so a route length in
  metres times `1/c` gives seconds: the count is then counted in seconds. That is why a shared clock like UTC can order cause and
  effect along one shared "Meaning time-line" (author, quote 2).
- **The complex step.** The step is still `r_n e^{i φ_n}` (II.0, claim 0.25): the rotation `e^{i φ_n}` has modulus 1 and the modulus factor
  `r_n` shrinks, together at every step. The product of the steps has modulus equal to the remaining uncertainty `∏ r_n`, whatever the
  phases **[Lean, `tick_joint`]**. What the phase `φ_n` carries under the count reading is not settled here (open).

### 5.3 DRAFT rows (for Steven to approve; not applied)

| Row | Statement | Status | Evidence | Open step |
|---|---|---|---|---|
| 0.9a (draft) count transport | What GRH transports is the dimensionless integer content, the count: after `N` ticks of one route the count is `N`, and each tick adds one. In gravitational GRH the count is in seconds, since the tick is `1/c` (route length in metres times `1/c` in s/m gives seconds), so UTC time can order causality along one shared "Meaning time-line". Nothing about the content can be said other than its existence/count, so the en/decode needs a base E0 meaning embedding to map to. The formal count is the Lean model of the tick count only | author (quotes 1, 2); Lean (the count model); reading; open | author clarifications 2026-12-10; `docs/guid-v9/drafts/d6-claim09/TickCount.lean` (`tickCount_succ`, `tick_count_and_uncertainty`, `tick_count_and_uncertainty_step`, `tick_joint`) | link the tick count to actual GRH; the E0 embedding for en/decode; what the phase carries |
| 0.9b (draft) uncertainty decay, together with the count | Decay is a step forward in causality: the uncertainty of this moment decays into certainty and thus a tick happens. On one sequence of ticks with modulus factors `0 ≤ r_n ≤ ρ < 1`, `r = (1 - \|c\|)/(1 + \|c\|)` the formal stand-in, the remaining uncertainty is `∏ r_n ≤ ρ^N → 0`, and the certainty bound `1 - ρ^N` is monotone and tends to `1`; at the same `N` the count is `N`. Count transport (0.9a) and uncertainty decay are two sides of one tick and hold together at every step | author (quote 3); Lean (the model, with `r` as stand-in); reading; open | author clarifications 2026-12-10; `TickCount.lean` (`remainingUncertainty_le`, `remainingUncertainty_tendsto_zero`, `certainty_mono`, `certainty_tendsto_one`, `elecFactor_bounds`, `tick_joint`) | that `r` is the uncertainty, and that the ticks are those of GRH's zero measure |

### 5.4 The earlier magnitude statement stays, scoped (not a draft row here)

The X.11 / row 0.9 statement is about one magnitude: a uniform Szegő margin `∏(1 - |c_n|²) ≥ m > 0` and `θ ≤ |c_n|` at every tick
exclude each other (`no_margin_of_lower_modulus`, `margin_collapse_of_elec_decay`; it was the round-9 draft row 0.9a, kept in git history, PR #101). It is a statement about
the modulus only, and the substantive OPUC/Szegő content is classical. It does not say that count transport and uncertainty decay
cannot both hold: those are two sides of one tick (5.2). Whether `CLAIMS.md` row 0.9 is kept, narrowed or shelved is Steven's decision (open).

### 5.5 Honest limits

- **[open]** Linking this to actual GRH zeros: nothing here shows that the zero measure's Verblunsky steps are these ticks, or that the count is a GRH quantity (compare X.14).
- **[classical]** The Szegő/OPUC product facts used in sections 2–4 are classical.
- **[reading]** That the modulus factor `r` stands in for the remaining uncertainty, and the split of 0.9a / 0.9b into count and uncertainty, are readings confirmed by the author, not theorems about GRH.
- The limit `N → ∞` of the product of steps is `0`, which has no phase (section 4); the count `N` is exact at every finite `N`.

Files: `ComplexRotation.lean`, `axioms-complexrotation.log`, `TickCount.lean`, `axioms-tickcount.log` (logs force-added; `*.log` is gitignored under `docs/guid-v9/`). Reproduce: `lake env lean ../d6-claim09/ComplexRotation.lean` and `lake env lean ../d6-claim09/TickCount.lean` from `docs/guid-v9/drafts/p-vs-np`.
