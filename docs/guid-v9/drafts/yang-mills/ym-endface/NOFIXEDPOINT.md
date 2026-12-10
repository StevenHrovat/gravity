# NoFixedPoint for the twist step-scaling map (2026-12-10)

## Plain summary

1. **If** the SU(2) twist angle has no resting point between a small start angle and 22.5° (π/8), it must cross 22.5° within a fixed, cutoff-independent number of box doublings. That crossing then hands exactly the inputs the hand-over card needs. This is now proved in Lean, with no sorry. [Lean]
2. "The angle keeps growing" is **not** enough. A map with a resting point inside the stretch can raise the angle forever and still never reach 22.5°. That is proved too. [Lean]
3. The 2D Ising contrast test, computed exactly: at the critical temperature the twist angle sits still at 20.45°, which is *below* 22.5°, at every box size. Just off it, the angle runs away, to 45° on the hot side and to 0° on the cold side. [numerics]
4. Ising has ± sites and reflection positivity, and it still has a resting point. So the ± pair structure on its own does not rule out a fixed point. What sets Ising apart is a free knob (temperature) that lets you park the system *on* the resting point. YM has only its running coupling, whose only resting point is g = 0. [reading]
5. Still open (one step): show from the Wilson action, uniformly in the cutoff, that SU(2) has no resting point at nonzero coupling, for the pointwise twist angle. [open]

## 1. Lean (`NoFixedPoint.lean`, standalone, imports only Mathlib)

**Build.** `./run2.sh NoFixedPoint.lean` (log `nfp2.log`) ran with Lean v4.36.0 on the prebuilt Mathlib of `/workspace/mathecon`, with oom_score_adj 1000 and 14 GB free beforehand. The result was clean: no errors, no warnings, no `sorry`.

**Why standalone.** `/workspace/guid-v9/yang-mills/.lake` is no longer on the box, so there are no V9YM, ProofPhase or Mathlib-v4.34 oleans, and the old `run.sh` route cannot work now. The template lemmas are therefore local copies, marked `[copy]`:
- From `Attempts/R3/MonotoneCrossing.lean`: `uniform_decrement` :47, `crossing_within` :56, `reach_of_noFixedPoint` :76 and `monotone_not_enough` :107.
- From `V9YM/Angle.lean`: `tan_pi_div_four_sub` and `tan_pi_div_eight`.

No rh-v9-build directory was touched.

**Axioms.** Every theorem below depends on `[propext, Classical.choice, Quot.sound]` only.

| Line | Name | Content | Status |
|---|---|---|---|
| 91 | `NoFixedPoint τ a b` (def) | ∀ θ ∈ [a,b], θ < τ θ | hypothesis, [open] for SU(2) |
| 94 | `UniformStep τ a b δ` (def) | δ > 0 and θ + δ ≤ τ θ on [a,b] | hypothesis form |
| 97 | `uniformStep_of_noFixedPoint` | NoFixedPoint + continuity ⇒ ∃ δ, UniformStep (by compactness, so the step bound need not be assumed separately) | [Lean] |
| 114 | `cross_of_noFixedPoint` | via `reach_of_noFixedPoint` with u = −θ: ∃ δ > 0 such that every sequence starting ≥ a and following τ up to artefacts η ≤ δ/2 exceeds b within ⌈(b−a)/(δ/2)⌉+1 doublings | [Lean] |
| 133 | `cross_uniform` | one bound N for every cutoff i of a family θ i | [Lean] |
| 142 | `cross_pi_div_eight` | the case b = π/8 | [Lean] |
| 152 | `monotone_angle_not_enough` | a non-decreasing angle (a frozen one) need not cross | [Lean] |
| 161 | `rising_not_enough` | τ θ = (θ+m)/2 is continuous and monotone with a fixed point m inside [a,b]; its orbit from a rises strictly and stays < b forever | [Lean] |
| 179 | `fixedPoint_of_no_crossing` | if the exact orbit of a continuous τ never exceeds b, then τ has a non-raising point in [a,b] (the dichotomy: cross, or rest) | [Lean] |
| 222 | `arctan_sqrt_two_sub_one` | arctan(√2−1) = π/8 | [Lean] |
| 228 | `PointwiseRatio` (def) | c·K(x,y) ≤ K(x,k+ᵥy) for every cutoff (= hypothesis `ht` of `handoverSide_of_twistAngle`) | def |
| 236 | `handover_inputs_of_crossing` | pointwise angles > π/8 at every cutoff ⇒ c = √2−1 meets `hc0`, `hθ`, `ht` of `V9YM.Angle.handoverSide_of_twistAngle` | [Lean] |
| 249 | `chain` | NoFixedPoint (+ continuity, artefacts, start) for θ i j = arctan(c i j) ⇒ ∃ N, ∃ J i ≤ N at every cutoff with the hand-over inputs at the slab of doubling J i | [Lean] |
| 270 | `NoPureNeutral` (def) | every nontrivial neutral excitation has ≥ 1 closed ± loop | hypothesis, [reading] |
| 276 | `neutral_floor` | NoPureNeutral + per-loop floor m ⇒ every nontrivial neutral costs ≥ m | [Lean] (moves the question to m > 0, the flux side) |

**Last wiring step.** `chain` → `HandoverSide 2` is one line, `handoverSide_of_twistAngle hK h.1 h.2.1 h.2.2`. It is recorded in `NoFixedPointFeed.lean.txt` but not compiled, because the V9YM oleans are missing; the signatures match by inspection. Rebuilding V9YM (Mathlib v4.34 cache plus about 80 ProofPhase/AreaLaw files) would close this.

**Role of `monotone_not_enough`.** Monotone running alone does not give a crossing. Neither does strict growth, as `rising_not_enough` shows. What does give one is the absence of a fixed point on the *whole* compact stretch, which compactness turns into a uniform step.

**NoPureNeutral ⇒ NoFixedPoint** is **not** proved; it is a reading. Section 2 shows that ± structure plus reflection positivity cannot be enough on its own.

## 2. Numerics: the 2D Ising contrast test (`num/ising/`)

**Method.** r(L) = Z_ap/Z_p on an L×L torus, with one direction antiperiodic. This is the Z2 twist, Tr(P T^L) / Tr(T^L), with P the global spin flip. The angle is θ = arctan r.
- **Exact:** Kaufman's four products, with the signs fixed against a brute transfer matrix (`kaufman.py`: L = 2..7 at three couplings, agreement to 1e-9; both twist directions agree on the square).
- Script `twist_test.py`, log `twist_test.log`; script `step_near_fp.py` (Table E).
- K_c = ½ log(1+√2). On the hot side, 1/ξ = −log tanh K − 2K.

**Table A: angle θ(L) in degrees, K = K_c(1+t)** (t < 0 is hot, t > 0 is cold)

| L | t = −0.05 | −0.02 | **0 (T_c)** | +0.02 | +0.05 |
|---|---|---|---|---|---|
| 4 | 24.61 | 22.33 | **20.84** | 19.39 | 17.30 |
| 8 | 28.18 | 23.60 | **20.54** | 17.60 | 13.63 |
| 16 | 34.67 | 26.60 | **20.47** | 14.77 | 8.27 |
| 32 | 41.90 | 32.18 | **20.46** | 10.06 | 2.67 |
| 64 | 44.79 | 39.76 | **20.45** | 4.18 | 0.22 |
| 128 | 45.00 | 44.35 | **20.45** | 0.59 | 0.00 |
| 512 | 45.00 | 45.00 | **20.45** | 0.00 | 0.00 |

- **At T_c the step map has a fixed point.** θ(2L) − θ(L) shrinks 4× per doubling (−0.30°, −0.067°, −0.016°, …, −0.00006° at L = 256). The limit r = 0.37289 matches the standard Ising CFT square-torus value 2^{1/4}/(2+2^{1/4}) = 0.372885 [classical, not re-derived], i.e. θ* = 20.45° < 22.5°. **Critical Ising never crosses π/8.**
- **Off T_c it flows away:** to 45° on the hot side and to 0° on the cold side.
- **Hot branch, near the fixed point (Table E).** Pairs from three couplings fall on one curve. (θ(2L)−θ*)/(θ(L)−θ*) → 2.00 = 2^{1/ν}, ν = 1, so θ* is a repelling fixed point. On [θ*+ε, 22.5°] there is no fixed point: the minimum step is 0.60° on [21.0°, 22.5°] and 1.22° on [21.5°, 22.5°].
- **Table D.** θ first exceeds 22.5° at L_h/ξ → about 0.19–0.21 (t = −0.02, −0.01, −0.005). That is a fixed *physical* size, so the doubling count from a start θ ≥ θ*+ε is cutoff-independent. The hot Ising branch is a working instance of `chain`'s hypotheses on [θ*+ε, π/8].

**SU(2) comparison** (III.7.1, cubic tori, β = 2.3, preliminary and not certified, statistical errors not propagated here) [numerics]:

| Box | r | θ |
|---|---|---|
| L = 4 | 0.425 | 23.0° |
| L = 6 | 0.86 | 40.7° |
| β = 3.5, L = 2 | 0.018 | 1.0° |

So θ moves 17.7° over a factor 1.5 in L. That is unlike critical Ising, where it moves 0.3° over a factor 2 even at L = 4, and like the hot branch at L/ξ ≈ 0.5–1. **But** one β and two sizes cannot exclude a fixed point at another coupling. That needs θ(L) along lines of constant physics at several β (a step-scaling curve).

**What distinguishes YM from critical Ising in this test**
- **Not the distinguishing property** (shared by both): ± sites/charges, reflection positivity, centre/Z2 symmetry. Ising has all three and still rests at θ* = 20.45°.
- **The distinguishing property:** Ising has a dimensionless knob (temperature) besides the scale. Its critical value places the system *on* an interior fixed point, so the step-scaling family has an interior rest point. Pure YM has one coupling, which runs. Its only known fixed point is g = 0 (θ = 0, the UV end of the stretch, not inside it), and a nonzero bare coupling only sets the scale Λ.
- **Status:** the Ising side is [numerics] (exact finite L), and its limit [classical]. Asymptotic freedom near g = 0 is [classical] (perturbative). That SU(2) has **no other** fixed point at g > 0 is **[open]**: this is exactly NoFixedPoint. "DMP forbids a scale-free point without a step" is a **[reading]** that would supply it.

## 3. Verdict

**Proved [Lean]**, with axioms propext, Classical.choice, Quot.sound only:

NoFixedPoint for the twist step map on [a, π/8] (+ continuity, artefacts ≤ δ/2, start ≥ a)
⇒ uniform step
⇒ π/8 crossed within N doublings, the same N for every cutoff
⇒ the inputs of `handoverSide_of_twistAngle` at c = √2−1.

The last one-line application is uncompiled; the oleans are missing. Monotone or even strictly rising running is provably insufficient.

**The single named open step: ingredient (ii), uniform crossing.** Derive NoFixedPoint for the SU(2) **pointwise (boundary-uniform)** twist step-scaling map on [a, π/8], uniformly in the cutoff, from the Wilson action. That means no infrared fixed point at nonzero coupling, together with the perturbative start θ ≥ a.

Note that the numerics measure the box-averaged ratio Z_tw/Z, while HandoverSide needs the pointwise one, so the open step is about the pointwise angle. Stated as a hypothesis, NoFixedPoint *is* the missing ingredient. The Ising test shows it cannot come from ± structure plus reflection positivity alone; it has to use the absence of a free knob (dimensional transmutation). Even then, this only bounds the centre-flux (torelon) gap, not the singlet glueball gap.

## Files
- `/workspace/ym-endface/NoFixedPoint.lean`, `run2.sh`, `nfp2.log` (`nfp1.log` is the first, fixed attempt)
- `/workspace/ym-endface/NoFixedPointFeed.lean.txt` (uncompiled one-line wiring)
- `/workspace/ym-endface/num/ising/kaufman.py`, `twist_test.py`, `step_near_fp.py`, `twist_test.log`
