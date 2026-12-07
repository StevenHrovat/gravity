# GUID v9: Load-Bearing Clauses in the Formal Navier-Stokes Statement

Steven Hrovat[^ai]

*GUID v9 series: standalone papers, one per problem. Revision 3, 2026-12-07 (Europe/Berlin). Working paper, review-ready; not submitted to a journal or preprint
server. Every result carries a mark: **[Lean]** machine-checked here, **[classical]** a theorem of the literature, recalled and not formalised,
**[numerics]** a computation, **[open]** not known. Paths are relative to `guid-v9/navier-stokes` unless they name another repository.*

## Abstract

The formal-conjectures statement of Fefferman's Navier-Stokes problem carries two clauses beyond the bare equations: the `L^2` energy condition (7) on `R^3`,
and the pressure periodicity of the Clay errata on the torus. We prove, in Lean, that both are load-bearing. The uniformly accelerated flow `v(x,t) = t e`,
`p(x,t) = -<e,x>` solves the bare equations from zero data and zero force. For `e ≠ 0` it is excluded from the `R^n` class by the `L^2` field coming from
condition (7) (that this is the only failing field of that class is not proved). It satisfies every clause of the periodic class except the errata's pressure
periodicity, which alone excludes it. That is the **proved floor**. The paper has exactly **one named open step**, framed as a `Prop`: `SerrinBound`.

**What it gives.**

* **The floor (unconditional) [Lean].** The flow above solves equations (1) to (3) and (6) of formal-conjectures' Navier-Stokes file, for every vector `e`.
  Four tests and four variants in Lean, with four small lemmas; no `sorry`; `#print axioms` is `[propext, Classical.choice, Quot.sound]` for every new
  declaration. This is exactly the content of open formal-conjectures pull request #9623 (section 2).
* **A conditional second layer [Lean].** The same `R^3` flow, re-proved inside a separate Lean project that also contains a continuation
  card: the dichotomy "global solution as in (A), or a scale-invariant detector is infinite at the maximal time", and the exact scaling arithmetic of
  the detectors on real Lebesgue integrals. The dichotomy and the card are conditional on three recalled PDE theorems stated as hypotheses (section 4).
  This paper does not depend on GUID v8 (the one tie is in Appendix A).
* **One named open step, a `Prop`: `SerrinBound`** (section 4). **[open]**

**What it needs.** For the floor: nothing beyond Mathlib and formal-conjectures' accepted definitions (`FormalConjectures/Millennium/NavierStokes.lean`,
identical at upstream `28503fd` and at the older commit `590d934` from which the second layer copies its definitions; checked by `diff`). For the
second layer: the three external slots `MaximalSmooth`, `LPS`, `ESS`.

## What this paper is not

*Nothing here solves Navier-Stokes.* It is not a proof of any of Fefferman's four statements (A) to (D), not a proof or a refutation of global
regularity, no Clay claim, and not a check of anyone's blow-up claim. The flow `t e` is an elementary example; no priority is claimed for it. The floor
says something about **the formal statement**: that two of its clauses carry weight. It says nothing about whether (A) to (D) are true. The open step
`SerrinBound` is open; if the unforced Alpöge-Buckmaster claim (section 5) is correct it is false. The three PDE theorems used in section 4
(`MaximalSmooth`, `LPS`, `ESS`) are recalled, stated as hypotheses, and not formalised.

## 0. What closed, in one table

**Part A: the catch. Unconditional.** Lean on Lean `v4.33.1`, branch `feat/navier-stokes-solution-class-tests` (commit `b6a99086`) of
`google-deepmind/formal-conjectures` on upstream `28503fd`; this is pull request #9623, open. Files: `FormalConjectures/Millennium/NavierStokes.lean`,
`FormalConjecturesForMathlib/Analysis/Calculus/Gradient/Basic.lean`, `FormalConjecturesForMathlib/MeasureTheory/Function/LpSeminorm/Basic.lean`,
`FormalConjecturesForMathlib.lean` (import line).

| # | Claim | Mark | Lean |
|---|---|---|---|
| A1 | The gradient of `y ↦ <e,y>` is `e`, and of `y ↦ -<e,y>` is `-e` | **[Lean]** | `hasGradientAt_inner_const_left`, `gradient_inner_const_left`, `gradient_neg_inner_const_left` |
| A2 | For `0 < p < ∞`, a nonzero constant is not in `L^p(μ)` if `μ` has infinite mass | **[Lean]** | `MeasureTheory.not_memLp_const` |
| A3 | The zero flow solves the bare equations from zero data, zero force | **[Lean]** | `navierStokesExistenceAndSmoothness_zero` |
| A4 | **The accelerated flow `v = t e`, `p = -<e,x>` solves the bare equations from zero data, zero force, for every `e`** (any dimension `n`) | **[Lean]** | `navierStokesExistenceAndSmoothness_accel` |
| A5 | For `e ≠ 0` it is not a solution of the `R^n` class: the `integrable` field (condition (7)) fails | **[Lean]** | `not_navierStokesExistenceAndSmoothnessRn_accel` |
| A6 | Its velocity is 1-periodic, and for `e ≠ 0` it is not a solution of the periodic class; the failing clause is the pressure periodicity of the Clay errata | **[Lean]** | `not_navierStokesExistenceAndSmoothnessPeriodic_accel` |
| A7 | (A) at zero data: the hypothesis on `u₀ = 0` holds and the zero flow is a solution of the `R^3` class | **[Lean]** | `navier_stokes_existence_and_smoothness_R3.variants.zero` |
| A8 | Without condition (7), zero data has two different smooth solutions (zero flow, accelerated flow) | **[Lean]** | `navier_stokes_existence_and_smoothness_R3.variants.not_unique_without_energy` |
| A9 | (B) at zero data: the same for the periodic class | **[Lean]** | `navier_stokes_existence_and_smoothness_periodic.variants.zero` |
| A10 | Without the errata pressure clause, zero data has two different smooth solutions with periodic velocity | **[Lean]** | `navier_stokes_existence_and_smoothness_periodic.variants.not_unique_without_pressure` |

Axiom report: `#print axioms` on A1 to A10 is `[propext, Classical.choice, Quot.sound]` (13 declarations queried, 2026-12-07; the 13th is the control
`navier_stokes_existence_and_smoothness_R3`, which depends on `sorryAx` because (A) itself is the open `sorry`'d statement, unchanged). The new
declarations contain no `sorry` and no `native_decide`. Build with `--wfail` and `lake --wfail test` passed, as reported in the pull request.

**Part B: where the catch sits in a larger structure. Separate Lean project** (`V9NS/`, Lean `v4.34.0`, Mathlib `v4.34.0`). `#print axioms` on the declarations listed in `V9NS/Card.lean` gives
`[propext, Classical.choice, Quot.sound]` only; the dependency map reports no `sorry` and no non-standard axiom for any of its 168 declarations (`restsOn` empty,
`depmap.log`); no `sorry`, no `axiom`, no `native_decide` in the sources (`check.sh`). The project builds (8943 jobs, re-run 2026-12-07).

| # | Claim | Mark | Lean |
|---|---|---|---|
| B1 | The `R^3` case of A4 to A5 and of A8, re-proved here: `v = t e` solves the base structure; not `L^2` at any `t > 0`; excluded by `NSOn` | **[Lean]** | `V9NS/Spurious.lean`: `spurious_solves`, `spurious_not_memLp`, `spurious_not_nsOn`, `base_nonunique` |
| B2 | formal-conjectures' definitions copied unchanged (attributes dropped), (A) to (D) as propositions `ClayA..ClayD` instead of `sorry`'d theorems | **[Lean]** | `V9NS/FC.lean` |
| B3 | (A) fails at `nu` gives (C) at `nu` with zero force; (B) fails gives (D) (the zero force meets the decay and periodic force conditions) | **[Lean]** | `forceConditionDecay_zero`, `forceConditionPeriodic_zero`, `clayC_of_not_clayA`, `clayD_of_not_clayB` |
| B4 | The local notion `NSOn` (unforced, smooth on `[0,T)`, `L^2` at each time) at `T = ⊤` is formal-conjectures' base structure with `f = 0` plus its `integrable` field | **[Lean]** | `nsOn_top_iff`, `nsRn_of_nsOn_top` |
| B5 | The detectors are functionals of the actual solution, in `[0,∞]`; a finite sup of the `L^q` norm gives a finite Serrin integral on a finite interval | **[Lean]** | `serrinOn`, `supOn`, `serrinOn_le_of_sup`, `serrinOn_lt_top_of_sup` |
| B6 | **Dichotomy.** Given `MaximalSmooth` and `LPS`: for every decaying datum, either a global solution as in (A) exists, or the maximal time is finite and the Serrin integral is `∞` there | **[Lean]** (slots as hypotheses) | `dichotomy` |
| B7 | **The card.** `SerrinBound` + `MaximalSmooth` + `LPS` give (A) at that viscosity | **[Lean]** | `V9NS.Detector.card`, `card_holds` |
| B8 | `SupBound` (`q > 3`) implies `SerrinBound`, so it also gives (A) | **[Lean]** | `serrinBound_of_supBound`, `clayA_of_supBound` |
| B9 | Direction of falsifiability: if (A) fails, `SerrinBound` fails and (C) holds unforced | **[Lean]** | `not_serrinBound_of_not_clayA`, `blowup_trips_and_settles` |
| B10 | Norm scaling: `∫‖λ^a u(λx)‖^q dx = λ^(aq - d) ∫‖u‖^q` for `λ > 0` | **[Lean]** | `V9NS/Scaling.lean`, `lqPow_rescale` |
| B11 | Under `u_λ(t,x) = λ u(λ²t, λx)` the Serrin functional is multiplied by `λ^(p(1 - 2/p - d/q))`; at `d = 3` the exponent is `0` iff `2/p + 3/q = 1`; the `L^3` norm is invariant | **[Lean]** | `serrin_rescale`, `serrinExp_eq_zero_iff`, `serrin_invariant`, `serrin_p_of_q`, `l3_rescale` |
| B12 | Hyperdissipative energy scaling: invariant iff `α = (d+2)/4` (`5/4` at `d = 3`, `1` at `d = 2`); plain Navier-Stokes at `d = 3` has exponent `-1` | **[Lean]** | `hyperEnergyExp_eq_zero_iff`, `hyper_critical_three`, `ns_energy_critical_two`, `ns_energy_supercritical`, `hyper_sign` |
| B13 | A rate `N(t) ≥ c (T-t)^(-e)` with `e p = 1` makes `N^p` non-integrable on `(0,T)`; with Leray's exponent `(q-3)/(2q)`, **a Leray-rate blow-up forces the Serrin integral to be infinite for every Serrin pair** (borderline logarithmic divergence). Likewise a rate `c/(T-t)` for the BKM-type integral, and `(T-t)^(-1/4)` for `∫‖∇u‖_2^4` | **[Lean]** (the rates are hypotheses) | `V9NS/Leray.lean`: `not_integrableOn_of_rate`, `leray_exponent`, `serrin_diverges_of_leray`, `bkm_diverges_of_rate`, `enstrophy_diverges_of_rate`, `leray_exponent_tendsto` |

## 1. The statement and its two clauses

Fefferman's problem description (Clay Mathematics Institute) asks for a smooth solution `(u, p)` of
`∂_t u_i + Σ_j u_j ∂_j u_i = ν Δu_i - ∂_i p + f_i`, `div u = 0`, `u(x,0) = u°(x)` on `R^n × [0,∞)`, `n = 3`, and four alternatives: (A) unforced
global existence on `R^3` with smooth decaying data, (B) the same on the torus `R^3/Z^3`, (C) a smooth decaying datum and a smooth decaying force with no
solution on `R^3`, (D) the same on the torus. For `R^3` the solution must also satisfy condition (7), bounded energy `∫|u(x,t)|² dx < C` for all `t ≥ 0`.
For the torus, condition (8) asks for periodicity of data and force, and the **errata** (last page of the same document) says: "The further condition
p(x + e_j, t) = p(x, t) should be made explicit in Eqn (8)" **[classical]** (quoted from a local copy of that PDF).

formal-conjectures encodes this with a base structure `NavierStokesExistenceAndSmoothness` (equation, divergence-free, initial value, smoothness of
`v` and `p` on `R^n × [0,∞)`), and two extensions:

* `NavierStokesExistenceAndSmoothnessRn` adds `integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2` and `globally_bounded_energy`, both from condition (7);
* `NavierStokesExistenceAndSmoothnessPeriodic` adds `isOnePeriodic_velocity` and `isOnePeriodic_pressure` (the latter from the errata).

The base structure has no growth, energy or periodicity condition on its own. This paper asks one question of the formalisation: **do the extra clauses
change which flows are admitted, in a way a proof could not ignore?** The answer for the accelerated flow is yes, in both classes.

## 2. The catch (Part A)

**The flow.** For `e ∈ R^n`, put `v(x,t) = t e` and `p(x,t) = -<e,x>`.

* `∂_t v = e`. `v` is constant in space, so `(v·∇)v = 0` and `Δv = 0`. `∇p = -e`. The equation reads `e + 0 = 0 - (-e) + 0`. True.
* `div v = 0`. `v(x,0) = 0`. Both `v` and `p` are smooth. So `(v,p)` is a base-structure solution with `u₀ = 0`, `f = 0`, for **every** `nu` and `e`
  (A4).
* Zero data also has the zero flow as a solution (A3). For `e ≠ 0` these differ, so the bare class does not give a unique solution from zero data.

**The `R^n` class (A5).** For `e ≠ 0` and `t > 0`, `‖v(·,t)‖ = t‖e‖` is a nonzero constant on `R^n`. Lebesgue measure on `R^n` has infinite mass, so by
A2 the function is not in `L^2`. The Lean proof takes `t = 1` and contradicts the `integrable` field. So the flow is a solution of every clause of the base
structure but not of the `R^n` class, and the failing clause that Lean shows is `integrable` (condition (7)). We claim no more: that
`globally_bounded_energy` is satisfied or violated by this flow is not proved here. (For a non-integrable function Mathlib's Bochner integral is the junk
value `0`, so the inequality there is a statement about a junk value; that reading is a remark, not a theorem of this paper.)

**The periodic class (A6).** `v(x + e_j, t) = v(x,t)`, so the velocity is 1-periodic for every `t ≥ 0` (proved, `fun _ _ _ _ => rfl`).
`p(x + e_j, t) - p(x,t) = -<e,e_j>`, which is minus the `j`-th component of `e`. For `e ≠ 0` some component is nonzero, so the pressure is not 1-periodic. The Lean proof
extracts `isOnePeriodic_pressure` at `t = 0` and contradicts it. The periodic class is the base structure plus the two periodicity fields; the base structure
and `isOnePeriodic_velocity` hold, so **the pressure clause is the only clause that fails**. This is the clause that the Clay errata adds; formalisation
includes it, and this is what it does.

**The variants (A7 to A10)** place this next to the main statements. A7 and A9 show that the hypotheses of (A) and (B) can be met at `u₀ = 0` and the
solution classes are not empty. A8 and A10 show that dropping condition (7), respectively the errata clause, admits a second solution from zero data with
a different velocity: `∃ v₁ v₂ p₁ p₂, v₁ ≠ v₂ ∧` both are base solutions (and, for A10, both have periodic velocity). The two statements are the exact Lean
statements of the tests in the pull request:

```lean
theorem navier_stokes_existence_and_smoothness_R3.variants.not_unique_without_energy (nu : ℝ) :
    ∃ v₁ v₂ p₁ p₂, v₁ ≠ v₂ ∧ NavierStokesExistenceAndSmoothness nu (0 : ℝ³ → ℝ³) 0 v₁ p₁ ∧
      NavierStokesExistenceAndSmoothness nu (0 : ℝ³ → ℝ³) 0 v₂ p₂

theorem navier_stokes_existence_and_smoothness_periodic.variants.not_unique_without_pressure (nu : ℝ) :
    ∃ v₁ v₂ p₁ p₂, v₁ ≠ v₂ ∧
      (NavierStokesExistenceAndSmoothness nu (0 : ℝ³ → ℝ³) 0 v₁ p₁ ∧ ∀ t ≥ 0, IsOnePeriodic (v₁ · t)) ∧
      (NavierStokesExistenceAndSmoothness nu (0 : ℝ³ → ℝ³) 0 v₂ p₂ ∧ ∀ t ≥ 0, IsOnePeriodic (v₂ · t))
```

**What the floor does not show.** (i) It does not show that the two clauses are *necessary* for (A) to (D) to be true or false; it shows they exclude a
flow that the rest of the structure admits. (ii) It does not prove uniqueness of anything in the clause-respecting classes; uniqueness from zero data in
those classes is not proved here, and the general theory (Leray, Kato) is recalled, not formalised. (iii) It says nothing about the status of
(A) to (D). (iv) It tests two clauses with one family of examples; other examples are not examined. The zero-force, zero-data case is chosen because it
is the simplest instance; the accelerated flow does not depend on a force.

## 3. Why this is worth stating

A formalisation that lets a pressure-driven uniform acceleration count as "a solution from rest" is not the problem as intended by condition (7) and the
errata. The tests make the two clauses explicit, checked pieces of the statement rather than silent ones: if a later edit weakened either field, A5 or A6
would stop compiling. The pull request ties this to formal-conjectures issue #9622 ("Navier-Stokes: test that the energy and pressure-periodicity
clauses are load-bearing", open) and is related to issue #5470 ("Independent check of Millenium/NavierStokes.lean against the Clay problem statement",
open); the title spelling is the issue's own.

## 4. The one open step, and the second layer (Part B)

The second layer asks what the formal statement (A) needs in order to follow from a continuation criterion. It keeps the catch in view in one way: its
local solution notion `NSOn` has the `L^2` field, so that at `T = ⊤` it is exactly the base structure with `f = 0` plus `integrable` (B4). Whether the
external slots below would fail in the bare class is **not examined**.

**External slots (recalled theorems, stated as hypotheses, never axioms) [classical].**

* `MaximalSmooth`: for every decaying smooth datum there is a smooth `NSOn` solution on `[0, T*)` with `T* > 0`, none on a longer interval, and bounded
  energy if `T* = ∞`. Local smooth existence for such data is Leray's (Acta Math. 63 (1934) 193-248; Seregin, arXiv:1104.3615, introduction: the energy solution "is smooth and unique for
  sufficiently small values of t"); Kato's `L^p` theory (Math. Z. 187 (1984) 471-480, as cited there) is the standard further reference, and I did not read what it states.
  Whether `NSOn` is exactly the class of that theory is part of the slot's fidelity and is not checked.
* `LPS`, Ladyzhenskaya-Prodi-Serrin continuation: a smooth solution on a finite `[0,T)` with `∫_0^T ‖u‖_q^p dt < ∞`, `2/p + 3/q = 1`, `q > 3`, continues smoothly
  past `T`. Sources: Kiselev and Ladyzhenskaya (Izv. Akad. Nauk SSSR Ser. Mat. 21 (1957) 655-680), Prodi (Ann. Mat. Pura Appl. (4) 48 (1959) 173-182),
  Serrin (Arch. Rational Mech. Anal. 9 (1962) 187-195). The statement is as the abstract of Ramírez-Protas (arXiv:2604.13338) gives it; I did not re-read the
  three original papers, so the exact hypotheses (weak-solution class, equality case) are as that paper reports.
* `ESS`: a bounded `L^3` norm on `[0,T)` continues the solution. Source: Escauriaza, Seregin and Šverák (Russian Math. Surveys 58 (2003) 211-250), which proves
  `limsup_{t↑T} ‖v(·,t)‖_{L^3} = ∞` at a finite blow-up time (as Seregin, arXiv:1104.3615, (1.6), reports; I did not open the 2003 paper); Seregin (Comm. Math. Phys.
  312 (2012) 833-845, Theorem 1.1) improves this to `lim_{t↑T}`. Both are stated there for energy solutions with `C_0^∞` data and a first blow-up time; how exactly the Lean
  slot matches that is part of its fidelity and is not checked. Used only by the endpoint form (Remark below).

**The open step.**

> **`SerrinBound nu p q`** (`V9NS/Detector.lean`, a `Prop`): for every decaying smooth datum `u₀` and every finite `T`, every `NSOn` solution on `[0,T)` has
> `serrinOn p q v T < ∞`, where `serrinOn p q v T = ∫_{[0,T)} (∫ ‖v(x,t)‖^q dx)^(p/q) dt`. **[open]**

**What is proved around it [Lean].** The dichotomy (B6): from `MaximalSmooth` and `LPS`, for every decaying datum either (A)'s global solution exists, or the
maximal time is finite and the Serrin integral is `∞` there. The card (B7): `SerrinBound` with the two slots gives (A) at that viscosity. The direction
of falsifiability (B9): if (A) fails then `SerrinBound` fails and (C) holds with zero force. The scaling (B10 to B12): the Serrin line `2/p + 3/q = 1` is exactly
the scale-invariant line under `u_λ(t,x) = λ u(λ²t, λx)`, and `L^3` is invariant (the invariance of the PDE under this map is **[classical]**, Seregin
arXiv:1101.1869, eq. (1.11), not formalised; the Lean content is what a norm does under the map). Leray's lower bound (`‖v(t)‖_m ≥ c_m (T-t)^(-(m-3)/(2m))` for
`3 < m ≤ ∞` at a blow-up time of an energy solution with `C_0^∞` data; Seregin arXiv:1104.3615, eq. (1.5), recalled from Leray 1934; and `‖∇v(t)‖_2 ≥ C (T-t)^(-1/4)`,
Seregin arXiv:1101.1869, eq. (1.8)) forces the Serrin integral to diverge for every Serrin pair (B13): the integrand is `≍ (T-t)^(-1)`, a borderline
logarithmic divergence. This shows the detector cannot miss a blow-up that obeys Leray's bound; it does not say a blow-up occurs.

**Fidelity notes.**

1. `SerrinBound` quantifies over all `NSOn` solutions on finite `[0,T)`, including non-maximal ones. That (A) implies it is **not proved** (it would need
   uniqueness and `L^q` control that the formal definitions do not supply). So the open step may be stronger than (A); the card goes one way only.
2. The unforced equations only. A forced blow-up (section 5) says nothing about `SerrinBound`.
3. B6 to B9 are conditional on `MaximalSmooth` and `LPS` (and `ESS` for the endpoint form), which enter as hypotheses. Nothing in Part B is a statement about
   the truth or the exact fidelity of those slots beyond recalling their sources.

**Remark (alternative forms; not additional claims).** The Lean file also states `SupBound` (`supOn q v T < ∞` on every finite interval, `q > 3`), which
**implies** `SerrinBound` (B8, proved), so it is the same step in a stronger-looking form, and `L3Bound` (`supOn 3 v T < ∞`), a parallel route to (A) through `ESS`
(`clayA_of_l3Bound`, `dichotomy_l3`). They are recorded, not relied on; the paper's single named open step is `SerrinBound`.

## 5. Status of the problem, as found (2026-12-07)

"Primary" means the claim's own text or repository; where only a secondary source was read it is not used. Proving any one of (A) to (D) wins the prize
**[classical]**.

* **Forced (C), (D): claimed, marked solved in formal-conjectures, disputed on fidelity.** OpenAI, "On the Navier-Stokes Millennium Prize Problem",
  8 September 2026 (openai.com/index/navier-stokes-solution/, read): the post claims a finite-time singularity from rest under a smooth force with finite
  energy, "establishing statement C (and also D)", with a Lean formalisation; it says OpenAI does not intend to claim the prize. formal-conjectures at `28503fd`
  tags `navier_stokes_breakdown_R3` and `navier_stokes_breakdown_periodic` as `research solved`, citing `github.com/openai/NavierStokesAndEuler` at commit
  `8937a8f`, and tags (A), (B) `research open` (read in the file). The tags record a claim with a Lean proof attached; they are not a refereeing decision.
  Bastounis, Circelli and Hansen, arXiv:2610.08144 ("Navier-Stokes lost in translation - Why Lean verification of AI autoformalisation does not guarantee
  correct natural language proofs"; abstract read): the formalised Lean proof "does not correspond to the NL proof of blow-up". Not peer reviewed; I did not
  evaluate either side. The forced equations are a different problem from (A), (B); this paper concerns the unforced ones.
* **Unforced (A), (B): open; one claim of blow-up, unverified.** Alpöge and Buckmaster, "Finite-time blow-up for the Navier-Stokes equations", 79 pages,
  version of 20 November 2026 (primary: the paper's abstract and the repository README, read 2026-12-07). The abstract claims smooth data on `R^3` and `T^3`
  whose unforced solutions blow up in finite time at rate `(T-t)^(-1/4)` in `Ḣ^1`, disproving (A), (B). The README says the certificate is not in the
  repository (only its hash), the 128-bit interval-arithmetic check is outside the Lean formalisation, and the Lean package (Lean `v4.33.1`) was patched on
  20 November 2026 and not rebuilt when the repository was assembled. I did not check the repository's commit history for a later release. I do not
  assess whether the claim is correct; as of this revision (A) and (B) are marked open in formal-conjectures.

## 6. What would close it

A proof of `SerrinBound` from the equations, given the three slots, gives (A) by B7. A release and independent check of the Alpöge-Buckmaster certificate would
falsify `SerrinBound` (B9) and give (C), (D) unforced. Either way this paper changes in one place: the status of the open step. The floor (Part A) does not
change either way; it concerns the statement, not its truth. Formalising `MaximalSmooth`, `LPS` and `ESS` would remove the external slots and is the largest
piece of work left.

## 7. Reproduce

* **Part A.** Check out the branch `feat/navier-stokes-solution-class-tests` of `google-deepmind/formal-conjectures` (pull request #9623, commit `b6a99086`);
  `lake --wfail build FormalConjecturesForMathlib FormalConjectures.Millennium.NavierStokes`, `lake --wfail test`; `#print axioms` on the thirteen new and
  control declarations of that contribution (the thirteen reports were reproduced 2026-12-07). The new declarations contain no `sorry` and no `native_decide`.
* **Part B.** `./check.sh` in `guid-v9/navier-stokes`: `lake build` (8943 jobs; nine modules copied unchanged from `StevenHrovat/gravity` at `d0593d0`,
  `docs/mass-gap/formal`, which carry the GUID v8 material of Appendix A; eight new modules), the dependency map `depmap.log` (168 declarations, `restsOn`
  empty throughout), the DAG export and its transitive reduction (`dag/CHAIN.md`: 132 theorem-layer nodes, 320 direct edges, 215 after reduction). Numerics:
  `python3 numerics/taylor_green.py N nu T dt` (about 2 minutes at N = 64).
* formal-conjectures definitions copied from `590d934` (Apache 2.0, Copyright 2026 The Formal Conjectures Authors).

## Appendix A. The tie to GUID v8 (optional; not needed for the rest)

Part B's project also contains a short check of two free-parameter problems in the GUID v8 "Draft 6" Part VI Navier-Stokes cards (module `V9NS/D6Tie.lean`):
`ab_vacuous` shows that the interface `ABInterface`/`abProblem` holds with certificate `True` and both Clay statements `False` (the Clay statements there are free
`Prop`s), and `regularity_vacuous` shows the `regularity` card holds for the zero chain; the pinned replacement `PinnedAB` ties the Alpöge-Buckmaster slots to
formal-conjectures' (A), (B) (`pinned_trips_detector`, `pinned_settles_CD`; their theorems enter as `External`). **[Lean]**. It is a statement about those v8 cards, not
about Navier-Stokes, and it is why nine v8 modules are copied.

## Appendix B. A demo: the detectors along a Taylor-Green run **[numerics]**

This appendix is a computability demo for the detectors of Part B. It is not used in the floor, and it is not evidence for `SerrinBound`.

`numerics/taylor_green.py`: pseudo-spectral Taylor-Green vortex on `[0,2π]^3`, 2/3 dealiasing, RK4 with an integrating factor, `dt = 0.01`, `T = 10`. It tracks
`‖u‖_q^p` on the Serrin line for `(p,q) = (8,4), (4,6), (2,∞)` and their running integrals, `‖u‖_3`, `‖ω‖_∞` and its integral, energy and enstrophy; grid norms. It
demonstrates that the detectors are computable along a run. It is evidence about one smooth, resolved flow and nothing about blow-up or regularity.

*Resolution.* Fraction of spectral energy in the outer 20% of the retained shell at `T = 10`: `nu = 1/400`: N = 32: 0.21; N = 64: 0.016 (peak enstrophy 653 at N = 32 against
551 at N = 64: **not** resolved, not used). `nu = 1/200`: N = 48: 0.0059; N = 64: 0.0011. At `nu = 1/200` N = 48 and N = 64 agree:

| `t` | energy | enstrophy | `‖u‖_3` | `‖ω‖_∞` | `∫‖u‖_4^8` | `∫‖u‖_6^4` | `∫‖u‖_∞^2` | `∫‖ω‖_∞` |
|---|---|---|---|---|---|---|---|---|
| 0 | 31.006 | 93.02 | 3.4447 | 2.00 | 0 | 0 | 0 | 0 |
| 2 | 28.941 | 127.42 | 3.2089 | 1.712 | 1266.4 | 11.09 | 1.804 | 3.30 |
| 4 | 25.434 | 229.35 | 2.9673 | 5.66 | 1859.4 | 18.29 | 3.28 | 9.64 |
| 6 | 19.765 | 317.31 | 2.6461 | 10.154 | 2148.0 | 23.25 | 4.652 | 28.83 |
| 8 | 13.927 | 252.97 | 2.2239 | 5.49 | 2243.9 | 26.12 | 5.736 | 44.09 |
| 10 | 9.707 | 175.64 | 1.8596 | 5.039 | 2266.9 | 27.51 | 6.414 | 54.60 |

(N = 64 values; the log `numerics/tg64_nu005.log` reports the same final integrals.) Energy, `‖u‖_3`, `∫‖u‖_4^8`, `∫‖u‖_6^4` agree between N = 48 and N = 64 to about three or four
digits; `‖ω‖_∞` and its integral agree only to about 8% and 4% (the sup norm converges slowest). All detector integrals stay finite and smooth. That is what a smooth
viscous decaying flow does and is not evidence for `SerrinBound`: the open step quantifies over **all** solutions, and one resolved run is one of them. Ramírez and Protas
(arXiv:2604.13338) report a systematic variational search for flows with large values of these integrals on the torus and detect no unbounded growth (abstract read).

## References (each checked against the source named, 2026-12-07)

* C. L. Fefferman, *Existence and smoothness of the Navier-Stokes equation* (Clay Mathematics Institute problem description, with errata), https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf; text read from a local copy.
* formal-conjectures, `FormalConjectures/Millennium/NavierStokes.lean` (Apache 2.0): upstream `28503fd` and `590d934` (identical file); pull request #9623, issues #9622, #5470, https://github.com/google-deepmind/formal-conjectures.
* J. Leray, Sur le mouvement d'un liquide visqueux emplissant l'espace, Acta Math. 63 (1934) 193-248 (bibliographic data from Seregin's reference lists, arXiv:1104.3615 and arXiv:1101.1869).
* T. Kato, Strong `L^p`-solutions of the Navier-Stokes equation in `R^m`, with applications to weak solutions, Math. Z. 187 (1984) 471-480 (data from the same reference lists).
* A. A. Kiselev and O. A. Ladyzhenskaya, On the existence and uniqueness of the solution of the nonstationary problem for a viscous, incompressible fluid, Izv. Akad. Nauk SSSR Ser. Mat. 21 (1957) 655-680 (MathSciNet MR0100448; Math-Net.Ru).
* G. Prodi, Un teorema di unicità per le equazioni di Navier-Stokes, Ann. Mat. Pura Appl. (4) 48 (1959) 173-182 (MathSciNet MR0126088).
* J. Serrin, On the interior regularity of weak solutions of the Navier-Stokes equations, Arch. Rational Mech. Anal. 9 (1962) 187-195 (Springer; MathSciNet MR0136885).
* L. Escauriaza, G. A. Seregin and V. Šverák, `L_{3,∞}`-solutions of Navier-Stokes equations and backward uniqueness, Russian Math. Surveys 58 (2003) 211-250 (bibliographic data from the reference list of arXiv:1101.1869; I did not open the paper itself).
* G. Seregin, A certain necessary condition of potential blow up for Navier-Stokes equations, Comm. Math. Phys. 312 (2012) 833-845, arXiv:1104.3615 (abstract and Theorem 1.1 read; Springer record read).
* G. Seregin, Necessary conditions of potential blow up for Navier-Stokes equations, arXiv:1101.1869 (scaling (1.11), bounds (1.5), (1.8) read).
* E. Ramírez and B. Protas, The Ladyzhenskaya-Prodi-Serrin conditions and the search for extreme behavior in 3D Navier-Stokes flows, arXiv:2604.13338 (abstract read).
* OpenAI, On the Navier-Stokes Millennium Prize Problem, 8 September 2026, https://openai.com/index/navier-stokes-solution/ (page read).
* A. Bastounis, F. Circelli and A. C. Hansen, Navier-Stokes lost in translation - Why Lean verification of AI autoformalisation does not guarantee correct natural language proofs, arXiv:2610.08144 (abstract read).
* L. Alpöge and T. Buckmaster, Finite-time blow-up for the Navier-Stokes equations, preprint, version of 20 November 2026, https://github.com/tristanbuckmaster/navier-stokes (abstract and README read).

---

[^ai]: Authored by Steven Hrovat. Prepared with AI assistance.
