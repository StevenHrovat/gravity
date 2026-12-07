# GUID v9: The Critical-Strip Statement of GRH for All Dirichlet Characters, and ERH Beyond Dirichlet Factorization

Steven Hrovat[^ai]

*GUID v9 series, standalone paper. Revision 5, 2026-12-07 (Europe/Berlin). The accompanying Lean project is this directory
(`guid-v9/grh`; Lean `v4.34.0`, Mathlib `v4.34.0`). Formal-conjectures contributions are those of
[PR #9593](https://github.com/google-deepmind/formal-conjectures/pull/9593) and the branch offered in
[issue #9628](https://github.com/google-deepmind/formal-conjectures/issues/9628), built on that repository's toolchain
(Lean `4.33.1`).*

## Abstract

We state, in one Lean file, the Riemann Hypothesis (RH) and the Generalized Riemann Hypothesis (GRH) for Dirichlet
L-functions as accepted by Mathlib and by google-deepmind/formal-conjectures, together with the external Lean proof of both, and we
prove every provable relation between those statements. Against the formal-conjectures statement of the Extended Riemann
Hypothesis (ERH, tagged `research open` there) we prove: ERH for `ℚ` is exactly RH (and is not vacuous); ERH for any number
field `K` whose Dedekind zeta function is a finite product of Dirichlet L-functions follows from the external Dirichlet
statement; and GRH for primitive characters implies the critical-strip statement for **all** characters, while the
primitivity restriction cannot be dropped from the main statement. This is the **proved floor**. The paper has exactly
**one named open step**, framed as a `Prop`: `ERHBeyond K`, ERH for number fields `K` whose Dedekind zeta function has no
Dirichlet factorization.

## What this paper is not

It is **not** a proof of RH, of GRH, or of ERH, and it makes **no Clay claim**. RH and GRH for Dirichlet L-functions are
theorems of others (Levent Alpoge, working with Claude, Lean, 2026-11-20; section 1). We did not prove them and did not rebuild
their proof; they enter here only as a named hypothesis (`DirichletLZerosOnLine`), cited and never re-proved. Nothing here
proves ERH for any `K ≠ ℚ`. The open step `ERHBeyond K` is **not** reduced by this paper: by `erh_all_iff` it is, taken over
all `K` and given the external statement, equivalent to ERH itself. The paper names the open part; it does not shrink it.

**Marks.** **[Lean]** machine-checked in this project, standard axioms only. **[Lean-FC]** machine-checked in the
formal-conjectures contributions (section 2), standard axioms only unless stated. **[external]** a theorem proved by others, used
only as a named hypothesis. **[classical]** textbook mathematics, not formalised here. **[numerical]** computed, not a proof.
**[open]** not proved by anyone. **[checked locally]** verified on our machine.

## 0. Results at a glance

**Proved floor.**

| # | Claim | Mark | Where |
|---|---|---|---|
| F1 | Mathlib's `RiemannHypothesis`, and GRH for every Dirichlet L-function in the strip (all moduli, primitive or not), are proved in Lean by others | **[external]** | section 1 |
| F2 | The single-file edition builds with Lean `4.35.0`, and `#print axioms` of `riemannHypothesis` and of `New.grh` (the core from which both `riemannHypothesis` and `LFunction_eq_zero_re` are derived) gives `[propext, Classical.choice, Quot.sound]` only, no `sorryAx` | **[checked locally]** | section 1 |
| F3 | The external `RiemannZetaZerosOnLine` is Mathlib's `RiemannHypothesis` (definitional) | **[Lean]** | `riemannZetaZerosOnLine_iff` |
| F4 | Off the strip the only zeros of `ζ` are the trivial ones; so RH ⇔ RH on the open strip | **[Lean]** | `trivial_of_zero_of_re_nonpos`, `rh_iff_rhStrip` |
| F5 | The external Dirichlet statement, its nonvanishing form (by the functional-equation mirror), and formal-conjectures' GRH each imply Mathlib's RH | **[Lean]** | `rh_of_dirichletLZerosOnLine`, `rh_of_nonvanishingRightOfHalf`, `rh_of_fcgrh` |
| F6 | formal-conjectures' test `GRH.implies_riemannHypothesis` (GRH at `χ = 1` mod `1` ⇔ RH), reproved | **[Lean]** | `fcgrh_one_iff_rh` |
| F7 | **GRH for primitive characters ⇒ the strip statement for every character** (imprimitive Euler factors do not vanish for `Re s > 0`) | **[Lean]**, **[Lean-FC]** | `primitive_of_fcgrh`, `dirichlet_of_primitive`, `dirichlet_of_fcgrh`; FC `variants.strip_of_primitive` |
| F8 | **Primitivity is load-bearing in the main statement:** for the trivial character mod 2, `L(χ,s) = (1 − 2^{-s}) ζ(s)` vanishes at `s = 2πi / log 2`, which is not in `trivialZeros χ` and has real part `0` | **[Lean-FC]** | FC `variants.not_primitive`, `LFunction_one_two_eq_zero` |
| F9 | A Dedekind zeta continuation in formal-conjectures' sense is unique on `ℂ \ {1}` (the claim in its docstring) | **[Lean]**, **[Lean-FC]** | `isDedekindZeta_unique`; FC `eqOn_compl_one_of_eqOn_re_gt_one` |
| F10 | `ℚ` has exactly one ideal of each norm; `dedekindZeta ℚ = ζ` on `Re s > 1`; `ζ` is a continuation, so ERH for `ℚ` is not vacuous | **[Lean]**, **[Lean-FC]** | `card_ideal_rat`, `dedekindZeta_rat`, `isDedekindZeta_rat`; FC `isDedekindZeta_riemannZeta` |
| F11 | **ERH for `ℚ` ⇔ Mathlib's RH** | **[Lean]**, **[Lean-FC]** | `erh_rat_iff_rh`; FC `variants.rat_iff_riemannHypothesis` |
| F12 | **Reduction:** if `ζ_K` is a finite product of Dirichlet L-functions on `Re s > 1` (`DirichletFactorization K`), the external Dirichlet statement gives ERH for `K`; `ℚ` factorizes | **[Lean]** from the named hypothesis | `erh_of_factorization`, `dirichletFactorization_rat` |
| F13 | **The v9 card:** input = a number field and the external Dirichlet statement; open step = `ERHBeyond K`; conclusion = formal-conjectures' ERH for `K`; at `ℚ` the open step holds; ERH for all `K` ⇔ the open step at all `K` | **[Lean]** | `V9GRH/Card.lean`: `problem`, `openStep_rat`, `erh_rat_of_external`, `erh_all_iff` |
| F14 | Masullo's route restated: the gap at every width is the line (`onLine_iff_gap`); for `ζ` it is RH; for every Dirichlet L-function it is the external statement; for every Dedekind continuation it is ERH(K); when `ζ_K` has no Dirichlet factorization it is exactly `ERHBeyond K` | **[Lean]** | `V9GRH/Masullo.lean` (section 5) |
| F15 | Dependency map of the project: standard axioms on every `V9GRH` declaration, `restsOn` empty, external and open statements only as hypotheses | **[Lean]** (checker output, recorded; key theorems re-checked 2026-12-07) | `depmap.log`, section 7 |
| F16 | 54 low zeros (`0 < t < 30`) of `ζ` and five Dirichlet L-functions found on `Re s = 1/2` to working precision; `Z[i]` ideal counts match `1 * χ_{-4}` up to 3000 | **[numerical]** | section 6 |

**Classical, not formalised (a named formalisation target, not an open step).**

| # | Claim | Mark | Where |
|---|---|---|---|
| C1 | `ζ_K = ∏_{χ ∈ X} L(s, χ)` for `K` the field of a group `X` of Dirichlet characters; by Kronecker–Weber this is every abelian `K`. For quadratic `K`: `ζ_K = ζ · L(χ_D)` | **[classical]** (Washington, Thm 4.3), not in Mathlib | sections 2 and 4 |
| C2 | Hence, for abelian `K`: the factorization (C1) plus the external statement (F1) gives ERH for `K` via F12. In formal-conjectures this is stated, not proved (`isAbelianGalois`, `research solved`, statement-only) | **[classical]** + **[external]**; no Lean proof here | section 2 |

**The one open step.**

| # | Claim | Mark |
|---|---|---|
| **O1** | `ERHBeyond K`: ERH for every number field `K` where `ζ_K` is not a finite product of Dirichlet L-functions (for non-abelian `K`, the product runs over Artin L-functions, whose holomorphy is itself open) | **[open]**, framed as the `Prop` `V9GRH.Card.ERHBeyond K` |

## 1. The status of RH and Dirichlet GRH, and what was checked here

**What is cited.** Levent Alpoge, with Claude, released on 2026-11-20 a Lean 4 proof of RH and of GRH for Dirichlet
L-functions (note: `alpo.ge/remark.pdf`; the note says "I believe I have, working with Claude, discovered a proof"). Five headline
theorems are stated in `src/Main.lean` of the community repository `leanprover-community/riemann-hypothesis`:
`riemannHypothesis` (Mathlib's `RiemannHypothesis`), `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`,
`LFunction_eq_zero_re` (every zero of `L(χ,s)` with `0 < Re s < 1` has `Re s = 1/2`, every modulus, primitive or not) and
`LFunction_eq_zero_re_of_isPrimitive`.

**What was certified, and by whom.** The Lean FRO and Mathlib Initiative joint statement (2026-11-21) certifies **the statement
and proof of the Riemann Hypothesis** (Mathlib's `RiemannHypothesis`); it does **not** name, and does not certify, Dirichlet GRH.
The verification report of Andrew Sutherland (MIT; `math.mit.edu/~drew/grh/`, last updated 2026-11-27) covers the five headline
theorems: the published source compiles, the five theorems depend only on `propext`, `Classical.choice`, `Quot.sound`, several
independent kernels accept the export, and `lake comparator` confirms the five statements. Tao's 2026-11-20 blog post (Appendix B)
describes the proof, on very initial analysis, as appearing "to use the full power of modern developments on the Langlands program
and arithmetic geometry". Luke Sernau published a shorter version on 2026-11-25 (`lsernau/grh-lean`, commit `72fead102f66…`); the
community repository's `main` is based on its readable edition. The Alpoge note expects the Extended Riemann Hypothesis "with more
time"; that is an expectation of the author, not a result.

**Checked locally, static.** The single-file edition `ManyLineRH.lean` (163,876 lines, SHA-256
`6e63b95dab1862708caf18f077bc675a93e625af6218f2351be4b2cbd3db5add`, re-verified 2026-12-07), from
`riemann-hypothesis-minimal` at commit `f7c8579` (a fork of `1337isnot1337/riemann-hypothesis-minimal`), is the compact edition
concatenated into one file. Static read: no `sorry`, `axiom`, `opaque`, `implemented_by`, `@[extern]`, `native_decide`, `unsafe`,
`csimp`, `debug.*`, `addDecl`, `macro_rules`/`elab_rules`/`syntax`. The only metaprogram is `RHSingleFile.freshCaches` (clears two
elaboration caches; adds no declaration). The four plain `Prop`s (lines 57 to 70) are explicit statements over Mathlib's
`riemannZeta` and `DirichletCharacter.LFunction`; `riemannHypothesis : RiemannHypothesis` (line 163866) is Mathlib's own
definition; no Mathlib name is shadowed.

**Checked locally, built and axiom-checked, 2026-12-06.** The file was built with Lean `4.35.0` (Mathlib `56a0058`):
`Build completed successfully (9048 jobs)`, exit 0, 43,028 s wall-clock on a shared machine (started 06:11, finished about
18:09 Europe/Berlin), producing `ManyLineRH.olean`. The axiom check at 18:14 Europe/Berlin (`import ManyLineRH`, then
`#print axioms`) printed:

    'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
    'New.grh' depends on axioms: [propext, Classical.choice, Quot.sound]

Both theorems are one-line consequences of the same core: `riemannHypothesis := New.zeta_zeros_on_line New.grh` and
`LFunction_eq_zero_re := New.zeros_on_line New.grh` (lines 163866 and 163872). **No `sorryAx`.** The other four headline theorems were not
printed individually in this run; they were printed for the compact edition on 2026-12-03 with the same three axioms, and by
Sutherland for the published source. The build directory was not retained; the log, the check file and its output are kept in
`evidence/` (`moi28_outcome.txt`, `moi28_print_axioms.lean`, `moi28_axioms.out`). This check says the file *as built* rests on
standard axioms only; it does not re-derive that the statements match Mathlib's, which is what the comparator checks above address.

**Consequence for this paper.** RH and Dirichlet GRH enter only as named hypotheses (`External` slot), never as axioms. Their
statements are copied word for word (`V9GRH/Statements.lean`, from `ManyLineRH.lean` lines 57 to 70), and every link between
them and the accepted statements is proved here (F3 to F7).

## 2. The formal-conjectures contributions that carry this content

The Lean content of this paper that is offered to formal-conjectures is in two packages, recorded as diffs alongside the project
and not changed for this revision. **Status as checked 2026-12-07 (Europe/Berlin):**

* **PR [#9593](https://github.com/google-deepmind/formal-conjectures/pull/9593)**, "feat(Millennium/RiemannHypothesis): prove ERH
  for ℚ is RH, and add the abelian case". Open, mergeable, no review or comment yet; head `72c5d7c`; CLA check passed.
* **Issue [#9628](https://github.com/google-deepmind/formal-conjectures/issues/9628)**, "GRH: add the critical-strip statement for all Dirichlet
  characters, and a test that primitivity is needed". Open, no comments. It offers a small PR, which has **not** been opened; the
  verified local branch is recorded with the project.

| Lean declaration (formal-conjectures) | Source | Counterpart in `V9GRH` |
|---|---|---|
| `ERH.extended_riemann_hypothesis.variants.rat_iff_riemannHypothesis` (`test`, proved) | #9593 | `erh_rat_iff_rh` |
| `ERH.isDedekindZeta_riemannZeta` (`test`, proved): `IsDedekindZeta ℚ riemannZeta`, so ERH for `ℚ` is not vacuous | #9593 | `isDedekindZeta_rat` |
| `card_ideal_rat`, `dedekindZeta_rat` (FormalConjecturesForMathlib) | #9593 | same names |
| `eqOn_compl_one_of_eqOn_re_gt_one` (identity theorem on `ℂ \ {1}`) | #9593 | `isDedekindZeta_unique` |
| `riemannZeta_trivial_of_re_nonpos` | #9593 | `trivial_of_zero_of_re_nonpos` |
| `ERH.extended_riemann_hypothesis.variants.isAbelianGalois` (`research solved`, statement only; cites Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer, 1997, Thm 4.3) | #9593 | not proved here; `erh_of_factorization` is the Lean half (C2) |
| `GRH.generalized_riemann_hypothesis.variants.strip` (`research solved`, statement only) | #9628 (local branch) | statement of `DirichletLZerosOnLine` |
| `variants.strip_of_primitive` (`test`, proved), `DirichletCharacter.LFunction_primitiveCharacter_eq_zero` | #9628 (local branch) | `dirichlet_of_primitive`, `dirichlet_of_fcgrh` |
| `variants.not_primitive` (`test`, proved), `DirichletCharacter.LFunction_one_two_eq_zero` | #9628 (local branch) | none (F8 is **[Lean-FC]** only) |

The two developments (the formal-conjectures files and `V9GRH`) were written separately, on two toolchains, from the same
mathematics; this paper claims they state the same results, not that the proofs coincide. **Checks recorded for the packages:**
`lake --wfail build` of the touched targets, the copyright-header script, and `#print axioms` on every new declaration:
`[propext, Classical.choice, Quot.sound]`, except `isAbelianGalois`, which also has `sorryAx` as expected for a
statement-only theorem. For the #9628 package the `strip` statement likewise has `sorryAx`, and its four proved companions
(two lemmas, two tests) do not. On 2026-12-07 the `V9GRH` counterparts `erh_rat_iff_rh`, `erh_of_factorization`,
`isDedekindZeta_rat`, `isDedekindZeta_unique`, `dirichlet_of_fcgrh`, `Card.erh_all_iff` and `Card.openStep_rat` were
re-checked: `[propext, Classical.choice, Quot.sound]` each.

**The statements as they stand upstream.** On formal-conjectures `main` (checked 2026-12-07, `599cfdf`),
`RiemannHypothesis.riemannHypothesis` and `GRH.generalized_riemann_hypothesis` (primitive characters, `trivialZeros` excluded) are
`research solved`, linked to `leanprover-community/riemann-hypothesis` at the pinned commit `d27f71347abceb76cd37dc8a5fccbe556ec2be90`,
and `ERH.extended_riemann_hypothesis` is `research open` for every number field.

## 3. The statements and relations (`V9GRH/Statements.lean`, `V9GRH/Relations.lean`)

**Statements.** Copied, with sources: Mathlib's `RiemannHypothesis` (used as is); formal-conjectures' `GRH.trivialZeros` and the
statement of `GRH.generalized_riemann_hypothesis` as the `Prop` `FCGRH`, `ERH.IsDedekindZeta`, `ERH.ExtendedRiemannHypothesis`
(with formal-conjectures' own decidability instance for `χ.Odd`); the external `RiemannZetaZerosOnLine`,
`DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`. New: `RHStrip`, a stepping stone proved equivalent to RH.

**A note on ERH.** formal-conjectures' ERH quantifies over continuations `Z`, because Mathlib's `dedekindZeta` is only the series.
Mathlib does not contain the analytic continuation of `ζ_K` for any `K`, so for `K ≠ ℚ` no `Z` is known to Lean, and the statement
would be vacuously provable if none existed. Mathematically one exists, so this is not a loophole, but it means a Lean proof of
ERH for `K` must in practice construct the continuation first. For `ℚ` we exhibit it (F10).

**Relations.**

* **RH, full and strip (F4).** For `Re s ≤ 0`, `s ≠ 0`, put `w = 1 − s`. Mathlib's functional equation gives
  `ζ(s) = 2 (2π)^{-w} Γ(w) cos(πw/2) ζ(w)` with `ζ(w) ≠ 0` (`Re w ≥ 1`) and `Γ(w) ≠ 0`, so `cos(πw/2) = 0`, `w = 2k + 1`
  with `k ≥ 1`, and `s = −2k` is trivial. `ζ(0) = −1/2`.
* **Mirror (F5).** A strip zero left of `1/2` gives the zero `1 − s` right of `1/2`; so the external nonvanishing form alone gives RH.
* **Primitive suffices (F7).** `L(χ, s) = L(χ*, s) ∏_{p | N} (1 − χ*(p) p^{-s})` (Mathlib, `LFunction_changeLevel`), and
  `|χ*(p) p^{-s}| ≤ p^{-Re s} < 1` for `Re s > 0`. Trivial zeros are non-positive integers, so none lies in the strip.
* **Primitivity cannot be dropped (F8).** For the trivial character mod 2, `L(χ,s) = (1 − 2^{-s}) ζ(s)` (Mathlib,
  `LFunctionTrivChar_eq_mul_riemannZeta`) and `2^{-s} = 1` at `s = 2πi / log 2`, a point with `Re s = 0` that is not a trivial zero. The restriction to
  `0 < Re s < 1` in the strip statement is what makes it true for imprimitive `χ`.
* **ERH, uniqueness and `ℚ` (F9 to F11).** Identity theorem on the connected set `ℂ \ {1}`, from agreement on `Re s > 1`. Ideals of
  `𝓞 ℚ ≅ ℤ` of norm `n` are exactly `(n)` (`Int.ideal_span_absNorm_eq_self`). ERH for `ℚ` ⇒ RH uses F4 and non-vanishing for `Re s ≥ 1`; RH ⇒ ERH for `ℚ` uses uniqueness of the continuation.
* **The reduction (F12).** A finite product of Dirichlet L-functions is holomorphic off `1`, so by uniqueness it is the continuation; a strip
  zero is a zero of one factor; the external statement puts it on the line.

## 4. The card (`V9GRH/Card.lean`): proved floor, one open step

Input: a number field `K` and the external `DirichletLZerosOnLine` (`External` slot). **Open step, exactly:**

    ERHBeyond K := OpenStep "ERH where zeta_K is not a finite product of Dirichlet L-functions"
                     (¬ DirichletFactorization K → ExtendedRiemannHypothesis K)

Conclusion: `ExtendedRiemannHypothesis K` (formal-conjectures). Proved structure: by cases on the factorization. What the card adds is the proved split:

* **(i) `K` with a Dirichlet factorization:** no open step; the external theorem suffices (`erh_of_factorization`). Closed in Lean for `ℚ` (`openStep_rat`, `erh_rat_of_external`).
* **(ii) abelian `K ≠ ℚ`:** the factorization is classical (C1), so the gap in Lean is a **formalisation** target, not a conjecture. A concrete first target: quadratic `K`, `ζ_K = ζ · L(χ_D)` on `Re s > 1`, a Mathlib-sized lemma; with it, `erh_of_factorization` would give ERH for every quadratic field from the external theorem.
* **(iii) the rest (non-abelian `K`):** the single open step `ERHBeyond K`, **[open]**. `ζ_K` is then a product of Artin L-functions, whose holomorphy (Artin's conjecture) is itself open in general. Whether the external method extends there is not examined here.

**Honest weaknesses of the card.** (1) `ERHBeyond K` is *defined* as "ERH for `K` where there is no factorization", so by `erh_all_iff` it is, at all `K` at once,
the whole of ERH; the card names the open part, it does not reduce it. (2) For abelian `K ≠ ℚ`, `DirichletFactorization K` is mathematically true, so
`ERHBeyond K` is mathematically a true implication with a false-looking premise; the Lean gap there is a missing formalisation (class field theory), not a conjecture.
The genuinely open content is therefore non-abelian `K`. (3) For `K ≠ ℚ`, Mathlib has no continuation of `ζ_K`, so a Lean proof of ERH(K) must first construct one (section 3).
(4) The floor is small next to the open part: the proved split is real, but it is a split.

## 5. A prior route: Masullo's trace-formula gap

This is not a second proof of GRH, and not equally valid as one. It is a prior route, restated against this paper's statements, whose one open step is equivalent to the conclusion.

**The draft and the formalization.** Alessandro Maria Masullo, *The Music of the Primes* (draft, 940 pp., released 2026-11-20; unrefereed, with the author's statement that it is unfinished),
claims GRH for the Hecke L-functions of every number field via a trace formula. The open formalization `mccorvie/riemann-masullo` (Apache 2.0) isolates the route's one unproved statement as
`traceFormula_exteriorZeros`: the zeros outside the band `|Re s − 1/2| < α` cancel, for every width `α > 0`. That project proved the gap equivalent to GRH at the trace formula, over every number field
(`introTrace_exterior_cancellation_iff_all_zeros_in_window`, `introTrace_cofinal_exterior_cancellation_iff_critical_line`; its merged pull requests #5853 and #7211). Our Mathlib-only restatement was offered as
[mccorvie/riemann-masullo#7519](https://github.com/mccorvie/riemann-masullo/pull/7519) (open; 18 theorems, standard axioms only, Lean/Mathlib v4.36.0), whose own description says it "adds no mathematics the project lacks".
This project does not import that PR and did not rebuild it.

**The card is circular.** `masullo_gap_iff_grh` says the gap at every width is GRH. So the card "open step gives conclusion" is proved and empty: the named hypothesis carries the whole claim. Widths `α ≥ 1/2` hold for free (`gap_of_half_le`).

**Restated here** (`V9GRH/Masullo.lean`; F14).

* The gap at every width for `ζ` is Mathlib's `RiemannHypothesis` (`masullo_gap_iff_rh`).
* The gap at every width for every Dirichlet L-function is the external `DirichletLZerosOnLine` (`masullo_gap_iff_dirichlet`), so it follows from the external proof (`masullo_gap_of_dirichlet`).
* The gap at every width for every Dedekind zeta continuation of `K` is formal-conjectures' ERH for `K` (`masullo_gap_iff_erh`); for `ℚ` that is RH.
* If `ζ_K` has no Dirichlet factorization, that gap is exactly the card's open step `ERHBeyond K` (`masullo_gap_iff_erhBeyond`).

So this route closes, given the external Dirichlet theorem, the Dirichlet gap; what it leaves is the same open step this paper already names, `ERHBeyond`. Hecke characters are not in Mathlib `v4.34.0` and are not stated in Lean here.

## 6. Numerics (`numerics/lfun_zeros.py`, **[numerical]**)

Zeros of `L(s, χ)` for `ζ`, `χ_{-3}`, `χ_{-4}`, the quadratic and a complex character mod 5, and `χ_8`, with `0 < t < 30`: local minima of `|L(1/2 + it)|`, refined by `findroot` from `Re s = 0.6` (so the line is not built in);
54 zeros, each with `Re s − 1/2` zero to 30 digits and `|L| < 10^{-33}`. First zeros agree with the classical tables (14.1347…, 8.0397…, 6.0209…). The scan is not a completeness check (no Turing method) and says nothing about zeros elsewhere:
it checks conventions, not GRH. The `Z[i]` check confirms the coefficients of `ζ_{Q(i)} = ζ · L(χ_{-4})` up to 3000, the first case of C1, numerically only. Recorded output, not re-run for this revision.

## 7. What is and is not proved

**Proved in Lean, assuming only the named hypothesis `DirichletLZerosOnLine` where indicated** (`V9GRH/Relations.lean`, `Card.lean`, `Masullo.lean`; line numbers as of this revision, Lean sources unchanged since revision 4):

| What | Where |
|---|---|
| `RiemannZetaZerosOnLine ↔ RiemannHypothesis` | `Relations.lean:33` |
| RH ⇔ RH on the open strip | `Relations.lean:118` |
| external Dirichlet statement ⇒ RH; formal-conjectures' GRH ⇒ RH, ⇒ primitive external statement ⇒ all characters | `Relations.lean:122,126,152,161,179,289,311` |
| Dedekind-zeta continuation is unique; `ℚ`'s continuation is `ζ`; ERH(ℚ) ⇔ RH | `Relations.lean:189,235,241,245` |
| **Reduction**: Dirichlet factorization of `ζ_K` + `DirichletLZerosOnLine` ⇒ ERH(K); `ℚ` factorizes | `Relations.lean:258` (def), `:264`, `:278` |
| **Card**: `problem`, `openStep_rat`, `erh_rat_of_external`, `erh_all_iff` | `Card.lean:49,62,65,75` |
| Masullo gap ⇔ RH / Dirichlet statement / ERH(K) / `ERHBeyond K` | `Masullo.lean:72,76,99,111` |

**Dependency map.** `depmap.log` (written 2026-12-06 05:40 Europe/Berlin by `check.sh`): 69 entries (13 are compiler-generated structure machinery for `Card.Input`), 68 on `propext`, `Classical.choice`, `Quot.sound`, and one (`V9GRH.instDecidableOdd`) on `propext`, `Quot.sound`; no `sorryAx`; `restsOn` empty everywhere; the external and open statements appear only as hypotheses (`hypsOn`). Recorded, not re-run for revisions 4–5 (no Lean file changed); the key theorems above were re-checked separately on 2026-12-07. Dependency DAG (`dag/CHAIN.md`): 110 nodes, 272 direct edges, 114 implied by longer paths, 158 after reduction.

**Not proved here:** RH; Dirichlet GRH (external, cited); ERH for any `K ≠ ℚ`; `DirichletFactorization K` for any `K ≠ ℚ` (classical, not in Mathlib); `ERHBeyond K` for any `K`; any new zero-free region; any statement about Hecke or general automorphic L-functions; any Clay statement.

**Positivity.** The card has no inner-product, reflection or intersection-form positivity in its hypotheses (`Card.lean:34-59`; `hypsOn` in `depmap.log`). Weil's explicit-formula positivity is a *consequence of* RH (in the full criterion, equivalent to it), so using it to prove RH or ERH would be circular; it is not used here. We take no position on how the external proof works. One public roadmap (rh-lean-roadmap, 2026-11-21) describes it as a Landau-type positivity step reducing the theorem to a one-sided bound; we have not verified that description against the source.

## 8. Reproduce

`./check.sh` (about 30 s once built) rebuilds, writes `depmap.log`, exports `dag/`, writes `dag/CHAIN.md`, and greps the sources for `sorry`/`axiom`/`native_decide`. Numerics: `python numerics/lfun_zeros.py` (mpmath 1.4.1, about 25 s).
The external proof: the single-file edition documented in section 1 (Lean `4.35.0`; the 2026-12-06 build took 43,028 s on a shared machine), with the axiom-check receipt in `evidence/`. The card scaffolding (`Problem`, `OpenStep`, `External`) is in `ProofPhase/`, bundled with the project and unchanged (Apache 2.0).
The formal-conjectures packages are the diffs of [PR #9593](https://github.com/google-deepmind/formal-conjectures/pull/9593) and the branch offered in [issue #9628](https://github.com/google-deepmind/formal-conjectures/issues/9628); their recorded checks are described in section 2.

## 9. Open questions and next formalisation targets

* **Q1.** Does the external method reach `ERHBeyond K` for non-abelian `K`? Which L-functions does that proof cover? Not examined here.
* **Q2.** Artin holomorphy: for non-abelian `K`, `ζ_K` is a product of Artin L-functions, whose holomorphy is itself open. Is `ERHBeyond K` stateable and checkable without it? (Does the continuation `Z` in `IsDedekindZeta` exist in Lean's world for `K ≠ ℚ` at all? Mathematically yes.)
* **Next formalisation target.** A formal-conjectures statement of `ERHBeyond` as it stands would add a named split, not a smaller conjecture, because `erh_all_iff` makes it equivalent to ERH given the external statement. The first Mathlib-sized target is `DirichletFactorization` for quadratic `K` (`ζ_K = ζ · L(χ_D)` on `Re s > 1`); with it, `erh_of_factorization` would give ERH for every quadratic field from the external theorem.

## Appendix A. Provenance and notes on earlier GUID material (not needed to read this paper)

This paper grew from GUID v8 D6 (Part IV, GRH) and from the IM repository (`Arsenal/GRH.lean`, adapted here, not imported). Two observations about D6, kept for the record; no D6 file is changed:

* D6's GRH card has the open step `ScaleSign`; for finite models of zeta's strip zeros it follows from Mathlib's RH (`d6_open_step_of_rh`), and in the finite model with multiplicity weights it is equivalent to the card's conclusion (`d6_open_iff_concl`), so that card restates its conclusion.
* The labels "(the statement; open)" in D6's `ProofPhase/API/GRH.lean` and `ETM/CardBox.lean` are stale since 2026-11-21: RH is a theorem of others. Likewise the source strings `"…certified by Lean FRO and Mathlib Initiative 2026-11-21"` in `V9GRH/Card.lean` overstate the joint statement for the Dirichlet GRH part (section 1). formal-conjectures now pins the external library at commit `d27f71347abc…` (section 2), while `V9GRH/Statements.lean` and those source strings still name the single-file edition and Lean `4.35.0`. The Lean sources were deliberately not edited in this revision.

## Appendix B. References (each checked against its source, 2026-12-07)

* L. Alpoge, note announcing the Lean proof, 2026-11-20, `https://alpo.ge/remark.pdf` (read: author statement and "with more time" quote).
* Lean FRO and Mathlib Initiative, "Lean verification of the Riemann Hypothesis", joint statement, 2026-11-21, `https://leanprover-community.github.io/blog/posts/riemann-hypothesis/` (read: certifies the Riemann Hypothesis; does not name Dirichlet GRH).
* A. Sutherland, "Verification files for the Lean proof of the Riemann Hypothesis", `https://math.mit.edu/~drew/grh/` (read; page last updated 2026-11-27).
* L. Sernau, `lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207` (2026-11-25; commit exists, author and date confirmed).
* `leanprover-community/riemann-hypothesis`, `README.md` and `src/Main.lean` (five theorems as listed in section 1).
* T. Tao, "Unforced Euler singularity, unforced Navier-Stokes singularity, and the Generalized Riemann Hypothesis", blog post, 2026-11-20, `https://terrytao.wordpress.com/2026/11/20/unforced-euler-singularity-unforced-navier-stokes-singularity-and-the-generalized-riemann-hypothesis/` (quoted phrase read there).
* A. M. Masullo, *The Music of the Primes*, draft, 940 pp., 2026-11-20 (page count and status from `mccorvie/riemann-masullo` README; status as unrefereed draft).
* `mccorvie/riemann-masullo`: pull requests #5853 and #7211 (merged 2026-11-23 and 2026-11-24), #7519 (open).
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83, Springer, New York, 1997, Chapter 4 (pp. 30 to 46), Theorem 4.3: for a group `X` of Dirichlet characters and `K` the associated field, `ζ_K(s) = ∏_{χ∈X} L(s,χ)` (theorem text read in a scan of the book; chapter pages from the Springer table of contents).
* E. Landau, "Ueber einen Satz von Tschebyschef", *Math. Ann.* **61** (1906), 527 to 550 (journal volume year 1906; the roadmap cites 1905). Cited only for the non-negative-coefficients theorem named in the roadmap.
* rh-lean-roadmap, "A Roadmap to the Alpoge–Claude Lean Proof of the Riemann Hypothesis", 2026-11-21, `https://rh-lean-roadmap.github.io/rh-lean-roadmap/`.
* google-deepmind/formal-conjectures: `FormalConjectures/Millennium/RiemannHypothesis.lean` on `main` (`599cfdf`); PR #9593; issue #9628.

[^ai]: Prepared with AI assistance, and reviewed by the author.
