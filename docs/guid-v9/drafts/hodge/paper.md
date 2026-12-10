# GUID v9 / Hodge: the Hodge conjecture as one submodule inclusion, and why current Lean can state it but not tie it to a variety

*GUID v9 series, paper 6 of 7. Revision 1. Working draft, 2026-12-06. Every result carries a mark. The Lean project is
`guid-v9/hodge` (Lean `v4.34.0`, Mathlib `v4.34.0`, as the other v9 folders; Mathlib shared with `guid-v9/yang-mills`).
Paths are relative to it. D6 references: Part VIII (`docs/paper/D6/draft/08-part-VIII-hodge.md`), claims `VIII.0a`–`VIII.8a`.
Copied D6 Lean: `ProofPhase/Unified/HodgeLinear.lean`, `ProofPhase/Unified/HodgeAPI.lean` (from gravity `d0593d0`, unchanged)
and the form-layer core (`ProofPhase/API.lean`, `ProofPhase/Unified/{Ledger,Encoder,Transport}.lean`,
`ProofPhase/ETM/{Machine,RunSys}.lean`, identical to the GRH folder's copies). Local working copy, not pushed anywhere.*

**Marks.** **[Lean]** machine-checked here, standard axioms only. **[external]** a theorem proved by others, used only as a
named hypothesis. **[classical]** textbook mathematics, not formalised here. **[open]** not proved by anyone.
**[checked locally]** what this project verified on the box. **[reading]** the owner's interpretation, not a theorem.

**What this paper is not.** It is **not** a proof of the Hodge conjecture, nor of any case not already classical, and it
makes **no Clay claim.** More than any other paper in the series, its honest headline is a negative one: **the Hodge
conjecture cannot, today, be stated in Lean as a statement about a variety at all.** Mathlib `v4.34.0` has no Hodge theory,
no Hodge decomposition, no de Rham / singular comparison, no Chow groups, and no cycle class map; it has only a bare
`AlgebraicGeometry.AlgebraicCycle` (locally-finite-support functions on a scheme) with nothing connecting it to
cohomology. formal-conjectures `main` has **no merged Hodge entry** (unlike ERH for the GRH paper and weak BSD for the BSD
paper), though several open PRs already state Hodge over real smooth projective varieties (#5538, #5585, #5609, #9162). So the conjecture can be written only as an abstract inclusion of two submodules of a free `ℚ`-module, in one
`OpenStep` slot. For a *faithfully built* input that slot is exactly the Hodge conjecture; but nothing in Lean forces an
input to be faithful, and that is the central caveat of this paper (section 2).

**Plug in here.** Gives: (a) an honest faithfulness audit of D6's Hodge Lean — is it the real conjecture, and where it is
free rather than tied (section 1); (b) the card as a proved tautology, a worked **vacuity** example in the YM/BSD shape,
and a partial **fix** that pins the describable side to Deligne's definition **[Lean]** (section 2); (c) everything Mathlib
can actually prove here — Lefschetz (1,1) for divisors, hard Lefschetz to curves, the positivity (Cauchy–Schwarz), the
failure of the integral version, the finite-field positivity column — each resting on named `External` slots **[Lean]**
(section 3); (d) the v9 card with the open step named exactly (section 4); (e) the dependency map and DAG (section 5); (f)
the known results and the two standard counterexamples with verified citations (section 7); (g) D6 notes (section 8); (h) a
blunt real-vs-stated assessment (section 9). Needs: the copied D6 modules (unchanged); no network, no numerics.

## 0. What closed, and what did not, in one table

| # | Claim | Mark | Where |
|---|---|---|---|
| h9.1 | formal-conjectures `main` has **no merged** Hodge conjecture file (`Millennium/` holds only PvsNP, BSD, RiemannHypothesis, NavierStokes, Poincare at `590d934`); there is no *accepted* formalisation yet, but open PRs #5538, #5585, #5609 and #9162 already state Hodge over real projective varieties, so this is not virgin ground | **[checked locally]** | section 1 |
| h9.2 | Mathlib `v4.34.0` has `AlgebraicGeometry.AlgebraicCycle` but **no** cycle class map, Chow group, Hodge decomposition, Kaehler package, or de Rham/singular comparison; so `H^{2p}(X,ℚ)`, the `(p,p)` classes and the cycle class are not expressible as objects of a variety | **[checked locally]** | section 1 |
| h9.3 | D6's Hodge card states the conjecture as `hodge ≤ alg` on a **free** `ℚ`-module with two **free** submodules; `HodgeInclusion i = HodgeConjecture i` (definitional) | **[Lean]** | `V9Hodge/Statements.lean`, `hodgeInclusion_eq_conjecture` |
| h9.4 | The card is a tautology: given the `External` `alg ≤ hodge`, the conclusion `hodge = alg` is equivalent to the open step `hodge ≤ alg` | **[Lean]** | `concl_iff_open` |
| h9.5 | **Vacuity**: the card proves `hodge = alg` for `vacuousInput` (`V=ℚ`, `hodge=alg=⊤`), an input that is the cohomology of no variety; a reader taking this as "Hodge verified" is misled, exactly as with BSD's invented prime counts | **[Lean]** | `vacuousInput`, `vacuous_open`, `vacuous_concl` |
| h9.6 | The card is **not** unsound: with `alg=⊥` the open step `⊤ ≤ ⊥` is false and cannot be proved; the vacuity is that a *true* conclusion here carries no geometric information | **[Lean]** | `open_step_is_a_real_constraint` |
| h9.7 | **Partial fix**: tying the describable side to Deligne's circle definition (`FaithfulPos`) turns the Hodge–Riemann positivity from an `External` into a **proved** fact; positivity on algebraic classes then needs no Hodge–Riemann slot | **[Lean]** | `FaithfulPos`, `FaithfulPos.toPosInput`, `faithful_alg_pos` |
| h9.8 | **Lefschetz (1,1)**: the open step holds for divisors (`p=1`), from the exponential sequence and the Hodge decomposition as `External` slots, the chase in Lean | **[Lean]** from named hypotheses | `divisor_case` |
| h9.9 | **Hard Lefschetz**: the open step transfers to curves (degree `2n-2`) | **[Lean]** from named hypotheses | `curve_case` |
| h9.10 | **The integral Hodge conjecture is false**: a torsion non-algebraic class (Atiyah–Hirzebruch) refutes the integral version, so "describable" must mean rational | **[Lean]** from the named counterexample | `integral_false` |
| h9.11 | **Positivity (Hodge standard conjecture, char 0)**: `Q` is positive definite on algebraic classes, and Cauchy–Schwarz (the encoder bound) holds there | **[Lean]** from the Hodge–Riemann slot | `alg_pos`, `alg_cs` |
| h9.12 | **GRH column**: over `F_q` the open step `StandardHodge` gives `|μ|²=q^w`; for curves the Hodge index theorem fills it and Weil's bound `|N-(q+1)| ≤ 2g√q` is unconditional | **[Lean]** from named hypotheses | `Card.weil_concl_of_open`, `Card.curve_weil_bound` |
| h9.13 | The v9 card: input = free rational cohomology with Hodge and algebraic classes; open step = `HodgeConjecture` (`hodge ≤ alg`); conclusion = `hodge = alg`; the conjecture enters only as a hypothesis | **[Lean]** | `V9Hodge/Card.lean`, `card`, `HodgeOpen`, `concl_of_open` |
| h9.14 | Dependency map: 43 declarations, every one on `propext`, `Classical.choice`, `Quot.sound` only; `restsOn` empty everywhere; the open steps (`HodgeConjecture`, `StandardHodge`) and `External` appear only under `hypsOn` | **[Lean]** (checker output) | `V9Hodge/DepMap.lean`, `depmap.log` |
| h9.15 | Dependency DAG: 169 nodes, 801 edges, 265 after reduction; theorem layer 83 nodes, 217 edges, 128 reduced; networkx agrees | **[Lean]** export + script | `scripts/ExportDAG.lean`, `dag/CHAIN.md` |
| h9.16 | The Hodge conjecture for `p ≥ 2` in general (first open case: `H^4` of fourfolds) | **[open]** | section 9 |
| h9.17 | Grothendieck's standard conjecture of Hodge type over `F_q` (`StandardHodge`), i.e. a positivity route to RH over finite fields beyond surfaces | **[open]** | section 9 |
| h9.18 | The integral Hodge conjecture (Atiyah–Hirzebruch 1962; Kollár 1990) and the general/non-projective Hodge statements | **[external, false]** | section 7 |

## 1. Is the statement faithful? What D6's Lean actually says, and the Mathlib gap

**The real statement** (Deligne's Clay description) **[classical]**. Let `X` be a smooth projective variety over `ℂ`. A
Hodge class is an element of `H^{2p}(X, ℚ)` whose image in `H^{2p}(X, ℂ)` lies in `H^{p,p}`. The Hodge conjecture: every
Hodge class is a `ℚ`-linear combination of classes of algebraic subvarieties of codimension `p`.

**What a faithful formalisation would need, and what Mathlib has.** To state this about a variety one needs: (i) the
rational cohomology `H^{2p}(X, ℚ)` of `X(ℂ)` — singular cohomology of the analytification; (ii) the Hodge decomposition
`H^k(X, ℂ) = ⊕ H^{p,q}` and the `(p,p)` condition — Hodge theory of a Kaehler/projective manifold; (iii) the group of
algebraic cycles modulo rational equivalence (Chow) and (iv) the cycle class map `CH^p(X) → H^{2p}(X, ℚ)` landing in Hodge
classes. **Mathlib `v4.34.0` has none of (i)–(iv) in usable form.** A search of the shared Mathlib finds: singular homology
(`AlgebraicTopology/SingularHomology/Basic.lean`) but not the comparison with a variety's coherent cohomology; a brand-new
`AlgebraicGeometry/AlgebraicCycle/Basic.lean` (Giles 2026) defining `AlgebraicCycle X R := Function.locallyFinsupp X R`, a
free group on points with pushforward — **but no cycle class map, no rational equivalence to cohomology, and no link to a
Hodge structure**; no Hodge decomposition; no Kaehler geometry; no de Rham theorem for manifolds. **[checked locally]**

**Consequence (h9.2).** `H^{2p}(X,ℚ)`, "the `(p,p)` classes", and "the class of a subvariety" cannot be written as objects
attached to a variety. This is a sharper gap than in the GRH and BSD papers: there, the open step is phrased over a genuine
Mathlib object (`dedekindZeta K`, the elliptic-curve `L`-function), so the statement is tied even though the theorem is
open. Here there is no such object to tie to.

**What D6 did, and whether it is faithful** (`ProofPhase/Unified/HodgeAPI.lean`, namespace `ProofPhase.API.Hodge`;
copied unchanged). D6 takes the only route Mathlib allows: it makes the whole geometric setting a **free parameter**. Its
`Input` is a bare `ℚ`-module `V` with two bare submodules `hodge`, `alg` and one `External` (`alg ≤ hodge`). Its open step
`HodgeConjecture i` is the inclusion `i.hodge ≤ i.alg`, and the card concludes `i.hodge = i.alg`.

* **Faithful in shape.** For an input where `V`, `hodge`, `alg` *are* the cohomology, the Hodge classes and the span of
  cycle classes of a real variety, the inclusion `hodge ≤ alg` **is** exactly the Hodge conjecture, and nothing is hidden:
  `V9Hodge.hodgeInclusion_eq_conjecture` records `HodgeInclusion i = HodgeConjecture i` definitionally (h9.3). This is
  honest in the same sense as GRH's and BSD's cards: the conjecture is literally the `OpenStep`, not something proved.
* **Not tied.** But the input is free: Lean cannot check that a given `Input` comes from any variety, because the objects
  that would witness it do not exist in Mathlib. So the statement is **schematic** — "for these two abstract submodules,
  one is inside the other" — and a reader must supply the geometry by hand and on trust. That is the faithfulness limit,
  and it is the thing to watch, exactly as YM's free cost function and BSD's untied prime counts were.

**Verdict.** D6's Hodge Lean is an *honest statement of the shape* of the conjecture, with the conjecture itself in one
slot and no over-claim in its prose (VIII.0d says "this part proves no case not already known"). It is **not** a
formalisation of the Hodge conjecture about any variety, and in current Mathlib it cannot be. The next section shows the
concrete failure mode of a free input and the partial repair.

## 2. The card is a tautology; the vacuity; the partial fix

**Tautology (h9.4).** `concl_iff_open`: given the `External` `alg ≤ hodge`, `hodge = alg ↔ hodge ≤ alg`. The card adds no
mathematics — its conclusion is antisymmetry applied to the open step. (The Hodge analogue of the GRH/BSD finding that a
card restates its conclusion.)

**The vacuity (h9.5), in the YM/BSD shape.** Because `Input` is free, we can feed the card a setting with no geometry:

```
def vacuousInput : Input := { V := ℚ, hodge := ⊤, alg := ⊤, alg_le := le_refl ⊤ }
theorem vacuous_concl : problem.Concl vacuousInput        -- hodge = alg, proved
```

`vacuous_concl` is a genuine Lean theorem: the card "proves the Hodge conjecture" for `V = ℚ` with `hodge = alg = ⊤`. This
is the cohomology of no variety; the statement says nothing. The parallel is exact: YM's `YMOneBox` accepted a free cost
function; BSD's ledger card, with invented prime counts, "proved" a nonzero `L`-value even for `37a1` where that is false.
Here the misuse is subtler because the card is sound — see next — but the lesson is the same: **a conclusion from a free
input carries no information about the object it names.**

**Not unsound (h9.6).** The vacuity is not that the card can be driven to a falsehood. `open_step_is_a_real_constraint`
proves `¬ ((⊤ : Submodule ℚ ℚ) ≤ ⊥)`: an input with `hodge = ⊤`, `alg = ⊥` has an *unprovable* open step, so the card
cannot conclude. The open step is a real constraint; what is vacuous is the geometric *meaning* of a true conclusion when
the input is unconstrained.

**The partial fix (h9.7), in BSD's shape.** BSD's fix was to require the data to come from the actual object. The analogue
here is to require the input to carry its tie to geometry. The `alg` side and the space `V` cannot be tied (no cycle class
map in Mathlib), but the **describable** side can be pinned to Deligne's definition of a Hodge class: a vector fixed by the
circle action of a polarised Hodge structure (`PolHS` in `HodgeLinear`). `FaithfulPos` bundles an `Input` with a real
`PolHS` model `P`, an injection `ι : V → VR`, and the condition that `ι` carries `hodge` into `P.hodge` (the charge-0
vectors). Then `FaithfulPos.toPosInput` **discharges the Hodge–Riemann `External` by a Lean proof** (`hr_of_polHS`,
ultimately `PolHS.hodge_pos`): positivity on Hodge classes is no longer assumed. `faithful_alg_pos` is positive-definiteness
on algebraic classes with **no** Hodge–Riemann slot — one classical input replaced by a theorem. This is a real, if partial,
improvement: it anchors the describable side to the genuine `(p,p) =` charge-0 definition. It does **not** close the gap
(the `PolHS` model of a real variety still needs Hodge theory to construct, and `alg`/`V` stay free), and the open step
`hodge ≤ alg` stays open for faithful inputs too.

## 3. What is genuinely proved (each rests on named `External` slots, never axioms)

All **[Lean]**, standard axioms only (section 5). None of it proves a statement about a variety; each result says what the
linear algebra gives from named classical hypotheses. These are the honest, real contributions.

* **Lefschetz (1,1) for divisors (h9.8).** `divisor_case : problem.Open D.toInput`. For `p = 1` the open step is a
  theorem, from two `External` slots — the exponential sequence (exactness at `H^2`) and the Hodge decomposition (a
  rational `(1,1)` class has an integral multiple with no `(0,2)` part) — and a diagram chase proved in Lean
  (`lefschetz11`, `rational_descent`). This is a faithful reduction of the known `p = 1` case to named classical facts.
* **Hard Lefschetz to curves (h9.9).** `curve_case` transfers the conclusion to degree `2n-2` along an isomorphism of
  Hodge structures (`transfer`). Together these give the classical range: `p = 1`, `p = n-1`, hence dimension `≤ 3`.
* **The integral version is false (h9.10).** `integral_false`: from an `External` asserting a torsion non-algebraic class
  (Atiyah–Hirzebruch), the integral Hodge statement fails, because every torsion class would be forced algebraic
  (`integral_needs_torsion`). This is why "describable" must mean *rational* — a real constraint on the statement.
* **Positivity (h9.11).** `alg_pos`, `alg_cs`: the polarisation is positive definite on algebraic classes (they are Hodge
  classes, where the Hodge–Riemann slot applies), and Cauchy–Schwarz holds there. Over `ℂ` this positivity — Grothendieck's
  standard conjecture of Hodge type — is a theorem; in the card it enters as the `hr` slot (or is discharged by the fix,
  h9.7). The same `cs_of_nonneg` is the encoder bound of the Yang–Mills paper: one moving part shared across problems.
* **The GRH column (h9.12).** Over `F_q`, `weil_concl_of_open` gives `|μ|² = q^w` for every Frobenius eigenvalue from the
  open step `StandardHodge` (a positive form on which Frobenius is a similitude of ratio `q^w`). For a curve the open step
  is the Hodge index theorem on `C × C`, which is classical; `curve_weil_bound` then gives Weil's bound
  `|N-(q+1)| ≤ 2g√q` **unconditionally**. These belong to the GRH column (they reuse the same positivity); Hodge's own open
  step is the first row.

## 4. The v9 card, open step named exactly

`V9Hodge.Card.card := problem` (D6's card, unchanged). Input: a free rational cohomology space with its Hodge and
algebraic classes. **Open step, named exactly:** `HodgeOpen i = HodgeConjecture i`, the inclusion `i.hodge ≤ i.alg`
— **[open]** for codimension `p ≥ 2`, a theorem for `p = 1` (`card_divisor`) and `p = n-1` (`card_curve`).
Conclusion: `i.hodge = i.alg`. The conjecture enters the development only as a hypothesis: `concl_of_open (i) (h :
HodgeConjecture i) : card.Concl i`, and `depmap.log` shows `HodgeConjecture` under `hypsOn` and never in `restsOn`
(h9.14). The Weil/finite-field card is `weilCard`, open step `StandardHodge` (`StandardHodgeOpen`), also entering only as a
hypothesis (`weil_concl_of_open`).

## 5. Dependency map and DAG

`V9Hodge/DepMap.lean` runs two checks at build time (`depmap.log`): **`restsOn`** (every reached `sorry`, every `native`,
every axiom beyond the three standard ones) — **empty for all 43 declarations**; and **`hypsOn`** (named hypotheses in a
statement's binders) — the open steps `HodgeConjecture`, `StandardHodge` and the labels `OpenStep`, `External` appear here
and only here (h9.14). Every declaration's axiom set is exactly `{propext, Classical.choice, Quot.sound}`. `ExportDAG.lean`
writes the full graph (169 nodes, 801 edges), `reduce.py` the transitive reduction (265 edges; networkx agrees), and
`layer.py` the theorem layer (83 nodes, 217 edges, 128 after reduction) in `dag/CHAIN.md` (h9.15).

## 6. Numerics

**None, and that is the honest state.** The Hodge conjecture has no cheap, meaningful numerical check: there is no finite
object whose computation would bear on `H^4` of a fourfold, and the pieces that are computable (intersection numbers on a
surface) are already the inputs to the proved curve bound, not a test of anything open. So, unlike the GRH paper (a
convention-checking zero scan) or the BSD paper (ranks and `Ш` on test curves), this paper ships **no** numerics
deliberately. Any "numerical Hodge check" would either recompute a known case or quietly assume the conjecture.

## 7. Known results and counterexamples (verified citations; unverified ones marked)

**Known (towards the conjecture).**
* `p = 1`, divisors: **Lefschetz (1,1)** (Lefschetz 1924; sheaf proof Kodaira–Spencer 1953). Holds even integrally.
  **[classical, verified]**
* `p = n-1`, curves: hard Lefschetz. Hence **dimension ≤ 3** in full. **[classical, verified]**
* Abelian varieties whose Hodge ring is generated by divisors (Mattuck; Tankeev for simple of prime dimension); cubic
  fourfolds (Zucker); some Fermat hypersurfaces (Shioda). **[external, recalled — standard, not re-derived]**
* Abelian fourfolds of Weil type: Markman (arXiv 2502.03415, 2509.23403), Floccari–Fu (2504.13607),
  van Geemen–Rapagnetta (2607.18341). **[external, UNVERIFIED — D6's arXiv ids, not opened or checked here; treat as
  claimed]**

**Counterexamples to over-strong variants** (these are the ones the paper must state exactly).
* **Integral Hodge conjecture is FALSE.** Atiyah–Hirzebruch, *Analytic cycles on complex manifolds*, Topology **1**
  (1962), 25–45: torsion classes in `H^{2k}(X,ℤ)`, `k ≥ 2`, that are not algebraic (dimension ≥ 7). Non-torsion failures:
  Kollár (Trento examples, 1990/92). Cobordism interpretation: Totaro (1997). Threefold examples: Benoist–Ottem (2018).
  This is why the conjecture is stated over `ℚ`. **[external, verified via arXiv 1802.01845 and math/0403254]**
* **General (non-projective Kaehler) Hodge statement is FALSE.** On a general complex torus there are Hodge classes with too
  few analytic subvarieties (Zucker 1977); Voisin (2002) showed even Chern classes of coherent sheaves do not suffice.
  Projectivity is part of the hypothesis. **[external, recalled — standard]**
* **Grothendieck's correction to the *generalized* Hodge conjecture.** Hodge's original "general Hodge conjecture" (on the
  coniveau/level filtration) is false as stated; Grothendieck, *Hodge's general conjecture is false for a trivial reason*,
  Topology **8** (1969), 299–303, gave the corrected form (the coniveau filtration is the arithmetic/`Nᵖ` filtration, not
  the naive Hodge-level one). The amended statement is the one now called the generalized Hodge conjecture. **[external,
  verified — the title and journal are standard; the paper itself not re-read here]**

## 8. Notes on D6 (no copied file is changed; notes only)

* **Honest card, free input.** VIII.2/VIII.3 are accurate: the card "adds no mathematics", the content is in the slot, and
  nothing is an axiom. The one thing the prose underplays is that the input is entirely free — Part VIII reads as though
  `Input` were the cohomology of a variety, when in Lean it is an arbitrary `ℚ`-module. Our section 2 (`vacuousInput`) makes
  that concrete. Suggested wording: "the input is a free model; faithfulness to a variety is assumed, not checked, because
  Mathlib has no cycle class map."
* **`AlgebraicCycle` now exists in Mathlib.** VIII.3.7's "far" list says Chow groups and the cycle class map are out of
  reach. As of `v4.34.0` a bare `AlgebraicGeometry.AlgebraicCycle` exists (no cycle class map yet). A concrete next target
  is a lemma tying `AlgebraicCycle X ℚ` (modulo rational equivalence) to a submodule of a cohomology model — still far, but
  the cycle group itself is no longer absent.
* **The `StandardHodge` slot is genuinely open; the curve row is not.** VIII.2's table is right that `curveCard`/`curve_open`
  are unconditional (Hodge index theorem), while `weilCard`/`StandardHodge` over `F_q` is open. Worth stating in VIII.1.4
  that the curve bound is a *theorem* in the Lean, not conditional, to avoid the reader lumping it with the open positivity.
* **No stale "solved" claim.** Unlike the GRH part (which mislabeled RH as open in places), Part VIII's status lines match
  the literature: `p ≥ 2` open, integral false, generalized needs Grothendieck's correction. No correction needed there.

## 9. Open, named exactly — and an honest real-vs-stated assessment

**Open (named).**
* `ProofPhase.API.Hodge.HodgeConjecture i` (= `V9Hodge.Card.HodgeOpen i`, `i.hodge ≤ i.alg`) for codimension `p ≥ 2`
  **[open]** (h9.16). First open case: `H^4` of fourfolds.
* `ProofPhase.API.Hodge.StandardHodge` over `F_q` (Grothendieck's standard conjecture of Hodge type; a positivity route to
  RH over finite fields beyond surfaces) **[open]** (h9.17).
* Not claimed: any new case of Hodge, any tie of the card to a variety, any Clay claim.

**How much is real vs. stated-only (the blunt version).**
* **Real [Lean] content:** the linear algebra and diagram chases — Cauchy–Schwarz on a nonnegative form, the Hodge index
  inequality, Weil's curve bound from the index property, the Lefschetz (1,1) chase, the hard-Lefschetz transfer, the
  integral-version refutation, and the fix that discharges the Hodge–Riemann slot from the circle model. All of this is
  genuine, machine-checked, standard-axioms-only mathematics. It reproduces the *skeleton* of the known cases and the
  positivity, and it is faithful to what it claims.
* **Stated-only / assumed:** everything that makes it *about Hodge*. The variety, its cohomology, the `(p,p)` condition and
  the cycle class map are all absent from Mathlib, so they enter as free parameters or `External` slots. The open step
  `hodge ≤ alg` is the real conjecture **only on the promise that the input is geometric**, a promise Lean cannot check.
* **Net.** This is the weakest-tied of the v9 papers, by the nature of the problem, not by looseness in the Lean. GRH and
  BSD state their open step over a real Mathlib object; Hodge cannot, today. The honest one-line summary: **the Hodge
  conjecture can be written in current Lean only as an abstract submodule inclusion; the card around it is a proved
  tautology; the genuinely proved content is classical linear algebra and the known low-codimension cases, each resting on
  named classical hypotheses; and nothing here is, or can yet be, tied to an actual variety.**

## 10. Reproduce

`./check.sh` (about 15 s once Mathlib is built, which is shared from `../yang-mills`): rebuilds, writes `depmap.log`,
exports `dag/`, runs the transitive reduction, writes `dag/CHAIN.md`, and greps the sources for
`sorry`/`axiom`/`native_decide`. The copied D6 Lean is in `ProofPhase/Unified/Hodge{Linear,API}.lean` (unchanged from
gravity `d0593d0`); the v9 work is in `V9Hodge/`. No numerics (section 6). No network needed.
