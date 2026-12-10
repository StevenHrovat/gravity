# GUID v9 / Poincaré and the SU(N) topological-rigidity extension

*GUID v9 series, paper 7 of 7. Revision 1. Working draft, 2026-12-06. Every result carries a mark. The Lean project is
`guid-v9/poincare-sun` (Lean `v4.34.0`, Mathlib `v4.34.0`, sharing the other folders' Mathlib build). Paths are relative to it.
Sources: D6 `docs/paper/D6/CLAIMS.md` rows 0.24, A.3j, A.3k, A.5i–A.5v, II.4d, II.4g (`repos/d6full`); IM `arsenal/Arsenal/Rigidity.lean`
and `Observable.lean` (commit `6b37eb2`, 2026-11-26); gravity `ProofPhase/ETM/G2Rigidity.lean` and `docs/unified/G2-SP2-RIGIDITY.md`
(commit `d0593d0`, 2026-11-26). Local working copy, not pushed anywhere.*

**Marks.** **[Lean]** machine-checked here, standard axioms only. **[external]** a theorem proved by others (or a paper-level
surgery computation), used only as a named hypothesis. **[classical]** textbook mathematics, not formalised here. **[open]** not
proved by anyone. **[checked locally]** what this project verified on the box.

## What this paper is, and is not

* **The 3-manifold Poincaré conjecture is solved**, by Perelman (Ricci flow with surgery, 2002–2003; accepted; Clay prize 2010).
  It is the **external anchor** of this paper: stated (`PoincareStatement`, `Perelman`), **not reproved**, and **no Clay claim is
  made**. Nothing here adds to Perelman's theorem.
* **The "extension to SU(N)" is NOT an extension of the 3-manifold Poincaré conjecture.** It is a **topological-rigidity** statement
  about the compact Lie groups as manifolds: their *structure set* `S^top` in surgery theory, and whether their self-homotopy-
  equivalences act transitively on it (the Kreck–Lueck criterion, arXiv `math/0509238`, Thm 1.1 — their word is "Borel"; D6 and this
  paper say "rigid"). "Strongly rigid" is the stronger `|S^top| = 1`. This is a different question from Poincaré, in different
  dimensions (SU(3) is an 8-manifold, Sp(2) a 10-manifold, G2 a 14-manifold), and it is stated as exactly that.
* **This proves no new case of rigidity.** Every rigidity *fact* about an actual Lie group is a named `[external]` (a published
  theorem or a paper-level surgery computation) or an `[open]` step. The only machine-checked mathematics (`[Lean]`) is the abstract
  one-box rigidity machinery and the elementary `ZMod 2` content — see §6, the honest real-vs-stated split.

**Plug in here.** Gives: (a) Perelman's statement as the anchor, in Lean, used as a named external; (b) the rigidity one-box
machinery (box, DMP-completeness, the scale certificate, the two-presentation datum) re-proved from Mathlib, standard axioms
**[Lean]**; (c) the SU(N) dichotomy (rigid for `N ≤ 3`, not rigid for even `N ≥ 4`) assembled from named external inputs, with odd
`N ≥ 5` as the open step **[Lean]** from the hypotheses; (d) the G2 card: rigid iff its box is DMP-complete iff its normal invariant
is onto `ZMod 2`, from the surgery external, with G2's unconditional rigidity the open step; (e) **the circularity of the one-box
restatement, proved as a theorem**: the "one assumption" is at least as strong as the rigidity it concludes. Needs: Mathlib; the
copied core D6 form-layer (`ProofPhase/`, from gravity `d0593d0`, 6 files, unchanged) for the `OpenStep` / `External` / `Problem`
slots.

## 0. What closed, in one table

| # | Claim | Mark | Where |
|---|---|---|---|
| p9.1 | **Perelman's theorem is the anchor**: the 3-manifold Poincaré conjecture (topological form) is stated and used as a named external; not reproved, no Clay claim | **[external]** | `V9POINCARE/Statements.lean`, `PoincareStatement`, `Perelman`, `poincare_of_perelman` |
| p9.2 | The rigidity box carries exactly the rigidity question: DMP-complete from the start **iff** the manifold is rigid (both directions) | **[Lean]** (adapted from IM) | `RigidityData.box_complete_iff` |
| p9.3 | Two presentations with a normal invariant `η : E → ZMod 2`: rigid **iff** `η` is onto | **[Lean]** | `twoPoint_rigid_iff` |
| p9.4 | The test has content: a non-rigid datum exists, so the box is not vacuously complete | **[Lean]** | `exists_not_rigid` |
| p9.5 | Rigid from the shared gate (the "one assumption", X.64, a named `OpenStep`); a non-rigid manifold refutes the sharing | **[Lean]** from the named hypothesis | `RigidityData.rigid_of_shared`, `not_shared_of_not_rigid` |
| p9.6 | **The one-box restatement decides nothing**: the card's open step (`Rigid`) is *equivalent* to its conclusion (the box is DMP-complete) | **[Lean]** | `Card.card_open_iff_concl` |
| p9.7 | **The circularity (D6 0.24, A.5u)**: against the rigidity box itself, the "one assumption" (shared gate) holds **iff** the manifold is rigid — the assumption is at least as strong as the rigidity it concludes, and does not decide it | **[Lean]** | `RigidityData.sharing_iff_rigid_selfBox`, `Card.card_sharing_iff_rigid`, `sharing_implies_rigid` |
| p9.8 | The card in D6's form-layer shape (`ProofPhase.API.Problem`): input a rigidity datum; open step `Rigid`; conclusion the box is DMP-complete; proof `box_complete_iff` | **[Lean]** | `Card.problem` |
| p9.9 | **G2**: rigid **iff** its box is DMP-complete, from the surgery external (Kreck–Lueck Thm 1.1 with `|S^top(G2)| = 2`, A.5p) | **[Lean]** from the external | `Card.g2_rigid_iff_complete` |
| p9.10 | G2 rigid from the one assumption (the DMP corollary as the next layer's named hypothesis, never an axiom); falsifiable at G2 | **[Lean]** from external + open step | `Card.g2_rigid_of_one_assumption`, `g2_not_shared_of_not_rigid` |
| p9.11 | **SU(N) dichotomy**: from the external structure-set computations, SU(N) rigid for `N ≤ 3`, not rigid for even `N ≥ 4` | **[Lean]** from the externals | `Card.suN_dichotomy` |
| p9.12 | **Sp(2) = Spin(5) is strongly rigid** (`|S^top| = 1`), so rigid; stated external | **[external]** (A.5j); **[Lean]** the implication | `Card.Sp2StronglyRigid`, `sp2_rigid` |
| p9.13 | Dependency map: 103 declarations, every one on `propext`, `Classical.choice`, `Quot.sound` at most; `restsOn` empty everywhere; open and external statements appear only as hypotheses (`hypsOn`) | **[Lean]** (checker output) | `V9POINCARE/DepMap.lean`, `depmap.log` |
| p9.14 | Dependency DAG (theorem layer): 51 nodes, 142 direct edges, 73 after transitive reduction, 69 implied by longer paths; networkx agrees | **[Lean]** export + script | `scripts/ExportDAG.lean`, `scripts/layer.py`, `dag/CHAIN.md` |
| p9.15 | **Poincaré for SU(3)** (N = 3, 8-manifold): closed smooth/topological manifolds homotopy equivalent to SU(3) are diffeo/homeo to it — SU(3) rigid | **[external]** | Wang, arXiv `1810.08478v1`, Thm 1.1 & Cor 1.2 (A.3j) |
| p9.16 | N = 2 (S³ = SU(2)): rigid by Perelman + TOP = DIFF in dim 3; N = 1 (point): rigid | **[external]/[classical]** | A.3j, A.3k |
| p9.17 | Even `N ≥ 4`: SU(N) is **not** rigid (`H^8(SU(N);ℚ) ≠ 0` below the top degree gives homotopy-equivalent manifolds with `p₂ ≠ 0`); the surgery sketch is complete for even N | **[external]** (paper-level surgery) | A.3j; `Card.SUNNotRigidEvenGe4` |
| p9.18 | **Odd `N ≥ 5`**: the surgery obstruction in `L = ℤ` vanishing is still to be shown — SU(N) rigidity there is open | **[open]** | A.3j, A.3k; `Card.SUNOddGe5Open` |
| p9.19 | G2 has exactly two topological structures (`|S^top(G2)| = 2`): the surgery computation, checked two ways | **[external]** (paper-level surgery; A.5p) | `docs/unified/G2-SP2-RIGIDITY.md` 2 |
| p9.20 | **G2's unconditional rigidity**: whether the fake `X` of A.5p is homeomorphic to G2 (equivalently, whether some element of `π₁₄(G2)` carries `ν²` on the 8-cell) | **[open]** | A.5r; `Card.G2Rigidity` |

## 1. Perelman as the anchor (p9.1)

`PoincareStatement` (`Statements.lean`) is the topological 3-manifold Poincaré conjecture in the form Mathlib can state: every simply
connected, compact Hausdorff manifold charted on `ℝ³` (closed) is homeomorphic to `S³` (copied verbatim from IM
`Arsenal.Problems.PoincareStatement`). `Perelman` wraps it in the `External` slot with its source; `poincare_of_perelman` is the one
line that uses it. Perelman's proof is accepted and prize-awarded; it is not formalised in Lean, so it enters only as a named
hypothesis. **This paper adds nothing to it.** The SU(N) material below lives in other dimensions and is a different (rigidity)
question; calling it "Poincaré for SU(N)" (D6 A.3j) is a name for the rigidity statement, not a claim about the 3-sphere.

## 2. Rigidity as a one-box test (p9.2–p9.8)

The machinery is re-proved from Mathlib in one namespace (`Rigidity.lean`), adapted from IM `Arsenal.Rotation` + `Arsenal.Rigidity`
(not imported, so the whole paper rests on the three standard axioms and nothing of IM's heavier tree). A `RigidityData` is a finite
structure set `P`, the manifold `base ∈ P`, and self-equivalences `E` acting by `act`. `Rigid` means the action is transitive on `P`
(Kreck–Lueck). The **rigidity box** ticks once per presentation; its gate factor is `0` when the presentation is reached from `base`
by a self-equivalence and `1` otherwise; its marker is the fixed claim "rigid". `box_complete_iff` proves the box is DMP-complete iff
the manifold is rigid — a faithful restatement, in both directions.

The **card** (`Card.problem`) is written in D6's form-layer shape (`ProofPhase.API.Problem`): input a rigidity datum, open step
`Rigid`, conclusion "the box is DMP-complete", proof `box_complete_iff`. Because that `iff` runs both ways, `card_open_iff_concl`
records the key fact: **the open step and the conclusion are equivalent**. The restatement moves the whole claim into one step and
settles none of it — D6's own finding (0.24, II.4d), here as a theorem.

## 3. The circularity, proved (p9.7)

D6 0.24 says of the one-box test: "in Lean the sharing it assumes is at least as strong as the rigidity, so the one assumption does
not decide it." This paper makes that a result, not a caveat.

* `rigid_of_shared`: if the rigidity box shares the gate with a certified box (the "one assumption", X.64, a named `OpenStep`), the
  manifold is rigid. So the assumption **implies** the conclusion (`sharing_implies_rigid`).
* `sharing_iff_rigid_selfBox` / `card_sharing_iff_rigid`: take the certified box to be the rigidity box itself. Then the sharing
  assumption holds **iff** the manifold is rigid (`←` is `sharedGate_self`; `→` is `rigid_of_shared`). The assumption is therefore
  *logically equivalent* to the conclusion in that case: assuming it is assuming the result.

So the one-box picture is honest and pleasant — the zero-ring "box with no outside", every presentation seen through the gate — but it
carries no proof of rigidity. A card is closed only by a proof of its statement (here, by the surgery computations below, or by the
open steps).

## 4. The SU(N) dichotomy and Sp(2) (p9.11–p9.19)

The actual Lie groups are not objects Mathlib `v4.34.0` can carry as manifolds (no structure sets, no surgery L-groups), so every
fact about them is an `External` or `OpenStep` Prop with its source, and `suN_dichotomy` assembles them:

* **`N ≤ 3`: rigid** `[external]`. N = 3 is Wang, arXiv `1810.08478`, Thm 1.1 & Cor 1.2 (verified from the arXiv source:
  closed smooth 8-manifolds homotopy equivalent to SU(3) are diffeomorphic to it; all such topological manifolds are smoothable and
  homeomorphism = homotopy equivalence). N = 2 is S³ = SU(2), rigid by Perelman + TOP = DIFF in dim 3. N = 1 is a point.
* **Even `N ≥ 4`: not rigid** `[external]`, a paper-level surgery computation (`H^8(SU(N);ℚ) ≠ 0` below the top degree yields closed
  manifolds homotopy equivalent to SU(N) with `p₂ ≠ 0`, hence not homeomorphic to the parallelisable SU(N); A.3j, complete for even N).
* **Odd `N ≥ 5`: open** `[open]` (`SUNOddGe5Open`). The surgery obstruction in `L = ℤ` has not been shown to vanish. This is a named,
  genuine open step.
* **Sp(2) = Spin(5): strongly rigid** `[external]` (A.5j). Its topological structure set is a point (`|S^top| = 1`; the surgery
  obstruction is the Kervaire invariant, an iso onto `L₁₀`; `L₁₁ = 0`). `sp2_rigid` derives ordinary rigidity from `Subsingleton P`.
  The smooth refinement uses `Θ₁₀ = ℤ/6` (Kervaire–Milnor) and is noted, not formalised.

Kreck–Lueck `math/0509238` Thm 1.1 (the surgery criterion for Borel/strongly Borel manifolds) was verified from the arXiv source and
is the criterion `Rigid` / `Subsingleton P` abstract.

## 5. G2 (p9.9, p9.10, p9.19, p9.20)

G2 (a 14-manifold) has `|S^top(G2)| = 2` (A.5p, a paper-level surgery computation, external), so it is the two-presentation datum with
its self-equivalences acting through a normal invariant `η : E → ZMod 2`. The surgery input `G2Surgery` names Kreck–Lueck Thm 1.1 with
that two-element set: "G2 rigid iff `η` onto". Then:

* `g2_rigid_iff_complete`: G2 rigid iff its box is DMP-complete (via `box_complete_iff` and `twoPoint_rigid_iff`).
* `g2_rigid_of_one_assumption`: G2 rigid from the shared gate (the DMP corollary as the next layer's named `OpenStep`, never an axiom),
  with `g2_not_shared_of_not_rigid` the falsifiability.
* `G2Rigidity` / `g2_rigid_of_openStep`: **G2's unconditional rigidity (A.5r) is the genuine open step**. The surgery external only
  *identifies* it with `η` being onto; whether `η` is onto (equivalently, whether some element of `π₁₄(G2)` carries `ν²` on the 8-cell
  stably) is the open topological computation. Nothing here discharges it.

## 6. Honest real-vs-stated assessment

The genuine machine-checked content of this paper is **abstract**:

* `box_complete_iff`, `twoPoint_rigid_iff`, `exists_not_rigid`, the scale certificate, and the circularity theorems are all about
  `RigidityData`, `Box`, and `ZMod 2`. They are real Mathlib theorems with no free-parameter slack: `twoPoint_rigid_iff` in
  particular is an exact `ZMod 2` statement.
* Everything about **actual** manifolds — Perelman's theorem, SU(3) rigidity, even-`N` non-rigidity, Sp(2), `|S^top(G2)| = 2`, and
  the "G2 rigid iff `η` onto" identification — enters only as an `External` or `OpenStep` whose Prop is tied to the real topology
  **by its source string, not by a Mathlib definition** (Mathlib `v4.34.0` has no structure sets). In `G2Surgery (E η G2Rigid)`,
  `G2Rigid` is a free `Prop` parameter; the Lean content is the plumbing `G2Rigid ↔ Surjective η ↔ box complete`, not a proof that
  `G2Rigid` is really "G2 is topologically rigid". This is the same kind of untied-data gap found and reported in the other v9 cards
  (YM's free cost function, BSD's untied prime counts). Here it is intrinsic — surgery theory is not formalisable in this Mathlib —
  so it is reported, not "fixed": the paper's claims about Lie groups are exactly as strong as their external sources, no stronger.

**Vacuity checks.** (a) The rigidity box is not self-marked: its marker is the claim "rigid", not a reading of the gate, so
`box_complete_iff` has content (`selfMarked_complete` is the vacuous case it avoids; `exists_not_rigid` exhibits a non-complete datum).
(b) No free cost/parameter makes the card trivially complete: the one place a free `Prop` appears (`G2Rigid`) is flagged above and the
two-point content that avoids it (`twoPoint_rigid_iff`) is isolated.

## 7. Notes on D6 (no copied file is changed; notes only)

* **Framing to keep straight (not a D6 error).** D6 labels the rigidity result "Poincaré for SU(N)" (A.3j). That name must not be read
  as an extension of the 3-manifold conjecture; it is topological rigidity in dimensions 8, 10, 14. D6 0.24 and A.3j are careful about
  this; downstream summaries should keep the word "rigidity".
* **The circularity is already D6's position** (0.24, A.5t, A.5u): the one assumption is at least as strong as the rigidity. This paper
  confirms it in Lean (`card_sharing_iff_rigid`) rather than correcting D6.
* **Terminology.** Kreck–Lueck say "Borel" / "strongly Borel"; D6 says "rigid" / "strongly rigid". They coincide for the simply
  connected groups here (`π₁ = 0`), so the paraphrase is sound, but a reference line pinning it would help (`math/0509238` Thm 1.1).
* **Smooth vs topological.** A.5j and A.5p mix TOP and DIFF results. The Lean here is category-agnostic (abstract structure sets); the
  distinctions (`Θ₁₀ = ℤ/6`, `Θ₁₄ = ℤ/2`, inertia groups) live only in the prose, labelled, as in D6.
* **Pin the sources.** D6 cites Wang via "v1 read; journal version not checked" and Kreck–Lueck by arXiv number. Both were re-read from
  arXiv here and match; a committed citation (Wang `1810.08478v1`, Kreck–Lueck `math/0509238v1`) is advisable.

## 8. Open, named exactly

* `V9POINCARE.Card.G2Rigidity E η` — G2 is rigid (A.5r) **[open]** (p9.20).
* `V9POINCARE.Card.SUNOddGe5Open suN` — the surgery obstruction in `L = ℤ` for odd `N ≥ 5` (A.3j, A.3k) **[open]** (p9.18).
* External, not open (proved by others / paper-level surgery, not in Mathlib): `Perelman`, `SUNRigidLe3` (Wang; p9.15),
  `SUNNotRigidEvenGe4` (p9.17), `Sp2StronglyRigid` (A.5j; p9.12), `G2Surgery` (A.5p + Kreck–Lueck; p9.9).
* Not claimed: any new case of rigidity; any formalisation of a structure set in Mathlib; any extension of, or Clay claim about, the
  3-manifold Poincaré conjecture.

## 9. Reproduce

`./check.sh` (about 20 s once built): rebuilds, writes `depmap.log` (restsOn/hypsOn/axioms), exports `dag/`, reduces, writes
`dag/CHAIN.md`, and greps the sources for `sorry`/`axiom`/`native_decide`. Axiom spot-check: `axioms.log`. No numerics (see
`numerics/README.md`): the claims are structure-set counts and surgery-obstruction vanishing, which a box run cannot meaningfully
estimate.
