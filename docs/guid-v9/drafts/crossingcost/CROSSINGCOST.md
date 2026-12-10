# CrossingCost pinned down (2026-12-10, council round 7)

Group: Moin with Claude Opus 5.5 and Gemini 4 Neon as advisors. Tags: **[Lean]** compiled in `CrossingCostExact.lean` (Mathlib v4.34.0, project `ProofPhase`, axioms
`[propext, Classical.choice, Quot.sound]` for every theorem, `axioms-crossingcost.log`); **[classical]** literature (web-checked = I opened the abstract this round;
recalled = from the project's notes or an advisor's memory, not checked); **[numerics]** (none here); **open**. Nothing here proves a lower bound, P vs NP or NP vs coNP.

## 1. What CrossingCost is and where it lives
- Definition: `ProofPhase/Unified/ProofSize.lean` (`docs/mass-gap/formal/ProofPhase/`, copy in `docs/guid-v9/drafts/p-vs-np/ProofPhase/`):
  `CrossingCost R θ b := ∀ P, R P → ∃ Q : ℕ → Finset Line, Q 0 ⊆ P ∧ (∀ i < b, |Q (i+1)| ≤ (1−θ)|Q i|) ∧ (Q b).Nonempty`.
  It is the P vs NP card's one named hypothesis (`API/NP.lean`; paper D6 V.10a, V.4.10, X.64; consolidation paper `os:np`).
- `LiftCPConst G c` (`ProofPhase/Proof/LiftingNP.lean`): for one fixed gadget `G` (bits `a`, `b`, output `g`), every CNF `F` without empty clause and `¬WD F w ∅`, every CP
  refutation `P` of `F ∘ G` (axioms counted as lines) has `exp(c(w+1)) ≤ |P|`. `constGadget_crossingCost` (Lean, project): `LiftCPConst` gives `CrossingCost` for lifted formulas.
- The earlier remark "CrossingCost fails on XOR" is a mix-up: the project states that what fails for XOR is `LiftCPConst` (D6 V.4.11, via Dadush–Tiwari; [classical], recalled, not re-derived here, not in Lean).

## 2. Lean results of this round (the bullets are [Lean]; remarks marked [classical] or open inside them are not formalised) (`CrossingCostExact.lean`, from `docs/guid-v9/drafts/p-vs-np`: `lake env lean ../crossingcost/CrossingCostExact.lean`)
- `crossingCost_iff_pow` (`k ≥ 2`): `CrossingCost R (1 − 1/k) b ↔ ∀ P, R P → k^b ≤ |P|`. **Exact** at `θ = 1 − 1/k`: there CrossingCost is nothing but a size lower bound (the project had `θ = 1/2`, and the two directions in different forms). For other `θ` only the one direction below is proved; "no content beyond size" for general `θ` is expected (with a rounded threshold), not proved.
- `pow_le_card_of_crossingCost` (`θ ≤ 1`): `CrossingCost R θ b → 1 ≤ (1−θ)^b |P|`, i.e. `|P| ≥ (1−θ)^{−b}` for `θ < 1` (for `θ = 1` and `b ≥ 1` the hypothesis is contradictory; the comparison with `np_instance`'s `e^{θ b}` uses `1−θ ≤ e^{−θ}`, elementary, not in the file). [classical, Neon] For non-integer `1/(1−θ)` the integer rounding makes CrossingCost itself stronger than this bound; not formalised.
- `liftCPConst_of_nonpos`: `LiftCPConst G c` holds for every gadget when `c ≤ 0`; `c > 0` is load-bearing.
- `le_log_of_liftCPConst`: `LiftCPConst G c` and any CP refutation `P` of any lifted `F ∘ G` (`F` without empty clause) give `c ≤ log |P|` (width `w = 0` is always allowed).
- `not_liftCPConst_of_refutes_unit`: if the lift of the **satisfiable** formula `{{¬x}}` has any CP refutation `P`, then `LiftCPConst G c` is false for every `c > 0` (a satisfiable `F` has `¬WD F w ∅` at every `w`, while `|P|` is fixed).
  `not_liftCPConst_degenerate`: such a `P` exists for the gadget with `a = b = 0` and `g ≡ true` (the empty clause is an axiom of the lift), so `LiftCPConst G0 c` is false for all `c > 0`.
- Not formalised: that for `a + b > 0` and `g ≡ true` a refutation of the lift exists (follows from CP completeness, or a resolution-to-CP simulation; [classical], expected, no Lean here), and that `g` nonconstant makes the lift of a satisfiable `F` satisfiable (so no refutation exists).
  The case `g ≡ false` (symmetric, with `{{x}}`) is not written out. The reading "a usable gadget has `g` nonconstant" is a natural requirement, not a theorem: Lean covers only `a = b = 0`, `g ≡ true`.

## 3. What is known around it [classical]
- Pudlák 1997, exponential lower bounds for cutting planes via monotone interpolation (J. Symb. Logic; web-checked: title and abstract). So "CrossingCost for CP on *some* family" is **not open**; only specific families are.
- Garg–Goos–Kamath–Sokolov, *Monotone circuit lower bounds from resolution* (STOC 2018; Theory of Computing 16 (2020)); web-checked: index gadget `m = n^Δ`, CP length `n^{Ω(w)}` for the lifted formula (their Cor. 3.4). This is the project's `LiftCP` (gadget size poly(n), bound `n^{Ω(w)} = exp(Ω(w log n))`), not `LiftCPConst`.
- Dadush–Tiwari, *On the Complexity of Branching Proofs* (CCC 2020): Tseitin formulas have quasi-polynomial-size CP refutations (web-checked abstract). The step from there to "`LiftCPConst` fails for XOR" (the lift of a Tseitin formula by XOR is again a Tseitin-type formula) is the project's recalled argument, not re-derived.
- Both advisors: constant-size gadget lifting for CP is open (recalled). Reading, **open** (unchecked): `LiftCPConst G c` for a gadget with linear-width `k`-CNFs would give `2^{Ω(N)}` CP lower bounds for an explicit `O(1)`-CNF in `N` variables (Neon, recalled; whether that beats the known bounds was not checked).

## 4. The open question, as a theorem to be proved
Clean form (both advisors; Neon: the "nonconstant" clause is expected to be redundant, since a constant `g` should falsify `LiftCPConst`, which Lean shows only for `a = b = 0`): **does there exist a constant-size gadget `G` with `g` nonconstant and `c > 0` such that `LiftCPConst G c`?** open.
A substantive route named by Opus (not attempted): restriction transfer, `LiftCPConst G c → LiftCPConst G' c` when `G` is `G'` with some inputs fixed (so a no-go for a gadget passes to all its restrictions, e.g. XOR to the identity gadget) [classical idea, open as Lean]. My estimate: days of Lean (restriction of CP refutations against `comp`); Opus and Neon each said so in call 2 after seeing it.
Named by Neon, not attempted: PHP_n refutations in CP (Cook–Coullard–Turán, recalled [classical]) with the Ben-Sasson–Wigderson width bound ([classical], recalled; the project cites it in `Proof/Dag.lean`), to rule out the identity gadget; Opus judged it not worth it (identity was never expected to work).

## 5. Verdict
No step that fits a single time-boxed pass is both substantive and new: the substantive candidates (restriction transfer, PHP no-go, Tseitin/XOR, interpolation) are each estimated at days of Lean and none was attempted. Restriction transfer may be a routine idea in the literature rather than new (Opus, call 3); I did not check. The Lean cleanup above removes the real-analysis detour (`CrossingCost` ⇔ size bound exactly), shows `c > 0` is load-bearing for `LiftCPConst` and that a gadget with `g ≡ true` and no inputs is excluded (a general non-degenerate `g` condition is not proved), and leaves the open step where it was.
Suggested wording for X.7k (the "nonconstant output" clause is optional clarity and probably redundant; not applied, no paper edit; the "nonconstant" clause rests on Lean only for the degenerate case, otherwise on expected classical reasoning): "a constant `c > 0` and a constant-size gadget with nonconstant output such that `LiftCPConst G c` holds".

## Files
`CrossingCostExact.lean`, `axioms-crossingcost.log` (force-added; `*.log` is gitignored under `docs/guid-v9/`). Council record: StevenHrovat/council, `2026-12-10-round7-crossingcost.md`.
