# GUID v9 / BSD: the statement checked, the card cut down to its open step, and a ledger slot that was not tied to its curve

*GUID v9 series, paper 3 of 7 (order of drafting; P vs NP moves to the end). Revision 2 (section 9 and 10 added; sections 0-8 unchanged from revision 1). Working draft, 2026-12-06. Every result carries a
mark. The Lean project is `guid-v9/bsd` (Lean `v4.34.0`, Mathlib `v4.34.0`, as D6's `docs/mass-gap/formal`). Paths are relative to it.
D6 references: Part VII (`07-part-VII-bsd.md`), `CLAIMS.md` rows VII.*. Copied unchanged: IM `arsenal` at `6b37eb2` (`Arsenal/BSD*`,
`Arsenal/R136a1`, `ArsenalCore/R136a1`) and gravity `d0593d0` (`ProofPhase/API`, its core, `Unified/BSDAPI`, `Closures/EulerCurve`).
Compared against google-deepmind/formal-conjectures `590d934` (`FormalConjectures/Millennium/BSD.lean`). Local working copy, not pushed
anywhere.*

**Plug in here.** Gives: (a) a check that D6's (IM's) Lean statement of BSD is the real one: the L-function is Mathlib's, not a free
parameter, no junk value can satisfy it, and it is equivalent to formal-conjectures' `WeakBSD` given Mordell-Weil and modularity
**[Lean]**; (b) a break in D6's ledger card: its prime data are not tied to the curve, so its Goldfeld slot is a false statement for some
inputs, with a Lean proof and the fix **[Lean]**; (c) the BSD card with the known cases (Gross-Zagier-Kolyvagin) moved into named
[external] slots, so the open step is exactly "analytic order `n ≥ 2` gives rank `n`", proved equivalent to BSD under those slots, and
split into its two halves **[Lean]**; (d) four test curves with what Lean can check about them, and a numerical comparison with LMFDB
**[Lean]** + **[numerics]**. Needs: D6 VII.2, VII.3, VII.4 **[Lean]**; the copied modules. Route: the exact route of D6, one cut sharper.

**What this paper is not.** Nothing here proves BSD, or any case of it that was not already known. No Clay claim is made or implied.
The open step `HighOrderBSD` is open; no construction of two or more independent rational points from a zero of order at least two is
known (D6 VII.1.2a), and none is offered. Every known theorem used (modularity, Hasse, Mordell-Weil, Gross-Zagier, Kolyvagin, Goldfeld,
Buhler-Gross-Zagier) is a named **[external]** hypothesis, not proved here and not counted as an open step. Numerics cannot certify a
zero of `L(E, s)`.

*Marks: **[Lean]** = machine-checked here, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `axiom`, no
`native_decide`; **[Lean, copied]** = a D6/IM declaration rebuilt here unchanged; **[build check]** = `#guard`, evaluated at build time, not a
kernel proof; **[numerics]** = PARI/GP output; **[sourced]** = read in a fetched source today (named); **[recalled]** = from memory, not
re-read; **[external]** = a published theorem taken as a hypothesis; **[open]** = not known; **[paper]** = an argument in prose, not in
Lean; **[reading]** = our judgement.*

## 0. What closed, in one table

| # | Claim | Mark | Where |
|---|---|---|---|
| b9.1 | The L-function in D6/IM's statement is Mathlib's `WeierstrassCurve.LSeries`: the Euler product over all primes of the local factors of the *minimal* model (good: `1 − aT + qT²`, multiplicative: `1 ∓ T`, additive: `1`). `IsContinuation W Λ` pins `Λ` to it on a right half-plane, so `Λ` is not a free parameter (unlike D6's `YMOneBox` cost function) | **[Lean]** (definitions read; the pinning is `continuation_unique`) | Mathlib `AlgebraicGeometry/EllipticCurve/LFunction.lean`; `Arsenal/BSD/Analytic.lean` |
| b9.2 | Any two continuations agree near `s = 1`; the analytic rank is well defined | **[Lean, copied]** | `continuation_unique`, `order_welldefined` |
| b9.3 | formal-conjectures' uniqueness of meromorphic continuations, re-proved on v4.34.0 | **[Lean]** | `V9BSD/Faithful.lean`, `FC.HasMeromorphicContinuation.unique` |
| b9.4 | **D6/IM's `BSDStatement W` ⇔ formal-conjectures' `WeakBSD W`**, over any number field, given Mordell-Weil and an entire continuation | **[Lean]** (from two [external] slots) | `bsdStatement_iff_weakBSD`; `hypsOn`: `MordellWeil`, `EntireContinuation` |
| b9.5 | No junk witness: under Mordell-Weil a witness of `BSDStatement` has finite order (so `Λ` is not the junk `0` of a nowhere-convergent `LSeries`); over `ℚ` Hasse alone gives a finite order | **[Lean]** | `bsd_order_ne_top_of_fg`, `order_ne_top_of_hasse_rat` (IM `order_ne_top_rat`) |
| b9.6 | D6 VII.3.5b, "under BSD, E(K) is infinite exactly when `Λ 1 = 0`, no finite generation assumed", is exactly what `existence_line` proves | **[Lean, copied]** | `Arsenal.BSD.existence_line` |
| b9.7 | The unit ledger (`N_p = p`, every step factor `1`) satisfies D6's Hasse-type field and has `Balance 0` | **[Lean]** | `V9BSD/LedgerBreak.lean`, `unitLedger`, `unitLedger_balance_zero` |
| b9.8 | **Break:** in D6's `LedgerInput` with `D = unitLedger`, the Goldfeld slot forces `L(E, 1) ≠ 0` for whatever curve is input | **[Lean]** | `slot_forces_order_zero`, `slot_forces_nonvanishing` |
| b9.9 | **Break:** for a curve with root number `−1` the slot is `False`; 37a1 is such a curve (`ellrootno` = −1, PARI) | **[Lean]** + **[numerics]** | `slot_false_of_rootNumber_neg`; `numerics/pari_check.log` |
| b9.10 | **Fix:** `TiedLedgerInput` (prime data = `ofCurve Wz hH` for an integral model `Wz` of `W`, D6's own `ofCurve`); the ledger card proves BSD from it as before | **[Lean]** | `TiedLedgerInput`, `tied_ledger_bsd` |
| b9.11 | With a continuation, BSD is two bounds: `rank ≤ order` and `order ≤ rank` | **[Lean]** | `V9BSD/Card.lean`, `bsd_iff_bounds` |
| b9.12 | The open step `HighOrderBSD` is its two halves `RankLeOrderHigh` ∧ `PointsFromZero` | **[Lean]** | `highOrder_iff` |
| b9.13 | Modularity, Hasse, GZK and the open step give BSD | **[Lean]** (from named slots) | `bsd_of_card` |
| b9.14 | **The open step is exactly the residue:** given the [external] slots, `BSDStatement W ↔ HighOrderBSD W Λ` | **[Lean]** | `card_iff`, `problem_open_iff` |
| b9.15 | Reductio, broken down: if BSD fails for `W`, some `n ≥ 2` has order exactly `n` and rank `≠ n`; no contradiction is reached | **[Lean]** | `counterexample_shape` |
| b9.16 | The card in D6's form layer; its conclusion is BSD and the existence line, and gives formal-conjectures' `WeakBSD` under Mordell-Weil and an entire continuation | **[Lean]** | `problem`, `existence_line_of_card`, `card_weakBSD` |
| b9.17 | 11a1, 37a1, 389a1, 5077a1: discriminants `−161051, 37, 389, 5077`, elliptic; PARI's saturated generators lie on the curves; traces of 37a1 at `p = 2, 3, 5` | **[Lean]** (kernel, `decide`/`norm_num`) | `V9BSD/Curves.lean` |
| b9.18 | Traces of Frobenius of all four curves at the good primes below 50 equal PARI's `ellap` | **[build check]** | `Curves.lean`, the four `#guard`s |
| b9.19 | Known values fill the open step for 5077a1 at `n = 3` (Buhler-Gross-Zagier), as an instance, not a theorem | **[Lean]** (from [external] values) | `bsd_of_known`, `E5077_open` |
| b9.20 | Analytic rank estimate = 2-descent rank = LMFDB rank for the four curves; regulators agree with LMFDB to the printed digits; analytic `#Sha` = 1.000… for all four | **[numerics]** + **[sourced]** (LMFDB) | section 6 |
| b9.21 | The 36 headline and copied declarations (incl. D6's `problem`, `ledgerCard`, `card_E32`, IM's `existence_line`, `order_ne_top_rat`) are on standard axioms at v4.34.0 | **[Lean]** | `axioms.log`, `depmap.log` |

## 1. The starting point (D6, as built)

D6 Part VII has two cards (`ProofPhase/Unified/BSDAPI.lean`): the BSD card (`problem`, VII.2a), open step `BSDStatement W`, conclusion the
existence line and the parity of the rank; and the ledger card (`ledgerCard`, VII.2b), open step the 1965 growth form
`∏_{p ≤ x} N_p/p ~ C (log x)^r`, external input Goldfeld (1982). Underneath sits IM's Mathlib-only core `Arsenal.BSD` (VII.2d, VII.3.*):
`algRank` (the rank of `E(K)` in `ℕ∞`, no junk), `IsContinuation`, `analyticOrderAt`, parity from a local functional equation, Hasse as a
named part, and `RefinedBSD` with four free numbers. D6 says (VII.0e, Part X) that it proves no case of BSD that was not known.

## 2. Is the statement the real one? (b9.1 to b9.6)

The question from the Yang-Mills paper: is the analytic object a real object or a free parameter? For BSD it is real.

* **The L-function.** `Arsenal.BSD.IsContinuation W Λ` says: `Λ` is complex-differentiable on `re s > a` for some `a < 1`, and
  `Λ s = W.LSeries s` for `re s > σ`, some `σ`. `W.LSeries` is Mathlib's (T. Browning, 2026), the formal Dirichlet series
  `∏_𝔭 1/f_𝔭(‖𝔭‖^{-s})` built from the minimal model at each completion, with the standard local polynomials (b9.1). Because two
  continuations agree near `1` (b9.2), the order at `1` is a property of `W` alone. **[Lean]**
* **The rank.** `algRank W = Cardinal.toENat (Module.rank ℤ E(K))`: the true rank, `⊤` only if infinitely many independent points. **[Lean, copied]**
* **The junk value** (b9.5). Mathlib's `LSeries f s` is a `tsum`, `0` where it does not converge. So *if* the series converged nowhere,
  `Λ = 0` would be a continuation with order `⊤`, and BSD would read `⊤ = ⊤` for a curve of infinite rank. Neither happens: Mordell-Weil
  makes the rank finite, and over `ℚ` Hasse makes the order finite (IM's `order_ne_top_rat`, through the proved Euler product bound
  over `ℚ`). **[Lean]**, from the named slots.
* **Against formal-conjectures** (b9.3, b9.4). formal-conjectures states weak BSD as: some *meromorphic* `L` on all of `ℂ` equal to
  `E.LSeries` on `re s > 3/2` has `meromorphicOrderAt L 1 = finrank ℤ E(K)` (its Mordell-Weil is a `sorry`'d instance, and its rank
  is `finrank`). D6/IM use an *analytic* germ from a half-plane and `analyticOrderAt` with the rank in `ℕ∞`. `bsdStatement_iff_weakBSD`
  proves the two equivalent, over any number field, given Mordell-Weil and an entire continuation. Over `ℚ` both slots are known
  theorems [external]; over other number fields the second is the Hasse-Weil conjecture, open. formal-conjectures' Lean cannot be
  imported (it is on v4.33.1), so its two definitions are copied with attribution into `V9BSD/Faithful.lean`. **[Lean]**
* **D6 VII.3.5b** (b9.6): `existence_line` takes a curve, a continuation and `BSDStatement`, nothing about finite generation;
  the claim reads exactly. **[Lean, copied]**

**Verdict [reading].** D6's rank-part statement of BSD is faithful. The refined statement is not (section 7, note 2).

## 3. The ledger card's slot is not tied to its curve (b9.7 to b9.10)

`LedgerInput` has fields `W`, `Λ`, `cont`, `D : EulerData`, and `goldfeld : External "Goldfeld 1982 …" (∀ r, D.Balance r →
analyticOrderAt Λ 1 = r)`. `EulerData` is any integer sequence `N` with `(p + 1 − N_p)² ≤ 4p`. Nothing says `N_p` is the number of points
of `W` mod `p`. Goldfeld's theorem is about the curve's own counts, so for other `D` the slot is not his theorem.

* `unitLedger`: `N_p = p`. It passes the Hasse-type field (`1 ≤ 4p`), every step factor is `1`, the partial products are `1`, so
  `Balance 0` holds with `C = 1` (b9.7). **[Lean]**
* With `D = unitLedger` the slot gives order `0`, i.e. `L(E, 1) ≠ 0`, for any input curve (b9.8). **[Lean]**
* With the functional equation `ξ(2 − s) = −ξ(s)` (root number `−1`), IM's `analytic_parity` makes order `0` impossible, so the slot is
  `False` (b9.9). 37a1 has root number `−1` (PARI `ellrootno`; LMFDB analytic rank 1). So `LedgerInput`'s `External` claim is not a
  theorem for every input: the YMOneBox pattern again, a quantity that should be derived from the input is a free field. **[Lean]**
* **Fix** (b9.10): `TiedLedgerInput` requires `D = ofCurve Wz hH`, with `Wz` an integral model and `Wz.map ℤ→ℚ = W`, using D6's own
  `ofCurve` (`ProofPhase/Closures/EulerCurve.lean`, which the card never used). `tied_ledger_bsd` runs D6's `ledgerCard.proved` on it.
  `ofCurve` counts points of the given model, not of the minimal one Mathlib's L-function uses; they differ at finitely many primes
  dividing the model's discriminant, and each step factor is positive, so `Balance r` holds for one exactly when it holds for the other,
  with the same `r` and another `C` **[paper]**, not in Lean.

Nothing in D6's results depends on the break: `ledgerCard` is plumbing (VII.2b says so), and the open step VII.5.2 is unaffected once the
input is tied. The fix is a change of input type, not of any theorem.

## 4. The card in v9 form (b9.11 to b9.16)

D6's card puts all of `BSDStatement W` in the open slot, although D6 itself says (VII.5.1) it is proved for order 0 and 1. v9 moves the
known part into an [external] slot and keeps exactly the rest.

**Input** (`V9BSD.Card.Input`): an elliptic curve over `ℚ`, a function `Λ`, and three [external] slots: `cont` (modularity with Hecke:
`IsContinuation W Λ`), `hasse` (Hasse at every prime, Mathlib's local factors), `gzk` (Gross-Zagier 1986, Kolyvagin 1988-90 with
modularity: `analyticOrderAt Λ 1 ≤ 1 → algRank W = analyticOrderAt Λ 1`).

**Open step** `HighOrderBSD W Λ`: for every `n ≥ 2`, `analyticOrderAt Λ 1 = n → algRank W = n`. **[open]**

**Conclusion**: `BSDStatement W` and `Infinite E(ℚ) ↔ Λ 1 = 0`.

Proved about it **[Lean]**:

* `bsd_iff_bounds`: BSD is `rank ≤ order` and `order ≤ rank`.
* `highOrder_iff`: `HighOrderBSD ↔ RankLeOrderHigh ∧ PointsFromZero`, the two halves named in D6 VII.1.2a: a *bound* (rank at most the
  order, for order `≥ 2`) and a *construction* (`n` independent points from a zero of order `n ≥ 2`).
* `bsd_of_card`, `card_iff`: given the slots, `BSDStatement W ↔ HighOrderBSD W Λ`. The open step adds nothing to BSD and leaves out
  nothing that is not known. Hasse enters only to make the order finite, so that the case split `n ≤ 1` / `n ≥ 2` is exhaustive.
* `counterexample_shape`: the reductio, broken down as in D6. Suppose BSD fails for `W`. Then there is an `n ≥ 2` with a zero of order
  exactly `n` and rank `≠ n`. That is where it stops. No contradiction follows from anything in Lean or in the slots; reaching one
  would need new mathematics on curves of analytic rank at least two (higher Heegner points, or an Euler system bounding the Selmer
  rank by the order) **[reading]**.
* `problem`, `problem_open_iff`, `card_weakBSD`: the card in D6's `Problem` shape; its open step is equivalent to BSD for the input, and
  its conclusion gives formal-conjectures' `WeakBSD` under Mordell-Weil and an entire continuation.

**Up again, in plain words** [reading]. Every elliptic curve over the rationals comes with a count (how many independent rational points)
and a rate (how fast its L-function vanishes at the centre). BSD says the two agree. When the rate is 0 or 1, Gross, Zagier and Kolyvagin
proved they agree. What is left is every curve whose L-function vanishes to order 2 or more. For those, two things are missing: a way to
manufacture that many independent points from the vanishing, and a way to show there are no more points than the vanishing allows. The
Lean card says exactly this, and no more.

## 5. The open steps, named exactly

| Name | Statement | Status |
|---|---|---|
| `V9BSD.Card.HighOrderBSD W Λ` | `∀ n ≥ 2, analyticOrderAt Λ 1 = n → algRank W = n` | **[open]**, the card's open step |
| `V9BSD.Card.RankLeOrderHigh W Λ` | `∀ n ≥ 2, analyticOrderAt Λ 1 = n → algRank W ≤ n` | **[open]**, half 1 |
| `V9BSD.Card.PointsFromZero W Λ` | `∀ n ≥ 2, analyticOrderAt Λ 1 = n → n ≤ algRank W` | **[open]**, half 2 |

Not in this card and also open: the refined (strong) formula with Sha finite (D6 VII.5.3; formal-conjectures `StrongBSD`); finiteness of
Sha beyond analytic rank ≤ 1 (VII.1.2b); over number fields other than `ℚ`, the continuation itself (`EntireContinuation`, Hasse-Weil).

[External] slots (known theorems, not in Lean, not open steps): modularity (`IsContinuation`, `EntireContinuation`, `FunctionalEquation`
over `ℚ`), Hasse (`Arsenal.BSD.Hasse`), Mordell-Weil (`V9BSD.MordellWeil`; formal-conjectures links M. Stoll's formalization),
Gross-Zagier-Kolyvagin (`GrossZagierKolyvagin`), Goldfeld (in `TiedLedgerInput`), and per-curve known values (`bsd_of_known`).
`depmap.log` lists, for every declaration, its axioms, `restsOn` (empty everywhere) and `hypsOn` (which of these names it takes).

## 6. Numerics [numerics]

PARI/GP 2.19.1 via cypari2 (`numerics/pari_check.py`, log `numerics/pari_check.log`), against LMFDB (`numerics/lmfdb_*.json`, fetched
2026-12-06 05:30 Europe/Berlin; sources in `numerics/SOURCES.md`). An analytic rank from `ellanalyticrank` is a numerical estimate, never a
certificate; `ellrank` is a 2-descent (its bounds are proved for the computation, but this is not a Lean proof).

| Curve | w | analytic rank (PARI) | `L^(r)(E,1)` (PARI) | 2-descent bounds | LMFDB rank / analytic rank | Regulator PARI (saturated) | LMFDB regulator | analytic #Sha |
|---|---|---|---|---|---|---|---|---|
| 11a1 | +1 | 0 | 0.25384186085591068434 | 0 ≤ r ≤ 0 | 0 / 0 | 1 | 1 | 1.0000000000 |
| 37a1 | −1 | 1 | 0.30599977383405230182 | 1 ≤ r ≤ 1 | 1 / 1 | 0.051111408239968840236 | 0.051111408239968840236 | 1.0000000000 |
| 389a1 | +1 | 2 | 1.5186330005768535405 | 2 ≤ r ≤ 2 | 2 / 2 | 0.15246017794314375162 | 0.15246017794314375162 | 1.0000000000 |
| 5077a1 | −1 | 3 | 10.391099400715804139 | 3 ≤ r ≤ 3 | 3 / 3 | 0.41714355875838396982 | 0.41714355875838396981 | 1.0000000000 |

Analytic #Sha is `L^(r)(E,1) / (r! · c · Reg)` with `c` from PARI's `ellbsd` (period, Tamagawa numbers, torsion); LMFDB lists `sha = 1`
for all four. The generators before saturation had a regulator 9 times larger (index 3 in each case), which is why saturation matters.
Agreement here is evidence of consistency, not of BSD; 389a1 and 5077a1 are the cases of the open step's shape (order 2 and 3), filled for
these single curves by computation and, for 5077a1, by Buhler-Gross-Zagier 1985 **[recalled]**, not by any general theorem.

## 7. Notes on D6 and IM (no copied file is changed; these are notes only)

1. **`LedgerInput.D` is not tied to `W`** (section 3; b9.8, b9.9, Lean-proved). Affects the reading of VII.2b, VII.4f, VII.5.2. Fix:
   tie `D` to `ofCurve` (b9.10), and say in VII.3.6d that the card now uses it.
2. **`RefinedBSD` has four free numbers** (Ω, Reg, #Sha, ∏c_v). D6 VII.3.5e labels this honestly, but then VII.5.3 calls "the refined
   formula" open while the Lean only states a family of statements indexed by arbitrary numbers. formal-conjectures' `StrongBSD` defines
   all four (period, regulator, Galois-cohomological Sha, Tamagawa product) and is the faithful statement to cite. **[reading]**
3. **D6's card's open step includes the known cases** (VII.2a, VII.5.1). Not an error, since VII.5.1 says so in words; the v9 card
   separates them (b9.14).
4. **`ofCurve` uses the given integral model**, Mathlib's L-function the minimal one (VII.3.6d/e). Harmless for the exponent `r`
   (section 3, [paper]); it changes Goldfeld's constant `C` for a non-minimal model.
5. **Ω convention.** `Data32.nonvanish` says "L(E, 1)/Omega is the rational 1/4"; the Part VII text and VII.3.8f say
   `L(E, 1)/Ω = 0.125`. Both are right for different Ω: the least real period `ω₁ = 2.62206` gives 1/4, `Ω = 2ω₁ = 5.24412` (two real
   components, `Δ = 64 > 0`) gives 1/8 (PARI, today). Use one convention.
6. **37a1, "5P = (1/4, −5/8) is not integral, Nagell-Lutz"** (Part VII 3.3). On a model with `a₃ = 1`, the integrality form of
   Nagell-Lutz allows points of order 2 with `4x, 8y` integral, and `(1/4, −5/8)` has exactly those. The conclusion stands because 5P is
   not of order 2 (`2y + a₁x + a₃ = −1/4 ≠ 0`); the sentence should say so. (Multiples checked with PARI: `P, 2P, …, 5P = (0,0), (1,0),
   (−1,−1), (2,−3), (1/4,−5/8)`.)
7. **VII.3.0** cites IM `b01adbd`; this paper rebuilt IM `6b37eb2` (the local checkout) on v4.34.0: all used declarations on standard
   axioms (b9.21).
8. **VII.8a (`bsd_box_iff`)** was not rebuilt here (`ETM/CardBox.lean` imports the GRH, NP, Phase and Hodge instances); by its source it
   is `cardBox_complete_iff` applied to the card, so the box passes exactly when the open step holds and adds no content of its own
   (D6 calls the naming a reading).

## 8. Reproduce

`./check.sh` (about 40 s once built): `lake build`; `V9BSD/DepMap.lean` → `depmap.log` (axioms, `restsOn`, `hypsOn` for 97 declarations);
`scripts/Axioms.lean` → `axioms.log` (36 headline and copied declarations); `scripts/ExportDAG.lean` → `dag/`; `scripts/reduce.py` and
`scripts/layer.py` (IM-optimizer-style transitive reduction, networkx cross-check) → `dag/CHAIN.md`; a source scan for
`sorry`/`axiom`/`native_decide` over `V9BSD`, `Arsenal`, `ArsenalCore`, `ProofPhase`. Last run: `check.log` (all clean). The theorem-layer DAG
(`dag/CHAIN.md`): 150 nodes, 369 direct edges, 218 after transitive reduction, 151 implied by a longer path (106 of them start in `V9BSD`;
candidates to inspect, not deletions); networkx agrees. Numerics:
`../venv/bin/python numerics/pari_check.py` (needs `cypari2`, installed in `../venv`).

## 9. What is and is not proved (revision 2, checked against the files at 2026-12-06 about 11:20 Europe/Berlin)

**Proved in Lean (from named [external] slots), standard axioms, `restsOn` empty** (`depmap.log`: 97 declarations, 97 with `restsOn: #[]`,
none with `sorryAx`; axiom sets are `{}`, `{propext}` or `{propext, Classical.choice, Quot.sound}`; `axioms.log`: 36 declarations, all on the three
standard axioms; source scan: no `sorry`/`axiom`/`native_decide`). Declarations and lines (`V9BSD/Card.lean` unless stated):

| Decl | Line | What |
|---|---|---|
| `GrossZagierKolyvagin` | 37 | [external] slot: `analyticOrderAt Λ 1 ≤ 1 → algRank W = analyticOrderAt Λ 1` (ranks 0 and 1) |
| `HighOrderBSD` | 40 | **the one open step**: `∀ n ≥ 2, analyticOrderAt Λ 1 = n → algRank W = n` |
| `RankLeOrderHigh` | 43 | half 1 (bound): same hypotheses, `algRank W ≤ n` |
| `PointsFromZero` | 47 | half 2 (construction): same hypotheses, `(n : ℕ∞) ≤ algRank W` |
| `bsd_iff_bounds` | 52 | BSD ↔ rank ≤ order ∧ order ≤ rank |
| `highOrder_iff` | 57 | `HighOrderBSD ↔ RankLeOrderHigh ∧ PointsFromZero` |
| `bsd_of_card` | 65 | Hasse, GZK, `HighOrderBSD` ⊢ `BSDStatement W` |
| `highOrder_of_bsd` | 75 | `BSDStatement W` ⊢ `HighOrderBSD` |
| `card_iff` | 79 | given Hasse and GZK: `BSDStatement W ↔ HighOrderBSD W Λ` |
| `counterexample_shape` | 86 | failure of BSD ⇒ some `n ≥ 2` with order `n`, rank `≠ n` |
| `Input` | 104 | the three [external] slots: `cont` (modularity), `hasse`, `gzk` |
| `problem`, `problem_open_iff`, `card_weakBSD` | 116, 125, 130 | the card, its equivalence with BSD, link to formal-conjectures' `WeakBSD` |

Underlying (copied, rebuilt unchanged): `BSDStatement` `Arsenal/BSD.lean:73`, `bsdStatement_iff` `:77`, `existence_line` `:83`,
`algRank` `Arsenal/BSD/Algebraic.lean:44`, `IsContinuation` `Arsenal/BSD/Analytic.lean:136`, `Hasse` `Arsenal/BSD/Hasse.lean:285`,
`order_ne_top_rat` `Arsenal/BSD/EulerRat.lean:256`; v9's own `MordellWeil` `V9BSD/Faithful.lean:39`, `EntireContinuation` `:44`,
`bsdStatement_iff_weakBSD` `:97`.

**Axiom-check status.** The recorded result is the `check.sh` run of 05:38 today (`axioms.log`, `depmap.log`, `check.log`). Every source file
(`V9BSD/*.lean` newest 05:35, `Arsenal/BSD/*.lean` 05:26) is older than those logs, so the logs describe the current sources.
**A fresh re-run in revision 2 was deferred**: a large external build (`/workspace/rh-v9-build`, one `lean` process at about 10.7 GB resident)
was running and the box had about 2.5 GB available at the start, so a Mathlib-loading `lean` run risked an out-of-memory kill of that build.
Re-run `./check.sh` when that build is done.

**Ranks 0 and 1 (the known part)** rest on one [external] slot, `GrossZagierKolyvagin` (line 37): Gross-Zagier 1986 (a Heegner point of
infinite order when `L'(E,1) ≠ 0`) and Kolyvagin 1988-90 (Euler system: rank 1 and finite Sha in that case; rank 0 and finite Sha when
`L(E,1) ≠ 0`), both on modularity (Wiles; Taylor-Wiles; Breuil-Conrad-Diamond-Taylor). It is stated per `(W, Λ)` and is a theorem for every
elliptic curve over `ℚ` **[recalled]**; it is not formalised here. Two more slots feed in: `cont` (modularity, the continuation) and `hasse`
(Hasse's bound, which makes the order finite).

**Not proved, not claimed:**
* `HighOrderBSD` and both halves. No construction of two independent points from a zero of order `≥ 2` is known, and no proof of
  `rank ≤ order` for order `≥ 2` is known **[open]**. Nothing here advances either.
* Any new case of BSD. Everything that is true of 389a1 (order 2) and 5077a1 (order 3) is by computation or cited work (Buhler-Gross-Zagier
  for 5077a1 **[recalled]**), as instances.
* The refined/strong formula, finiteness of Sha beyond analytic rank ≤ 1, anything over number fields other than `ℚ`.
* The three [external] theorems (modularity, Hasse, GZK) are hypotheses, not Lean results. If one were misstated, the card would be
  conditional on a false slot. That risk is named in question Q2 below.
* No Clay-prize claim of any kind. The card shows that the open step is exactly BSD with the known cases removed (`card_iff`); it does not
  show the open step is easier than BSD.

**Honest spine for this card [reading]:** floor loose (the equivalence and the slots; no new mathematics beneath it), open step clean (one
`∀ n ≥ 2` statement, equivalent to BSD under the slots), positivity absent (BSD's cards carry no positivity form), Outside/GG not applicable
(no expected outside).

## 10. Running list of unresolved questions (for us to attack together)

| # | Question | Status |
|---|---|---|
| Q1 | Fresh `#print axioms` run on the current sources (section 9). | **Deferred**, RAM; the 05:38 logs stand until then. |
| Q2 | Is `GrossZagierKolyvagin W Λ` exactly the theorem? It claims `rank = order` for order ≤ 1 for every `Λ` with `IsContinuation`; true for `ℚ` by Gross-Zagier-Kolyvagin plus modularity, but only **[recalled]** here; no source was re-read this revision. Needs a cited statement checked (e.g. the original theorem text or a survey). | Open check |
| Q3 | Does `IsContinuation` (analytic germ on a half-plane, continuation near 1) match the exact form modularity provides, so the slot `cont` is a genuine theorem and not just plausible? Over `ℚ` modularity gives an entire `Λ`; the weaker `IsContinuation` follows, but the Lean implication is not written. | Open check |
| Q4 | Parity: p-parity of the rank is known (Dokchitser, Nekovář) **[recalled]**; D6/IM prove `rank_parity` only from a local functional equation. Does the card gain a smaller, known sub-case of `RankLeOrderHigh`/`PointsFromZero` (rank ≡ order mod 2 for `n ≥ 2`)? | Question; unread |
| Q5 | Is `HighOrderBSD` the best open-step statement to propose to formal-conjectures? FC already has `WeakBSD`; this card's open step is equivalent to it only with the three slots, so as a standalone FC entry it needs those as hypotheses and may be redundant. Alternatives: propose the split halves (a bound conjecture and a construction conjecture) separately. Nothing proposed or drafted for FC. | For discussion |
| Q6 | The break in D6's ledger card (b9.8, b9.9) is a Lean proof about D6's slot, not about BSD. Should the paper lead with it or keep it as a side result? Has it been shown to the D6 authors? (No; nothing shared.) | For discussion |
| Q7 | `ofCurve` (given model) vs minimal model: the claim that `Balance r` holds for one exactly when for the other is **[paper]**, not Lean. Could be closed in Lean. | Open work |
| Q8 | Section 7 notes 5 and 6 (Ω convention; the Nagell-Lutz sentence) are sourced from PARI today, not re-run this revision. | Re-run later |
| Q9 | The numerics (section 6) and the D6 `07-part-VII-bsd.md` text were not re-read or re-run in revision 2; only the Lean files and logs were checked. | Stated limitation |
| Q10 | Paper numbering "3 of 7 (order of drafting)" is a convention of rev. 1; confirm the final order of the series. | Confirm |
