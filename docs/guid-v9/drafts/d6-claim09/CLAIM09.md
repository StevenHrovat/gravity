# D6 claim 0.9 under test: does it say more than its form? (2026-12-10, council round 6)

Group: Moin with Claude Opus 5.5 and Gemini 4 Neon as advisors. Tags: [Lean] checked by Lean (standalone `Claim09.lean`, Mathlib v4.34.0, axioms
`[propext, Classical.choice, Quot.sound]`, `axioms-claim09.log`); [classical] known literature, not re-derived here; [numerics]; **open**.
Nothing below proves or disproves GRH, O1, or any implication between them.

## 1. The exact statement
`docs/paper/CLAIMS.md` row 0.9 (status "Lean"): "GRH's transport bound and O1's decay bound, as conditions on a sequence of ticks of one per-tick distance,
cannot both hold on the same sequence, and each holds without the other (a statement about the two bounds; no implication between the problems is proved
either way)." Cited Lean (`docs/mass-gap/formal/ProofPhase/Unified/GRHToO1.lean`): `uniform_margin_excludes_o1` (X.11), `transport_not_decay`,
`decay_not_transport` (X.12). `docs/paper/CLAIMS-AUDIT.md` row 0.9 had already narrowed it to "a statement about the model, not about the implication
between GRH and O1".

## 2. What the cited Lean content is (`GRHToO1.lean`, tag: [Lean] there, read here, not re-run)
- X.11 pairs a **product margin** `m ≤ ∏_{n<N}(1 − c_n²)` for all `N` (with `m > 0`) against `|c_n| ≥ θ` (`θ > 0`) at every tick. In this note the label "O1" for that predicate is the paper's
  reading (X.15), not a theorem. The mathematical content is the elementary vanishing of an infinite product of factors in `[0, 1 − θ²]`.
- X.12 uses a **different pair**, the per-tick factor bounds `TransportStep` (`∃ q > 0, ∀ n, q ≤ f n`) and `DecayStep` (`∃ ρ, ρ μ < 1 ∧ ∀ n, f n ≤ ρ`), which are independent of each other.
So row 0.9 changes the meaning of "transport" between its two halves (interpretation of the cited lemmas).

## 3. New, [Lean] (`Claim09.lean`; hypotheses as stated; `range N` = ticks `0..N-1`)
- `factor_pos` (`0 < m`, margin for all `N`): every factor `1 − c_n²` is positive, so `|c_n| < 1` needs no separate hypothesis.
- `sum_sq_le_log` (`0 < m`): `Σ_{n<N} c_n² ≤ log(1/m)` for every `N`.
- `count_bound` (`0 < θ`, `0 < m`): `#{n < N : θ ≤ |c_n|} · θ² ≤ log(1/m)`, uniformly in `N`, so a margin `m` carries at most `log(1/m)/θ²` ticks with `|c_n| ≥ θ`.
- `transport_and_decay_compatible` (`μ > 0`): `f ≡ 1/(2μ)` satisfies `TransportStep` and `DecayStep` together. So the per-tick forms do not exclude each other.
- `no_margin_under_decay` (`μ ≥ 1`, `0 < m`): `DecayStep (fun n => 1 − c_n²) μ` excludes a margin `m` for all `N`. This `μ ≥ 1` hypothesis belongs to this theorem only.
- `decay_allows_margin_below_one` (`μ < 1`): `c ≡ 0` satisfies `DecayStep` (`ρ = 1`) and has margin 1. So the `μ ≥ 1` hypothesis of the previous theorem cannot simply be dropped
  (it is sufficient here; whether it is necessary for other sequences is not claimed).
- Reading, not [Lean]: X.14's band is non-empty (follows from `transport_and_decay_compatible` read through the paper's dictionary); in Yang–Mills the paper uses `μ = 1 + √2` (from the paper, not checked here).

## 4. Verdict on "more than its form?"
- As stated, 0.9 is **a statement about abstract real sequences**. Its first half is the vanishing of an infinite product; its second half uses different predicates for which the two bounds are
  independent (X.12) and, by `transport_and_decay_compatible`, jointly satisfiable. Its link to actual GRH (zeros, Verblunsky steps of a measure) and to actual O1 (Yang–Mills sector ratios) is a
  **reading** (X.14 open, X.15 reading), not a theorem. Both advisors agree. Reviewers also noted that "no counterexample" understates the equivocation: the per-tick reading of "cannot both hold" is
  refuted by `transport_and_decay_compatible`; the product-margin reading is true (X.11, quantitative `count_bound`).
- A substantive version (both advisors, independently): for a nontrivial probability measure `ν` on the unit circle with Verblunsky coefficients `α_n`, an open spectral gap forces `∏(1 − |α_n|²) → 0` (Szegő) and
  `limsup|α_n| > 0` (a Weyl-sequence argument for a compact perturbation of the free CMV matrix). Both are [classical] OPUC theory (B. Simon, *Orthogonal Polynomials on the Unit Circle, Part 1: Classical Theory*,
  AMS Colloquium Publications 54, 2005; citation exists, section numbers not checked). This ties the abstract `c_n` to an object but mentions neither GRH nor Yang–Mills and is **not formalised** here.
  Whether Szegő's theorem is in Mathlib is **open** (Opus believes not; not checked). It becomes cross-problem only with a measure `ν_L` such that "GRH ⇔ `ν_L` is Szegő"; neither advisor knows of one: **open**.
- Suggested wording for row 0.9 (not applied; `CLAIMS.md` is not edited here): "Lean (X.11 and `Claim09.lean`): on one real sequence `c`, for `m, θ > 0`, a product margin `m ≤ ∏_{n<N}(1 − c_n²)` for all `N` allows at most `log(1/m)/θ²` ticks
  with `|c_n| ≥ θ`. Lean (X.12 and `Claim09.lean`): `TransportStep` and `DecayStep` are independent, and jointly satisfiable for `μ > 0`; separately, for `μ ≥ 1`, `DecayStep` on the factors `1 − c_n²` excludes a product margin.
  Nothing about GRH or O1 themselves."

## 4b. Advisor caveats on the substantive version (unchecked by Lean)
- Neon's tail bound `limsup|α_n| ≥ sin(L/4)/√2` for a gap of arc length `L` (Opus checked it by hand, not in Lean, so it is a hand-checked claim, not a literature result) and the "exact gap `L = 4 arcsin a`" for the constant-`a` (Geronimus) model: Opus
  flags that the Geronimus measure may carry a point mass in the gap, which would break `ν(I) = 0` on the whole arc; sign convention and condition **not checked** against Simon §1.6.
  Treat these constants as unverified recollection (hand-checked at best), not as [classical] results.
- Disposition: Opus now agrees with shelving the form; Neon would shelve the row outright (or strip "GRH/O1").

## 5. Open
- A real object carrying both edges (X.14): not known.
- Szegő's theorem in Lean (formalisation cost, not attempted).
- A measure `ν_L` linking zeros to Szegő-ness.

## Files
`Claim09.lean`, `axioms-claim09.log` (force-added; `*.log` is gitignored under `docs/guid-v9/`). Reproduce: from `docs/guid-v9/drafts/yang-mills`, `lake env lean ../d6-claim09/Claim09.lean`.
Council record: StevenHrovat/council, `2026-12-10-round6-d6-claim09.md`.

## Council review of this note (call 3)
Opus and Neon each reviewed an earlier version; their points (X.12 attribution, placement of `μ ≥ 1`, missing `m, θ > 0`, untagged items, "sufficient not necessary") are applied above. Both said they did not see the Lean file.
