# GUID v9 working drafts (DRAFTS, not papers of record)

**Status: working drafts.** These six folders are the GUID v9 drafts that until 2026-12-10 existed only on Moin's working box
(`/workspace/guid-v9/<topic>`; `quadratic-erh/` from `/workspace/v9-quadratic-erh`, which had no git history). They are committed here so they survive a box reset. Nothing here is released, reviewed, or claimed
beyond what each draft's own marks say; the published v9 papers are the ones in `docs/guid-v9/` (GRH, Navier-Stokes, vBox).

| Folder | Draft | Revision (from its paper.md) | One named open step |
|---|---|---|---|
| `yang-mills/` | GUID v9 / Yang-Mills: from the hand-over side to the card's open step | Rev 8, 2026-12-07 | `YMOneBox` / hand-over side (see paper.md section 0d, `NeutralGap`) |
| `bsd/` | GUID v9 / BSD: the statement checked, the card cut to its open step | Rev 2, 2026-12-06 | `HighOrderBSD` (analytic order n >= 2 gives rank n) |
| `hodge/` | GUID v9 / Hodge: the conjecture as one submodule inclusion | Rev 1, 2026-12-06 | the Hodge conjecture itself (card is a tautology, h9.4) |
| `p-vs-np/` | GUID v9 / P vs NP: NP vs coNP through proof complexity | Rev 1, 2026-12-05 | `CrossingCost` at every n |
| `quadratic-erh/` | V9Quad: the Mathlib-only proof that every quadratic field's Dedekind zeta factorizes (behind ERH for quadratic fields in `../guid-v9-grh.tex`, Revision 6) | 2026-12-08 | none (proved floor; ERH for quadratic fields given the external Dirichlet statement) |
| `poincare-sun/` | GUID v9 / Poincare and the SU(N) topological-rigidity extension | Rev 1, 2026-12-06 | `G2Rigidity`; odd N >= 5 surgery obstruction |

What is copied: Lean sources, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `paper.md`, `check.sh`, `check.log`,
`axioms.log` / `depmap.log` where present, `scripts/`, `numerics/`, `dag/`. Not copied: build output (`.lake`), backup revisions
(`*.bak*`), the third-party `drat-trim` source tree of `p-vs-np/tools-src` (fetch it from upstream), Python venvs.

Build state as recorded in the logs (not re-run for this commit): each `check.log` (or `check-last.log`; `poincare-sun/` has only `axioms.log`) ends with "no sorry/axiom/native_decide in
sources"; the axiom logs list only `propext`, `Classical.choice`, `Quot.sound`. The Yang-Mills `.lake` build is gone from the box,
so `yang-mills/` has not been rebuilt since 2026-12-07. Lean v4.34.0 with Mathlib v4.34.0, as `docs/mass-gap/formal`.
Paths inside the drafts are relative to their own folder or name the box paths they were written in.

Names with German letters (e.g. Froehlich, Goepfert, Kaehler, Kreck-Lueck, Goedel) are transliterated in this copy, because `tools/scrub-scan.sh` rejects German letters in tracked text; the box originals keep them.
