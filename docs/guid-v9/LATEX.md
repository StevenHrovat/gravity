# GUID v9 papers as LaTeX

| File | What |
|---|---|
| `guid-v9.sty` | Shared preamble of every v9 paper (D6 house style plus theorem environments, marks, `\lean{}`, notation). |
| `guid-v9-template.tex` | Skeleton of a v9 standalone paper; copy it to `guid-v9-<topic>.tex`. |
| `guid-v9-grh.tex`, `guid-v9-grh.bib`, `guid-v9-grh.pdf` | The GRH/ERH paper and its build. Revision 6 (2026-12-08): teaching rewrite, related-work note, the Mathlib-only proof of ERH for quadratic fields (V9Quad), every open question answered, linked or given a working hypothesis. `guid-v9-grh.md` is synced to Revision 6 (strictly ASCII, math as `$...$`). |
| `guid-v9-navier-stokes.tex`, `guid-v9-navier-stokes.bib`, `guid-v9-navier-stokes.pdf` | The Navier-Stokes paper (LaTeX edition of `guid-v9-navier-stokes.md`, Revision 3) and its build. |
| `guid-v9-vbox.tex`, `guid-v9-vbox.bib`, `guid-v9-vbox.pdf` | The vBox: conditional certification via Goedel completeness (Revision 1, 2026-12-08). Its Lean project is `docs/vbox/lean/` (own toolchain, on Foundation). |

Build, from this folder: `latexmk -pdf guid-v9-grh.tex` (likewise `guid-v9-navier-stokes.tex`) (pdflatex and bibtex; `latexmk -c` removes the auxiliary files).
Needs a TeX distribution with `lmodern`, `geometry`, `amsmath`, `amsthm`, `booktabs`, `longtable`, `enumitem`, `hyperref`,
`xurl`, `doi` and the BibTeX style `plainurl` (package `urlbst`); TeX Live has them (on Debian/Ubuntu: `texlive-latex-extra`,
`texlive-bibtex-extra`, `latexmk`).

House style is GUID v8 Draft 6 (`docs/paper/D6/latex/guid-v8-D6.tex`): `article`, 10pt, A4, Latin Modern, 2.2 cm margins, no
paragraph indent, bold status marks. D6 is generated from Markdown by `tools/paper-latex.py` and sets claims as labelled
paragraphs; the v9 papers are hand-set and state claims in `definition`/`theorem`/`lemma`/`proposition`/`proof` environments,
with the single open step in its own `openstep` environment (numbered O1) so that it is never typeset as a theorem.

All sources here stay strictly ASCII: `tools/scrub-scan.sh` rejects German letters in every tracked text file. Accents are
written as TeX macros; the PDF is a binary file, which the scan skips (`grep -I`).
