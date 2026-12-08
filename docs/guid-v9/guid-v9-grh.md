<!-- Revision 6 (2026-12-08). Synced from guid-v9-grh.tex by hand-tailored conversion; strictly ASCII (math as $...$,
Lean symbols transliterated in code blocks: Complex, Rat, Nat, ->, !=). This file stays the editors' source of record. -->

# GUID v9: The Critical-Strip Statement of GRH for All Dirichlet Characters, and ERH Beyond Dirichlet Factorization

Steven Hrovat[^ai]

*GUID v9 series, standalone paper. Revision 6, 2026-12-08 (Europe/Berlin). Source: <https://github.com/StevenHrovat/gravity>, `docs/guid-v9/`. LaTeX edition: `guid-v9-grh.tex` (PDF `guid-v9-grh.pdf`).*

*This paper is not a proof of RH, of GRH or of ERH, and it makes no Clay claim. RH and Dirichlet GRH are theorems of others, used here only as named hypotheses.*

## Abstract

We state, in one Lean file, the Riemann Hypothesis (RH) and the Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions as accepted by Mathlib [22] and by google-deepmind/formal-conjectures [5], together with the external Lean proof of both [4, 10], and we prove every provable relation between those statements. Against the formal-conjectures statement of the Extended Riemann Hypothesis (ERH, tagged `research open` there) we prove: ERH for $\mathbb{Q}$ is exactly RH, and is not vacuous; ERH for any number field $K$ whose Dedekind zeta function is a finite product of Dirichlet $L$-functions follows from the external Dirichlet statement; *every quadratic field* has such a factorization, proved against Mathlib alone, so ERH holds for every quadratic field given the external statement; and GRH for primitive characters implies the critical-strip statement for *all* characters, while the primitivity restriction cannot be dropped from the main statement. This is the *proved floor*. The paper has exactly *one named open step*, framed as a Lean `Prop`: $\mathrm{ERHBeyond}\,K$, ERH for number fields $K$ whose Dedekind zeta function has no Dirichlet factorization (Open step O1).

The paper is written to teach, not for a journal. Section 1 tells the whole story without Lean, and Section 4.5 walks through the field $\mathbb{Q}(i)$, where $\zeta_{\mathbb{Q}(i)}=\zeta\cdot L(\chi_{-4},\cdot)$. A related-work note (Section 6) records what already exists in Lean outside Mathlib: the continuation of $\zeta_K$ for every number field, and ERH for quadratic (indeed abelian) fields. Our quadratic proof is therefore the first using Mathlib alone, not the first in Lean, and not new to mathematics; it is not upstreamed to Mathlib. Every open question (Section 11) ends in an answer, a link to where the answer is established, or a stated working hypothesis.

*Accompanying Lean project:* the directory `guid-v9/grh` (Lean `v4.34.0`, Mathlib `v4.34.0`). The formal-conjectures contributions are those of [PR #9593](https://github.com/google-deepmind/formal-conjectures/pull/9593) and of the branch offered in [issue #9628](https://github.com/google-deepmind/formal-conjectures/issues/9628), built on that repository's toolchain (Lean `4.33.1`). The quadratic result (Theorem 6.1) is the separate Lake project `v9-quadratic-erh` (Lean `v4.37.0-rc2`, Mathlib `master` at `9f5e3ee`; Section 10).

## What this paper is not

It is **not** a proof of RH, of GRH, or of ERH, and it makes **no Clay claim**. RH and GRH for Dirichlet $L$-functions are theorems of others (Levent Alpoge, working with Claude, Lean, 2026-11-20 [4]; Section 2). We did not prove them and did not rebuild their proof; they enter here only as a named hypothesis (Hypothesis 4.7, `DirichletLZerosOnLine`), cited and never re-proved. ERH for $K\neq\mathbb{Q}$ is proved here only for quadratic $K$, and only *given* $(\mathrm{H}_D)$ (Theorem 6.1). The open step $\mathrm{ERHBeyond}\,K$ is **not** reduced by this paper: by Theorem 5.5 (`erh_all_iff`) it is, taken over all $K$ and given the external statement, equivalent to ERH itself. The paper names the open part; it does not shrink it. Nor is this paper the first Lean treatment of ERH for any $K\neq\mathbb{Q}$: the continuation of $\zeta_K$ for every number field, and ERH for quadratic and abelian fields, already exist in Lean outside Mathlib (Section 6).

**How to read this paper.** It is meant to be read in one sitting. If you know what $\zeta$, a Dirichlet character and a number field are, Section 1 (no Lean, no proofs) and the worked example of Section 4.5 are enough to understand every result; Section 0 is the summary to come back to. Sections 4 and 5 state and prove the results; Sections 2, 3 and 6 say what is cited, what was checked and what others have already done. Section 11 answers every question the paper raises, or points to where it is answered, or states a hypothesis. Nothing is left as a bare "not examined here".

**Marks.** Every claim carries one or more of the following marks.

* ****[Lean]**** machine-checked in this paper's own Lean project (`guid-v9/grh`), standard axioms only.
* ****[Lean-FC]**** machine-checked in the formal-conjectures contributions (Section 3), standard axioms only unless stated.
* ****[external]**** a result proved by others, not formalised or re-proved here, used only as a named hypothesis, never as an axiom. Here: the external Lean proof of RH and Dirichlet GRH (Section 2). Lean results of others that are only cited, and not used at all, carry the same mark (Section 6).
* ****[classical]**** textbook mathematics, not formalised here.
* ****[numerical]**** computed, not a proof.
* ****[open]**** not proved, and not refuted, by anyone. A proof that others claim but that is unrefereed and not machine-checked keeps this mark, with the word "claimed". Working hypotheses (WH1, WH2, ...) are **[open]** and are never used as premises.
* ****[checked locally]**** verified on our machine.

**Conventions.** "Standard axioms" means exactly `propext`, `Classical.choice` and `Quot.sound`. We write $s=\sigma+it$, $\operatorname{Re} s=\sigma$; $\zeta$ is Mathlib's `riemannZeta`, and for a Dirichlet character $\chi$ modulo $N\ge1$, $L(\chi,s)$ is Mathlib's `DirichletCharacter.LFunction`, an entire function except for a simple pole at $s=1$ when $\chi$ is trivial. For a number field $K$, $\zeta_K$ denotes Mathlib's `NumberField.dedekindZeta`, which is the Dirichlet series $\sum_{I}\operatorname{N}(I)^{-s}$ over the nonzero ideals of $\mathcal{O}_{K}$ and carries no analytic continuation (Remark 4.9). Statements are given in mathematical form; each is followed by the Lean name under which it is checked. A theorem that uses the external statement says so in its hypotheses; no statement in this paper rests on an axiom beyond the standard three.

## 0. Results at a glance

**Proved floor.**

| # | Claim | Mark | Where |
|---|---|---|---|
| F1 | Mathlib's `RiemannHypothesis`, and GRH for every Dirichlet $L$-function in the strip (all moduli, primitive or not), are proved in Lean by others | **[external]** | Section 2 |
| F2 | The single-file edition builds with Lean `4.35.0`, and `#print axioms` of `riemannHypothesis` and of `New.grh` (the core from which both `riemannHypothesis` and `LFunction_eq_zero_re` are derived) gives the standard axioms only, no `sorryAx` | **[checked locally]** | Section 2 |
| F3 | The external `RiemannZetaZerosOnLine` is Mathlib's `RiemannHypothesis` (definitional) | **[Lean]** | Prop. 4.10 |
| F4 | Off the strip the only zeros of $\zeta$ are the trivial ones; so RH $\Leftrightarrow$ RH on the open strip | **[Lean]** | Lemma 4.11, Prop. 4.12 |
| F5 | The external Dirichlet statement, its nonvanishing form (by the functional-equation mirror), and formal-conjectures' GRH each imply Mathlib's RH | **[Lean]** | Prop. 4.13 |
| F6 | formal-conjectures' test `GRH.implies_riemannHypothesis` (GRH at $\chi=1$ mod $1$ $\Leftrightarrow$ RH), reproved | **[Lean]** | Prop. 4.14 |
| F7 | **GRH for primitive characters $\Rightarrow$ the strip statement for every character** (imprimitive Euler factors do not vanish for $\operatorname{Re} s>0$) | **[Lean]**, **[Lean-FC]** | Thm. 4.15 |
| F8 | **Primitivity is load-bearing in the main statement:** for the trivial character mod $2$, $L(\chi,s)=(1-2^{-s})\zeta(s)$ vanishes at $s=2\pi i/\log 2$, which is not in `trivialZeros` $\chi$ and has real part $0$ | **[Lean-FC]** | Prop. 4.16 |
| F9 | A Dedekind zeta continuation in formal-conjectures' sense is unique on $\mathbb{C}\setminus\{1\}$ (the claim in its docstring) | **[Lean]**, **[Lean-FC]** | Prop. 4.17 |
| F10 | $\mathbb{Q}$ has exactly one ideal of each norm; $\zeta_\mathbb{Q}=\zeta$ on $\operatorname{Re} s>1$; $\zeta$ is a continuation, so ERH for $\mathbb{Q}$ is not vacuous | **[Lean]**, **[Lean-FC]** | Lemma 4.18 |
| F11 | **ERH for $\mathbb{Q}$ $\Leftrightarrow$ Mathlib's RH** | **[Lean]**, **[Lean-FC]** | Thm. 4.19 |
| F12 | **Reduction:** if $\zeta_K$ is a finite product of Dirichlet $L$-functions on $\operatorname{Re} s>1$ (`DirichletFactorization` $K$), the external Dirichlet statement gives ERH for $K$; $\mathbb{Q}$ factorizes | **[Lean]** from the named hypothesis | Thm. 4.21, Lemma 4.22 |
| F13 | **The v9 card:** input $=$ a number field and the external Dirichlet statement; open step $=$ $\mathrm{ERHBeyond}\,K$; conclusion $=$ formal-conjectures' ERH for $K$; at $\mathbb{Q}$ the open step holds; ERH for all $K$ $\Leftrightarrow$ the open step at all $K$ | **[Lean]** | Section 5 |
| F14 | Masullo's route restated: the gap at every width is the line; for $\zeta$ it is RH; for every Dirichlet $L$-function it is the external statement; for every Dedekind continuation it is ERH($K$); when $\zeta_K$ has no Dirichlet factorization it is exactly $\mathrm{ERHBeyond}\,K$ | **[Lean]** | Section 7 |
| F15 | Dependency map of the project: standard axioms on every `V9GRH` declaration, `restsOn` empty, external and open statements only as hypotheses | **[Lean]** (checker output, recorded; key theorems re-checked 2026-12-07) | `depmap.log`, Section 9 |
| F16 | 54 low zeros ($0<t<30$) of $\zeta$ and five Dirichlet $L$-functions found on $\operatorname{Re} s=\tfrac12$ to working precision; $\mathbb{Z}[i]$ ideal counts match $1*\chi_{-4}$ up to $3000$ | **[numerical]** | Section 8 |
| F17 | **Every quadratic field:** $\zeta_K=\zeta\cdot L(\chi_D,\cdot)$ on $\operatorname{Re} s>1$, so `DirichletFactorization` $K$, so $(\mathrm{H}_D)\Rightarrow\mathrm{ERH}(K)$; Mathlib alone, not upstreamed | **[Lean]** (`V9Quad`) from the named hypothesis | Thm. 6.1 |

**Classical, not formalised** (a named formalisation target, not an open step).

| # | Claim | Mark | Where |
|---|---|---|---|
| C1 | $\zeta_K=\prod_{\chi\in X}L(s,\chi)$ for $K$ the field of a group $X$ of Dirichlet characters; by Kronecker-Weber this is every abelian $K$. For quadratic $K$: $\zeta_K=\zeta\cdot L(\chi_D,\cdot)$ | **[classical]** (Washington, Thm. 4.3 [23]), not in Mathlib; quadratic case proved here Mathlib-only (F17), and in Lean outside Mathlib (R2) | Sections 3, 4.5, 6 |
| C2 | Hence, for abelian $K$: the factorization (C1) plus the external statement (F1) gives ERH for $K$ via F12. In formal-conjectures this is stated, not proved (`isAbelianGalois`, `research solved`, statement only) | **[classical]** $+$ **[external]**; no Lean proof here; proved in Lean by others (R3) | Sections 3, 6 |

**The one open step.**

| # | Claim | Mark |
|---|---|---|
| **O1** | $\mathrm{ERHBeyond}\,K$: ERH for every number field $K$ where $\zeta_K$ is not a finite product of Dirichlet $L$-functions. Equivalent, given $(\mathrm{H}_D)$ and taken over all $K$, to ERH itself. Artin holomorphy is *not* needed to state or check it (Q2b) | **[open]**, framed as the `Prop` `V9GRH.Card.ERHBeyond K`; resolved into answers, links and WH2 in Section 11 |

**Already in Lean elsewhere** (cited, not imported; source read here, not built).

| # | Claim | Mark | Where |
|---|---|---|---|
| R1 | A Dedekind zeta continuation in the sense of Definition 4.4 exists for *every* number field (`continuedDedekindZeta`, via Tate's thesis), so formal-conjectures' ERH is never vacuous; not in Mathlib | **[external]** [2, 18] | Section 6.1 |
| R2 | For quadratic $K$: $\zeta_K=\zeta\cdot L(\chi_K,\cdot)$ on $\operatorname{Re} s>1$ and off $s=1$ (`dedekindZeta_eq_mul`, `continuedDedekindZeta_eq_mul`), which is `DirichletFactorization` $K$ | **[external]** [2] | Section 6.2 |
| R3 | ERH($K$), in formal-conjectures' wording, for every abelian $K$, from $(\mathrm{H}_D)$ and Kronecker-Weber (`abelianERH_of_GRH`, `extendedRiemannHypothesis_of_algHom`) | **[external]** [18] | Section 6.2 |
| P1 | Our own Mathlib-only counterpart of R2 and of the quadratic case of R3 | proved: F17 **[Lean]** | Section 6.4 |

**Working hypotheses** (stated so that no question is left bare; never used as premises).

| # | Hypothesis | Mark |
|---|---|---|
| WH1 | The external method extends beyond Dirichlet $L$-functions, to ERH for number fields (Alpoge's stated expectation; partial claims by others) | **[open]**; Hypothesis WH1 |
| WH2 | $\mathrm{ERHBeyond}\,K$ holds for every number field $K$; equivalently (given $(\mathrm{H}_D)$) ERH holds for every $K$ | **[open]**; Hypothesis WH2 |

## 1. The idea in plain terms

This section proves nothing and uses no Lean. It tells, in classical language, the story that the rest of the paper makes precise, so that every later definition arrives with its motivation. All of it is **[classical]** unless marked otherwise.

### 1.1 Zeta, Dirichlet $L$-functions and the critical line

For $\operatorname{Re} s>1$, $\zeta(s)=\sum_{n\ge1}n^{-s}=\prod_p(1-p^{-s})^{-1}$; the product over primes (Euler's product) is the reason $\zeta$ knows about primes. $\zeta$ continues to a holomorphic function on $\mathbb{C}\setminus\{1\}$. It vanishes at $-2,-4,-6,\ldots$ (the *trivial zeros*); every other zero lies in the *critical strip* $0<\operatorname{Re} s<1$, and RH says that all of those lie on the *critical line* $\operatorname{Re} s=\tfrac12$.

A *Dirichlet character* modulo $N$ is a function $\chi:\mathbb{Z}\to\mathbb{C}$ that is periodic mod $N$, completely multiplicative, and zero exactly on the integers that share a factor with $N$. Its $L$-function is $L(\chi,s)=\sum_n\chi(n)n^{-s}=\prod_p(1-\chi(p)p^{-s})^{-1}$ for $\operatorname{Re} s>1$, again continued to $\mathbb{C}$ (with a pole at $s=1$ only for the trivial character). The example to keep in mind is $\chi_{-4}$ modulo $4$:

$$
\chi_{-4}(n)=\begin{cases}0,& n \text{ even},\\ 1,& n\equiv1 \pmod 4,\\ -1,& n\equiv3\pmod 4,\end{cases}\qquad L(\chi_{-4},s)=1-3^{-s}+5^{-s}-7^{-s}+\cdots.
$$

GRH for Dirichlet $L$-functions says that every zero of every $L(\chi,s)$ in the strip lies on $\operatorname{Re} s=\tfrac12$. That is the theorem of others this paper starts from (Section 2).

*One subtlety, explained once.* A character modulo $N$ may be *induced* from a character modulo a divisor of $N$ (it is then *imprimitive*). Its $L$-function differs from the primitive one by finitely many Euler factors $1-\chi^*(p)p^{-s}$, and these factors vanish on the line $\operatorname{Re} s=0$, outside the strip. So "all zeros on the line" is false for imprimitive characters, while "all zeros *in the strip* on the line" is true for them as soon as it is true for primitive ones. Theorem 4.15 and Proposition 4.16 make this exact.

### 1.2 Number fields, and how a prime splits

A number field $K$ is a finite extension of $\mathbb{Q}$; its ring of integers $\mathcal{O}_{K}$ plays the role of $\mathbb{Z}$, and its nonzero ideals factor uniquely into prime ideals. The *Dedekind zeta function* is

$$
\zeta_K(s)=\sum_{I\neq0}\operatorname{N}(I)^{-s}=\prod_{\mathfrak p}\bigl(1-\operatorname{N}(\mathfrak p)^{-s}\bigr)^{-1}\qquad(\operatorname{Re} s>1),
$$

the sum over nonzero ideals $I$ of $\mathcal{O}_{K}$ and the product over prime ideals $\mathfrak p$. Group the product by the rational prime $p$ below $\mathfrak p$: the factor at $p$ depends only on *how $p$ splits* in $K$, that is, into how many prime ideals and of which norms. ERH($K$) says that every zero of (the continuation of) $\zeta_K$ in the strip lies on $\operatorname{Re} s=\tfrac12$; for $K=\mathbb{Q}$ it is RH.

The whole paper rests on one observation. *If the way $p$ splits in $K$ depends only on $p$ modulo some fixed $N$*, then the factor of $\zeta_K$ at $p$ can be written with the values $\chi(p)$ of characters modulo $N$, and $\zeta_K$ becomes a product of Dirichlet $L$-functions. For $K=\mathbb{Q}(i)$ the splitting of $p$ depends on $p$ modulo $4$, and $\zeta_{\mathbb{Q}(i)}=\zeta\cdot L(\chi_{-4},\cdot)$ (worked out in Section 4.5). By class field theory this happens exactly for the *abelian* fields (Galois over $\mathbb{Q}$ with abelian group); for them the product is over a group of characters, Washington's Theorem 4.3 [23] (row C1 of Section 0). For a non-abelian field, such as the splitting field of $x^3-2$ (Galois group $S_3$), the splitting of $p$ is not decided by any congruence on $p$, and no product of Dirichlet $L$-functions equals $\zeta_K$. That is where this paper's open step lives.

### 1.3 Why Lean needs a continuation, and why one exists

Mathlib's $\zeta_K$ (`NumberField.dedekindZeta`) is only the Dirichlet series: outside $\operatorname{Re} s>1$ its value carries no meaning. So formal-conjectures states ERH($K$) for every function $Z$ that is holomorphic on $\mathbb{C}\setminus\{1\}$ and agrees with the series on $\operatorname{Re} s>1$ (Definitions 4.4 and 4.5). Two things could go wrong with such a statement, and both are settled:

* *Ambiguity:* two different $Z$. Impossible, by the identity theorem (Proposition 4.17).
* *Vacuity:* no $Z$ at all, which would make ERH($K$) trivially true in Lean. For $\mathbb{Q}$, $Z=\zeta$ (Lemma 4.18). For every number field, a $Z$ has been constructed in Lean outside Mathlib, through Tate's thesis (Section 6.1).

### 1.4 The whole argument in four lines

Suppose $\zeta_K=L(\chi_1,\cdot)\cdots L(\chi_m,\cdot)$ on $\operatorname{Re} s>1$.

* (1) The product $P=\prod_i L(\chi_i,\cdot)$ is holomorphic on $\mathbb{C}\setminus\{1\}$, so it is a continuation of $\zeta_K$.
* (2) Every continuation $Z$ equals $P$ on $\mathbb{C}\setminus\{1\}$ (identity theorem).
* (3) A zero of $Z$ in the strip is therefore a zero of some factor $L(\chi_i,\cdot)$.
* (4) GRH for Dirichlet $L$-functions puts it on $\operatorname{Re} s=\tfrac12$.

That is Theorem 4.21. The rest of the paper checks that every statement used is word for word an accepted one (RH in Mathlib, GRH and ERH in formal-conjectures, the external theorem), proves the links between them, and names precisely what is left: the fields with no such factorization (Open step O1).

### 1.5 A map of the paper

| Section | What it does |
|---|---|
| 2, 3 | What is cited (the external proof), what was checked on our machine, and the formal-conjectures packages. |
| 4 | The statements, the relations RH $\leftrightarrow$ GRH $\leftrightarrow$ ERH($\mathbb{Q}$), the reduction, and the worked example $\mathbb{Q}(i)$. |
| 5 | The card: the proved split into "factorizes" (closed) and "does not" (the open step). |
| 6 | What others have already done in Lean, what is new, and the Mathlib-only quadratic proof. |
| 7, 8 | A prior route restated; numerical sanity checks. |
| 9, 10 | The ledger of what is and is not proved; how to reproduce. |
| 11 | Every open question, each answered, linked or given a working hypothesis. |

## 2. The status of RH and Dirichlet GRH, and what was checked here

**What is cited.** Levent Alpoge, with Claude, released on 2026-11-20 a Lean 4 proof of RH and of GRH for Dirichlet $L$-functions; the announcing note [4] says "I believe I have, working with Claude, discovered a proof". Five headline theorems are stated in `src/Main.lean` of the community repository `leanprover-community/riemann-hypothesis` [10]: `riemannHypothesis` (Mathlib's `RiemannHypothesis`), `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re` (every zero of $L(\chi,s)$ with $0<\operatorname{Re} s<1$ has $\operatorname{Re} s=\tfrac12$, every modulus, primitive or not) and `LFunction_eq_zero_re_of_isPrimitive`.

**What was certified, and by whom.** The Lean FRO and Mathlib Initiative joint statement (2026-11-21) [9] certifies **the statement and proof of the Riemann Hypothesis** (Mathlib's `RiemannHypothesis`); it does **not** name, and does not certify, Dirichlet GRH. The verification report of Andrew Sutherland (MIT; last updated 2026-11-27) [20] covers the five headline theorems: the published source compiles, the five theorems depend only on the standard axioms, several independent kernels accept the export, and `lake comparator` confirms the five statements. Tao's blog post of 2026-11-20 [21] describes the proof, on very initial analysis, as appearing "to use the full power of modern developments on the Langlands program and arithmetic geometry". Luke Sernau published a shorter version on 2026-11-25 [19]; the community repository's `main` is based on its readable edition. The Alpoge note expects the Extended Riemann Hypothesis "with more time"; that is an expectation of the author, not a result (it is Working hypothesis WH1, Section 11).

**What the external proof covers.** Publicly, the method reaches *Dirichlet* $L$-functions only (with $\zeta$ as the case $N=1$). The five theorems of `src/Main.lean` are all about `riemannZeta` and `DirichletCharacter.LFunction` (read at commit `525d116` of `leanprover-community/riemann-hypothesis`, 2026-12-08). Rubinstein's independent check says of the Dirichlet statement: "It is not GRH for Dedekind zeta functions or for automorphic L-functions in general" [16]. Jaswal's guide to the archive says: "Beyond Q the archive states no Riemann hypothesis for a Dedekind zeta function" [7, p. 50]. This is the answer to Q1a of Section 11.

**Checked locally, static** **[checked locally]**. The single-file edition `ManyLineRH.lean` (163,876 lines, SHA-256 `6e63b95dab1862708caf18f077bc675a93e625af6218f2351be4b2cbd3db5add`, re-verified 2026-12-07), from `riemann-hypothesis-minimal` at commit `f7c8579` (a fork of `1337isnot1337/riemann-hypothesis-minimal` [1]), is the compact edition concatenated into one file. Static read: no `sorry`, `axiom`, `opaque`, `implemented_by`, `@[extern]`, `native_decide`, `unsafe`, `csimp`, `debug.*`, `addDecl`, `macro_rules`/`elab_rules`/`syntax`. The only metaprogram is `RHSingleFile.freshCaches` (clears two elaboration caches; adds no declaration). The four plain `Prop`s (lines 57 to 70) are explicit statements over Mathlib's `riemannZeta` and `DirichletCharacter.LFunction`; `riemannHypothesis : RiemannHypothesis` (line 163866) is Mathlib's own definition; no Mathlib name is shadowed.

**Checked locally, built and axiom-checked, 2026-12-06** **[checked locally]**. The file was built with Lean `4.35.0` (Mathlib `56a0058`): `Build completed successfully (9048 jobs)`, exit $0$, 43,028 s wall-clock on a shared machine (started 06:11, finished about 18:09 Europe/Berlin), producing `ManyLineRH.olean`. The axiom check at 18:14 Europe/Berlin (`import ManyLineRH`, then `#print axioms`) printed:

```lean
'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.grh' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Both theorems are one-line consequences of the same core: `riemannHypothesis :=` `New.zeta_zeros_on_line` `New.grh` and `LFunction_eq_zero_re :=` `New.zeros_on_line` `New.grh` (lines 163866 and 163872). **No `sorryAx`.** The other four headline theorems were not printed individually in this run; they were printed for the compact edition on 2026-12-03 with the same three axioms, and by Sutherland for the published source. The build directory was not retained; the log, the check file and its output are kept in `evidence/` (`moi28_outcome.txt`, `moi28_print_axioms.lean`, `moi28_axioms.out`). This check says that the file *as built* rests on the standard axioms only; it does not re-derive that the statements match Mathlib's, which is what the comparator checks above address.

**Consequence for this paper.** RH and Dirichlet GRH enter only as named hypotheses (the `External` slot of Section 5), never as axioms. Their statements are copied word for word (`V9GRH/Statements.lean`, from `ManyLineRH.lean` lines 57 to 70; Definition 4.6), and every link between them and the accepted statements is proved here (F3 to F7).

## 3. The formal-conjectures contributions that carry this content

The Lean content of this paper that is offered to formal-conjectures [5] is in two packages, recorded as diffs alongside the project and not changed for this revision. **Status as checked 2026-12-07 (Europe/Berlin):**

* **PR [#9593](https://github.com/google-deepmind/formal-conjectures/pull/9593)**, "feat(Millennium/RiemannHypothesis): prove ERH for $\mathbb{Q}$ is RH, and add the abelian case". Open, mergeable, no review or comment yet; head `72c5d7c`; CLA check passed.
* **Issue [#9628](https://github.com/google-deepmind/formal-conjectures/issues/9628)**, "GRH: add the critical-strip statement for all Dirichlet characters, and a test that primitivity is needed". Open, no comments. It offers a small PR, which has **not** been opened; the verified local branch is recorded with the project.

| Lean declaration (formal-conjectures) | Source | Counterpart in `V9GRH` |
|---|---|---|
| `ERH.extended_riemann_hypothesis.variants.rat_iff_riemannHypothesis` (`test`, proved) | #9593 | `erh_rat_iff_rh` |
| `ERH.isDedekindZeta_riemannZeta` (`test`, proved): `IsDedekindZeta` $\mathbb{Q}$ `riemannZeta`, so ERH for $\mathbb{Q}$ is not vacuous | #9593 | `isDedekindZeta_rat` |
| `card_ideal_rat`, `dedekindZeta_rat` (FormalConjecturesForMathlib) | #9593 | same names |
| `eqOn_compl_one_of_eqOn_re_gt_one` (identity theorem on $\mathbb{C}\setminus\{1\}$) | #9593 | `isDedekindZeta_unique` |
| `riemannZeta_trivial_of_re_nonpos` | #9593 | `trivial_of_zero_of_re_nonpos` |
| `ERH.extended_riemann_hypothesis.variants.isAbelianGalois` (`research solved`, statement only; cites Washington, GTM 83, Thm. 4.3 [23]) | #9593 | not proved here; `erh_of_factorization` is the Lean half (C2) |
| `GRH.generalized_riemann_hypothesis.variants.strip` (`research solved`, statement only) | #9628 (local branch) | statement of `DirichletLZerosOnLine` |
| `variants.strip_of_primitive` (`test`, proved), `DirichletCharacter.LFunction_primitiveCharacter_eq_zero` | #9628 (local branch) | `dirichlet_of_primitive`, `dirichlet_of_fcgrh` |
| `variants.not_primitive` (`test`, proved), `DirichletCharacter.LFunction_one_two_eq_zero` | #9628 (local branch) | none (F8 is **[Lean-FC]** only) |

The two developments (the formal-conjectures files and `V9GRH`) were written separately, on two toolchains, from the same mathematics; this paper claims that they state the same results, not that the proofs coincide. **Checks recorded for the packages:** `lake --wfail build` of the touched targets, the copyright-header script, and `#print axioms` on every new declaration: standard axioms only, except `isAbelianGalois`, which also has `sorryAx`, as expected for a statement-only theorem. For the #9628 package the `strip` statement likewise has `sorryAx`, and its four proved companions (two lemmas, two tests) do not. On 2026-12-07 the `V9GRH` counterparts `erh_rat_iff_rh`, `erh_of_factorization`, `isDedekindZeta_rat`, `isDedekindZeta_unique`, `dirichlet_of_fcgrh`, `Card.erh_all_iff` and `Card.openStep_rat` were re-checked: standard axioms only, each.

**The statements as they stand upstream.** On formal-conjectures `main` (checked 2026-12-07, `599cfdf`), `RiemannHypothesis.riemannHypothesis` and `GRH.generalized_riemann_hypothesis` (primitive characters, `trivialZeros` excluded) are `research solved`, linked to `leanprover-community/riemann-hypothesis` at the pinned commit `d27f71347abceb76cd37dc8a5fccbe556ec2be90`, and `ERH.extended_riemann_hypothesis` is `research open` for every number field.[^n1]

## 4. The statements and relations

Lean sources: `V9GRH/Statements.lean` (statements) and `V9GRH/Relations.lean` (relations). Every definition in Section 4.1 except Definition 4.8 is a copy of an accepted formalisation, with its source named; nothing there is new.

### 4.1 Statements

**Definition 4.1 (Mathlib's RH; `RiemannHypothesis`, used as is).** $\mathrm{RH}$: for every $s\in\mathbb{C}$ with $\zeta(s)=0$, $s\notin\{-2(n+1):n\in\mathbb{N}\}$ and $s\neq1$, one has $\operatorname{Re} s=\tfrac12$.

**Definition 4.2 (Trivial zeros; formal-conjectures `GRH.trivialZeros`, word for word).** For a Dirichlet character $\chi$ modulo $q$, the set $\mathcal{T}(\chi)\subset\mathbb{Z}$ is

$$
\mathcal{T}(\chi)=\begin{cases}\{-2(n+1):n\in\mathbb{N}\}, & q=1,\\ \{-2n-1:n\in\mathbb{N}\}, & q\neq1,\ \chi\text{ odd},\\ \{-2n:n\in\mathbb{N}\}, & q\neq1,\ \chi\text{ even}.\end{cases}
$$

Here $\chi$ is odd if $\chi(-1)=-1$; the decidability instance of formal-conjectures for this predicate is copied (`instDecidableOdd`), so that $\mathcal{T}$ elaborates exactly as upstream. Every element of $\mathcal{T}(\chi)$ is $\le0$ (`trivialZeros_nonpos`) **[Lean]**.

**Definition 4.3 (formal-conjectures' GRH; `FCGRH`).** $\mathrm{FCGRH}$: for every $q\ge1$, every *primitive* Dirichlet character $\chi$ modulo $q$ and every $s\in\mathbb{C}$ with $L(\chi,s)=0$ and $s\notin\mathcal{T}(\chi)$, one has $\operatorname{Re} s=\tfrac12$. This is the statement of `GRH.generalized_riemann_hypothesis` (tagged `research solved`) with its binders turned into a `Prop`.

**Definition 4.4 (Dedekind zeta continuation; formal-conjectures `ERH.IsDedekindZeta`).** Let $K$ be a number field. A function $Z:\mathbb{C}\to\mathbb{C}$ is a *Dedekind zeta continuation for $K$* if $Z$ is complex differentiable on $\mathbb{C}\setminus\{1\}$ and $Z(s)=\zeta_K(s)$ for every $s$ with $\operatorname{Re} s>1$.

**Definition 4.5 (formal-conjectures' ERH; `ERH.ExtendedRiemannHypothesis`).** $\mathrm{ERH}(K)$: for every Dedekind zeta continuation $Z$ for $K$ and every $s$ with $0<\operatorname{Re} s<1$ and $Z(s)=0$, one has $\operatorname{Re} s=\tfrac12$. Tagged `research open` upstream, for every $K$.

**Definition 4.6 (The external statements; `ManyLineRH.lean`, lines 57-70).**

* (a) `RiemannZetaZerosOnLine`: for every $s$ with $\zeta(s)=0$, $s\notin\{-2(n+1):n\in\mathbb{N}\}$ and $s\neq1$, $\operatorname{Re} s=\tfrac12$.
* (b) `DirichletLNonvanishingRightOfHalf`: for every $N\ge1$, every $\chi$ mod $N$ and every $s$ with $\operatorname{Re} s>\tfrac12$ and ($\chi\neq1$ or $s\neq1$), $L(\chi,s)\neq0$.
* (c) `DirichletLZerosOnLine`: for every $N\ge1$, every $\chi$ mod $N$ (primitive or not) and every $s$ with $0<\operatorname{Re} s<1$ and $L(\chi,s)=0$, $\operatorname{Re} s=\tfrac12$.
* (d) `PrimitiveDirichletLZerosOnLine`: the same as (c) for primitive $\chi$ only.

The external library proves all four (Lean `4.35.0`, Mathlib `56a0058`, standard axioms); it is not imported here (different toolchain, about five hours to build).

**Hypothesis 4.7 (The external Dirichlet statement).** $(\mathrm{H}_D)$: `DirichletLZerosOnLine` (Definition 4.6(c)) **[external]**. Proved by others (Section 2); in this paper it is only ever a hypothesis of a theorem, never an axiom.

**Definition 4.8 (RH on the open strip; `RHStrip`, new here).** $\mathrm{RHStrip}$: for every $s$ with $0<\operatorname{Re} s<1$ and $\zeta(s)=0$, $\operatorname{Re} s=\tfrac12$. A stepping stone, not a source statement.

**Remark 4.9 (ERH is stated over continuations).** formal-conjectures' ERH quantifies over continuations $Z$, because Mathlib's $\zeta_K$ is only the series. Definition 4.5 would be vacuously provable if no $Z$ existed. Mathematically one exists, so this is not a loophole; in Lean the situation is as follows. *Mathlib* (`v4.34.0`) has, for a general $K$, only the series, its residue at $s=1$ (`dedekindZeta_residue`) and the limit `tendsto_sub_one_mul_dedekindZeta_nhdsGT`; it contains no continuation of $\zeta_K$ for $K\neq\mathbb{Q}$. For $\mathbb{Q}$ we exhibit one, $\zeta$ itself (Lemma 4.18). *Outside Mathlib*, Alpoge's archive constructs one for every number field (`continuedDedekindZeta`; R1, Section 6.1), so in Lean's world ERH($K$) is not vacuous for any $K$.

### 4.2 Relations among RH, the external statements and formal-conjectures' GRH

**Proposition 4.10 (F3; `riemannZetaZerosOnLine_iff`).** `RiemannZetaZerosOnLine` $\Leftrightarrow$ RH, by definitional unfolding. *Status:* **[Lean]**

**Lemma 4.11 (F4; `trivial_of_zero_of_re_nonpos`).** If $\zeta(s)=0$ and $\operatorname{Re} s\le0$, then $s=-2(n+1)$ for some $n\in\mathbb{N}$. *Status:* **[Lean]**

*Proof.* Since $\zeta(0)=-\tfrac12$, $s\neq0$. Put $w=1-s$; then $\operatorname{Re} w\ge1$ and $w\ne1$, and $w\notin-\mathbb{N}$. Mathlib's functional equation (`riemannZeta_one_sub`) gives

$$
0=\zeta(s)=\zeta(1-w)=2\,(2\pi)^{-w}\,\Gamma(w)\cos\!\big(\tfrac{\pi w}{2}\big)\,\zeta(w).
$$

Here $(2\pi)^{-w}\neq0$, $\Gamma(w)\neq0$, and $\zeta(w)\neq0$ because $\operatorname{Re} w\ge1$ and $w\neq1$ (`riemannZeta_ne_zero_of_one_le_re`). Hence $\cos(\pi w/2)=0$, so $w=2k+1$ with $k\in\mathbb{Z}$; $\operatorname{Re} w\ge1$ and $w\neq1$ force $k\ge1$, and $s=1-w=-2k=-2((k-1)+1)$.

**Proposition 4.12 (F4; `rh_iff_rhStrip`).** $\mathrm{RH}\Leftrightarrow\mathrm{RHStrip}$. *Status:* **[Lean]**

*Proof.* ($\Rightarrow$) A point of the open strip is neither $1$ nor of the form $-2(n+1)$, so RH applies to it. ($\Leftarrow$) Let $\zeta(s)=0$ with $s$ not trivial and $s\neq1$. If $\operatorname{Re} s\le0$, Lemma 4.11 makes $s$ trivial, a contradiction. If $\operatorname{Re} s\ge1$, then $\zeta(s)\neq0$ (`riemannZeta_ne_zero_of_one_le_re`), a contradiction. So $0<\operatorname{Re} s<1$ and RHStrip gives $\operatorname{Re} s=\tfrac12$.

**Proposition 4.13 (F5; `rh_of_dirichletLZerosOnLine`, `rh_of_nonvanishingRightOfHalf`, `rh_of_fcgrh`).** Each of `DirichletLZerosOnLine`, `DirichletLNonvanishingRightOfHalf` and FCGRH implies RH. *Status:* **[Lean]**

*Proof.* For the trivial character $\chi=1$ modulo $1$, $L(\chi,s)=\zeta(s)$ (`LFunction_modOne_eq`). (i) `DirichletLZerosOnLine` at $\chi=1$ mod $1$ is RHStrip; conclude by Proposition 4.12. (ii) Let $0<\operatorname{Re} s<1$ with $\zeta(s)=0$. The nonvanishing form at $\chi=1$ mod $1$ gives $\zeta(z)\neq0$ for $\operatorname{Re} z>\tfrac12$, $z\neq1$; hence $\operatorname{Re} s\le\tfrac12$. If $\operatorname{Re} s<\tfrac12$: since $s\notin-\mathbb{N}$ and $s\neq1$, the functional equation $\zeta(1-s)=2(2\pi)^{-s}\Gamma(s)\cos(\pi s/2)\zeta(s)$ gives $\zeta(1-s)=0$ with $\tfrac12<\operatorname{Re}(1-s)<1$, so $1-s\neq1$, a contradiction (the mirror). Thus $\operatorname{Re} s=\tfrac12$, i.e. RHStrip, and Proposition 4.12 applies. (iii) Proposition 4.14 below, applied at $q=1$, $\chi=1$.

**Proposition 4.14 (F6; `fcgrh_one_iff_rh`, formal-conjectures' test `GRH.implies_riemannHypothesis`).** The instance of FCGRH at $q=1$, $\chi=1$ is equivalent to RH. *Status:* **[Lean]**

*Proof.* For $q=1$, $\mathcal{T}(1)=\{-2(n+1):n\in\mathbb{N}\}$, which is the trivial-zero set excluded in RH; the character $1$ mod $1$ is primitive; and $L(1,s)=\zeta(s)$. The two statements then differ only by the side condition $s\neq1$ of RH, which is automatic at a zero because $\zeta(1)\neq0$ in Mathlib (`riemannZeta_one_ne_zero`).

**Theorem 4.15 (F7, primitive suffices; `primitive_of_fcgrh`, `dirichlet_of_primitive`, `dirichlet_of_fcgrh`).**

* (i) $\mathrm{FCGRH}\Rightarrow$ `PrimitiveDirichletLZerosOnLine`.
* (ii) `PrimitiveDirichletLZerosOnLine` $\Rightarrow$ `DirichletLZerosOnLine`.
* (iii) Hence $\mathrm{FCGRH}\Rightarrow$ `DirichletLZerosOnLine`: GRH for primitive characters implies the critical-strip statement for every character.

*Status:* **[Lean]**; formal-conjectures counterpart `variants.strip_of_primitive` **[Lean-FC]**

*Proof.* (i) A point $s$ with $\operatorname{Re} s>0$ is not an element of $\mathcal{T}(\chi)\subset\mathbb{Z}_{\le0}$, so FCGRH applies to every zero in the strip. (ii) Let $\chi$ have modulus $N$ and conductor $f$, and let $\chi^*$ be the primitive character modulo $f$ inducing $\chi$. For $s\neq1$ (in particular for $0<\operatorname{Re} s<1$), Mathlib's `LFunction_changeLevel` gives

$$
L(\chi,s)=L(\chi^*,s)\prod_{p\mid N}\big(1-\chi^*(p)\,p^{-s}\big).
$$

If $L(\chi,s)=0$, either $L(\chi^*,s)=0$, and the primitive statement gives $\operatorname{Re} s=\tfrac12$; or $\chi^*(p)p^{-s}=1$ for some prime $p\mid N$, which is impossible for $\operatorname{Re} s>0$ because $|\chi^*(p)\,p^{-s}|\le p^{-\operatorname{Re} s}<1$. (iii) Compose (i) and (ii).

**Proposition 4.16 (F8, primitivity is load-bearing; formal-conjectures `variants.not_primitive`, `DirichletCharacter.LFunction_one_two_eq_zero`).** Let $\chi_0$ be the trivial character modulo $2$ and $s_0=2\pi i/\log 2$. Then $L(\chi_0,s_0)=0$, $\operatorname{Re} s_0=0$ and $s_0\notin\mathcal{T}(\chi_0)$. Consequently the statement obtained from FCGRH by deleting the hypothesis "$\chi$ primitive" is false; the restriction to $0<\operatorname{Re} s<1$ in `DirichletLZerosOnLine` is what makes that statement true for imprimitive $\chi$. *Status:* **[Lean-FC]** only; no `V9GRH` counterpart

*Proof.* For $s\neq1$, $L(\chi_0,s)=(1-2^{-s})\zeta(s)$ (Mathlib, `LFunctionTrivChar_eq_mul_riemannZeta`), and $2^{-s_0}=e^{-2\pi i}=1$, so $L(\chi_0,s_0)=0$. The point $s_0$ is not real, hence not in $\mathcal{T}(\chi_0)\subset\mathbb{Z}$, and $\operatorname{Re} s_0=0\neq\tfrac12$. The character $\chi_0$ has conductor $1\neq2$, so it is imprimitive.

### 4.3 ERH: uniqueness of the continuation, and the field $\mathbb{Q}$

**Proposition 4.17 (F9; `isDedekindZeta_unique`).** If $Z_1,Z_2$ are Dedekind zeta continuations for the same $K$, then $Z_1=Z_2$ on $\mathbb{C}\setminus\{1\}$. *Status:* **[Lean]**; formal-conjectures `eqOn_compl_one_of_eqOn_re_gt_one` **[Lean-FC]**

*Proof.* Both are holomorphic, hence analytic, on the open set $\mathbb{C}\setminus\{1\}$, which is connected. They agree on the open set $\{\operatorname{Re} s>1\}$, a neighbourhood of $2$. By the identity theorem they agree on $\mathbb{C}\setminus\{1\}$.

**Lemma 4.18 (F10; `card_ideal_rat`, `dedekindZeta_rat`, `isDedekindZeta_rat`).**

* (i) For every $n\in\mathbb{N}$, $\mathcal{O}_{\mathbb{Q}}$ has exactly one ideal of absolute norm $n$.
* (ii) $\zeta_\mathbb{Q}(s)=\zeta(s)$ for $\operatorname{Re} s>1$.
* (iii) $\zeta$ is a Dedekind zeta continuation for $\mathbb{Q}$; in particular $\mathrm{ERH}(\mathbb{Q})$ is not vacuous.

*Status:* **[Lean]**; formal-conjectures `isDedekindZeta_riemannZeta` **[Lean-FC]**

*Proof.* (i) Transport along the ring isomorphism $\mathcal{O}_{\mathbb{Q}}\cong\mathbb{Z}$, which preserves absolute norms; in $\mathbb{Z}$ the ideals of norm $n$ are exactly $(n)$ (`Int.ideal_span_absNorm_eq_self`). (ii) By (i) the coefficients of the series $\zeta_\mathbb{Q}$ are all $1$, so it is the series of $\zeta$ on $\operatorname{Re} s>1$. (iii) $\zeta$ is differentiable on $\mathbb{C}\setminus\{1\}$ (`differentiableOn_riemannZeta`), and (ii) gives the agreement on $\operatorname{Re} s>1$.

**Theorem 4.19 (F11; `erh_rat_iff_rh`).** $\mathrm{ERH}(\mathbb{Q})\Leftrightarrow\mathrm{RH}$. *Status:* **[Lean]**; formal-conjectures `variants.rat_iff_riemannHypothesis` **[Lean-FC]**

*Proof.* ($\Rightarrow$) Apply $\mathrm{ERH}(\mathbb{Q})$ to the continuation $Z=\zeta$ of Lemma 4.18(iii): this is RHStrip, and Proposition 4.12 gives RH. ($\Leftarrow$) Let $Z$ be a continuation for $\mathbb{Q}$ and $0<\operatorname{Re} s<1$, $Z(s)=0$. Then $s\neq1$, so $Z(s)=\zeta(s)$ by Proposition 4.17 and Lemma 4.18(iii); RH, in the form RHStrip, gives $\operatorname{Re} s=\tfrac12$.

### 4.4 The reduction

**Definition 4.20 (Dirichlet factorization; `DirichletFactorization`).** A number field $K$ has a *Dirichlet factorization* if there are $m\in\mathbb{N}$, moduli $N_1,\dots,N_m\ge1$ and Dirichlet characters $\chi_i$ mod $N_i$ such that $\zeta_K(s)=\prod_{i=1}^m L(\chi_i,s)$ for every $s$ with $\operatorname{Re} s>1$. A named predicate, not an axiom. Classical for abelian $K$ (C1); not in Mathlib for any $K\neq\mathbb{Q}$; proved for every quadratic $K$ from Mathlib alone (Theorem 6.1), and in Lean outside Mathlib (R2).

**Theorem 4.21 (F12, the reduction; `erh_of_factorization`).** Assume $(\mathrm{H}_D)$. If $K$ has a Dirichlet factorization, then $\mathrm{ERH}(K)$. *Status:* **[Lean]** from the named hypothesis

*Proof.* Let $P(s)=\prod_i L(\chi_i,s)$. Each factor is differentiable at every $s\neq1$, so $P$ is differentiable on $\mathbb{C}\setminus\{1\}$, and $P=\zeta_K$ on $\operatorname{Re} s>1$: $P$ is a Dedekind zeta continuation for $K$. Let $Z$ be any continuation and $0<\operatorname{Re} s<1$, $Z(s)=0$. Then $s\neq1$, and $Z(s)=P(s)$ by Proposition 4.17, so $L(\chi_i,s)=0$ for some $i$, and $(\mathrm{H}_D)$ gives $\operatorname{Re} s=\tfrac12$.

**Lemma 4.22 (`dirichletFactorization_rat`).** $\mathbb{Q}$ has a Dirichlet factorization, with one factor, the character modulo $1$. *Status:* **[Lean]**

*Proof.* $L(1,s)=\zeta(s)$ for $1$ mod $1$, and $\zeta_\mathbb{Q}=\zeta$ on $\operatorname{Re} s>1$ by Lemma 4.18(ii).

### 4.5 A worked example: $K=\mathbb{Q}(i)$

This subsection walks the reduction through the first field beyond $\mathbb{Q}$, step by step. Steps 1-4 are **[classical]**; the coefficient identity of Step 3 is also **[numerical]** up to $3000$ (F16); Steps 5-7 are Theorem 4.21 specialised, which is **[Lean]** *given* the factorization of Step 3; that factorization is **[Lean]** for every quadratic field from Mathlib alone (Theorem 6.1), though not in Mathlib itself.

**Step 1: the field.** $K=\mathbb{Q}(i)$, $\mathcal{O}_{K}=\mathbb{Z}[i]$, and the norm of $a+bi$ is $a^2+b^2$. $\mathbb{Z}[i]$ is a principal ideal domain, so an ideal of norm $n$ is $(a+bi)$ with $a^2+b^2=n$, counted up to the four units $\pm1,\pm i$.

**Step 2: count the ideals.** Let $a_K(n)$ be the number of ideals of norm $n$, so $\zeta_K(s)=\sum_n a_K(n)n^{-s}$. For small $n$:

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 25 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $a_K(n)$ | 1 | 1 | 0 | 1 | 2 | 0 | 0 | 1 | 1 | 2 | 3 |
| $\sum_{d\mid n}\chi_{-4}(d)$ | 1 | 1 | 0 | 1 | 2 | 0 | 0 | 1 | 1 | 2 | 3 |

For instance, norm $5$: $(2+i)$ and $(2-i)$; norm $9$: only $(3)$, since $3$ is not a sum of two squares; norm $25$: $(2+i)^2$, $(2-i)^2$ and $(5)$. Counting elements instead of ideals multiplies by the four units: $5=a^2+b^2$ has the $8=4\cdot2$ solutions $(\pm1,\pm2)$, $(\pm2,\pm1)$ (Jacobi's two-square formula, $r_2(n)=4\sum_{d\mid n}\chi_{-4}(d)$).

**Step 3: why the two rows agree.** Split the Euler product by the rational prime $p$:

$$
\begin{array}{lll} p=2: & (2)=(1+i)^2 \text{ (ramified)}, & \text{factor } (1-2^{-s})^{-1}=(1-2^{-s})^{-1}(1-\chi_{-4}(2)2^{-s})^{-1},\\[2pt] p\equiv1\ (4): & (p)=\mathfrak p\,\bar{\mathfrak p} \text{ (split)}, & \text{factor } (1-p^{-s})^{-2}=(1-p^{-s})^{-1}(1-\chi_{-4}(p)p^{-s})^{-1},\\[2pt] p\equiv3\ (4): & (p) \text{ prime, norm } p^2 \text{ (inert)}, & \text{factor } (1-p^{-2s})^{-1}=(1-p^{-s})^{-1}(1-\chi_{-4}(p)p^{-s})^{-1}. \end{array}
$$

In every case the factor of $\zeta_K$ is the factor of $\zeta$ times the factor of $L(\chi_{-4},\cdot)$, because $\chi_{-4}(2)=0$, $\chi_{-4}(p)=1$ for $p\equiv1$ and $\chi_{-4}(p)=-1$ for $p\equiv3$. Multiplying over $p$:

$$
\zeta_{\mathbb{Q}(i)}(s)=\zeta(s)\,L(\chi_{-4},s)\qquad(\operatorname{Re} s>1),
$$

equivalently $a_K=1*\chi_{-4}$ (Dirichlet convolution), which is the second row of the table. This is $\mathrm{DirichletFactorization}\,\mathbb{Q}(i)$ (Definition 4.20) with $m=2$: $\chi_1$ the character $1$ modulo $1$ (whose $L$-function is $\zeta$) and $\chi_2=\chi_{-4}$ modulo $4$.

**Step 4: the continuation, and a consistency check.** $P(s)=\zeta(s)L(\chi_{-4},s)$ is holomorphic on $\mathbb{C}\setminus\{1\}$: $L(\chi_{-4},\cdot)$ is entire because $\chi_{-4}$ is not trivial, and $\zeta$ has its only pole at $1$. At $s=1$, $P$ has a simple pole with residue $L(\chi_{-4},1)=1-\tfrac13+\tfrac15-\cdots=\tfrac{\pi}{4}$ (Leibniz). The class number formula predicts the same number: for $\mathbb{Q}(i)$ (no real places, one complex place, class number $1$, regulator $1$, four roots of unity, discriminant $-4$) the residue is $2\pi\cdot1\cdot1/(4\cdot\sqrt4)=\pi/4$. Mathlib has this residue for every $K$ (`dedekindZeta_residue`); Mathlib itself does not contain $P$ as a continuation of $\zeta_K$.

**Step 5: uniqueness.** Any continuation $Z$ of $\zeta_{\mathbb{Q}(i)}$ equals $P$ on $\mathbb{C}\setminus\{1\}$ (Proposition 4.17).

**Step 6: the zeros.** If $0<\operatorname{Re} s<1$ and $Z(s)=0$, then $\zeta(s)=0$ or $L(\chi_{-4},s)=0$, and $(\mathrm{H}_D)$ at modulus $1$ or $4$ gives $\operatorname{Re} s=\tfrac12$. So ERH holds for $\mathbb{Q}(i)$, given the external theorem. The zeros of $\zeta_{\mathbb{Q}(i)}$ in the strip are those of $\zeta$ together with those of $L(\chi_{-4},\cdot)$; the scan of Section 8 found, among them, $\tfrac12+6.0209\ldots i$ (from $L(\chi_{-4},\cdot)$) and $\tfrac12+14.1347\ldots i$ (from $\zeta$), on the line, to working precision.

**Step 7: what Lean has for $\mathbb{Q}(i)$.** In `V9GRH`, Theorem 4.21 performs Steps 4-6 for every $K$; `V9Quad.dedekindZeta_eq_mul` is Step 3 for every quadratic field (here $D=-4$, $\chi_D=\chi_{-4}$ at level $16$; see Theorem 6.1), and `V9Quad.erh_quadratic` is the whole walk-through, given $(\mathrm{H}_D)$. Outside Mathlib, Step 3 is Alpoge's `dedekindZeta_eq_mul` (every quadratic field, R2), and the conclusion ERH($\mathbb{Q}(i)$) is a theorem of `senamakel/abelian-erh`: $\mathbb{Q}(i)$ is the cyclotomic field $\mathbb{Q}(\zeta_4)$, so its `cyclotomic_extendedRiemannHypothesis_of_GRH` applies with $N=4$ (R3). The general lesson: for a factorizing $K$ the hard analytic input is entirely the Dirichlet theorem; the field contributes only bookkeeping of how primes split.

## 5. The card: proved floor, one open step

Lean source: `V9GRH/Card.lean`. The card scaffolding comes from D6's `ProofPhase` API, bundled unchanged: `OpenStep name P` and `External source P` are transparent labels (`abbrev`) for the proposition $P$, so a theorem takes them as ordinary hypotheses, and every open step and every external input of the project can be found by searching for the label. Neither is an axiom.

**Definition 5.1 (The input; `Card.Input`).** An input is a number field $K$ together with an inhabitant of `External "Alpoge (with Claude) 2026, LFunction_eq_zero_re; ..." DirichletLZerosOnLine`, that is, a proof of $(\mathrm{H}_D)$ supplied from outside.

**Definition 5.2 (The open step; `Card.ERHBeyond`).** For a number field $K$,

```lean
ERHBeyond K := OpenStep "ERH where zeta_K is not a finite product of Dirichlet L-functions"
                 (Not DirichletFactorization K -> ExtendedRiemannHypothesis K)
```

In words: $\mathrm{ERHBeyond}\,K$ is the proposition "if $K$ has no Dirichlet factorization, then $\mathrm{ERH}(K)$".

**Open step O1 (`ERHBeyond K`).** $\mathrm{ERHBeyond}\,K$ for every number field $K$ such that $\zeta_K$ is not a finite product of Dirichlet $L$-functions. *Status:* **[open]**

This is the single open step of the paper. It is not proved here, and by Theorem 5.5 it is not reduced here. Section 11 (Q3) gives its resolution in the paper's sense: an answer (it is the frontier), links to the cases already established in Lean (quadratic and abelian $K$), and Working hypothesis WH2.

**Theorem 5.3 (F13, the card's proved structure; `Card.problem`).** For every input $(K,h)$ with $h:(\mathrm{H}_D)$: $\mathrm{ERHBeyond}\,K\Rightarrow\mathrm{ERH}(K)$. The card's conclusion is formal-conjectures' $\mathrm{ERH}(K)$. *Status:* **[Lean]**

*Proof.* By cases on $\mathrm{DirichletFactorization}\,K$. If it holds, Theorem 4.21 gives $\mathrm{ERH}(K)$ from $h$ without the open step. If not, the open step applied to its negation gives $\mathrm{ERH}(K)$.

**Corollary 5.4 (`Card.openStep_rat`, `Card.erh_rat_of_external`).** $\mathrm{ERHBeyond}\,\mathbb{Q}$ holds, and $(\mathrm{H}_D)\Rightarrow\mathrm{ERH}(\mathbb{Q})$ (equivalently RH, Theorem 4.19). *Status:* **[Lean]**

*Proof.* The premise of $\mathrm{ERHBeyond}\,\mathbb{Q}$ contradicts Lemma 4.22. Then Theorem 5.3 at the input $(\mathbb{Q},h)$.

**Theorem 5.5 (F13; `Card.erh_all_iff`).** Assume $(\mathrm{H}_D)$. Then

$$
\big(\forall K:\ \mathrm{ERH}(K)\big)\iff\big(\forall K:\ \mathrm{ERHBeyond}\,K\big),
$$

$K$ ranging over number fields. *Status:* **[Lean]**

*Proof.* ($\Rightarrow$) $\mathrm{ERH}(K)$ implies the implication $\mathrm{ERHBeyond}\,K$. ($\Leftarrow$) Theorem 5.3 at each input $(K,h)$.

**Remark 5.6 (What the card adds: the proved split).**

* (i) *$K$ with a Dirichlet factorization:* no open step; the external theorem suffices (Theorem 4.21). Closed in Lean for $\mathbb{Q}$ (Corollary 5.4).
* (ii) *Abelian $K\neq\mathbb{Q}$:* the factorization is classical (C1), so the gap is a **formalisation** target, not a conjecture, and it is a gap in *Mathlib* only: the quadratic factorization and ERH for abelian $K$ are already in Lean outside Mathlib (R2, R3; Section 6). For quadratic $K$ it is closed here from Mathlib alone: $\zeta_K=\zeta\cdot L(\chi_D,\cdot)$, and so ERH($K$) from the external theorem (Theorem 6.1).
* (iii) *The rest (non-abelian $K$):* the single open step $\mathrm{ERHBeyond}\,K$, **[open]**. Here $\zeta_K$ factors into Artin $L$-functions, some of dimension $>1$, and Artin's holomorphy conjecture is open for those individual factors. That does *not* obstruct ERH($K$): ERH($K$) is about $\zeta_K$ alone, whose continuation is Hecke's (via Tate's thesis, in Lean outside Mathlib, R1), not Artin's (Q2b). Whether the external method reaches these fields is Q1b, resolved by Working hypothesis WH1.

**Remark 5.7 (Honest weaknesses of the card).**

* (1) $\mathrm{ERHBeyond}\,K$ is *defined* as "ERH for $K$ where there is no factorization", so by Theorem 5.5 it is, at all $K$ at once, the whole of ERH; the card names the open part, it does not reduce it.
* (2) For abelian $K\neq\mathbb{Q}$, $\mathrm{DirichletFactorization}\,K$ is mathematically true, so $\mathrm{ERHBeyond}\,K$ is mathematically a true implication with a false premise; the Lean gap there is a missing formalisation (class field theory), not a conjecture, and outside Mathlib it is already closed (R3). The genuinely open content is therefore non-abelian $K$.
* (3) For $K\neq\mathbb{Q}$, Mathlib has no continuation of $\zeta_K$, so a Mathlib-only proof of $\mathrm{ERH}(K)$ must first construct one; outside Mathlib one exists for every $K$ (Remark 4.9, R1).
* (4) The floor is small next to the open part: the proved split is real, but it is a split.
* (5) The factorizing half of the split is not new in Lean: others have it for quadratic and abelian $K$ (Section 6). What this paper adds there is the match with the accepted statements and the explicit split, not the first Lean proof.

## 6. Related work: what already exists in Lean, and what is new

Earlier revisions of this paper said that the Dirichlet factorization, and ERH for any $K\neq\mathbb{Q}$, are "not in Mathlib". That is true, but it left out that both already exist *in Lean, outside Mathlib*, and so it overstated what a Lean proof here would add. This section corrects that, and then records our own Mathlib-only quadratic proof (Section 6.4). The sources below were read on 2026-12-08 at the commits named; they were not built here, and they are not imported (different toolchains). **[external]** for their content; **[checked locally]** only in the sense that the declarations quoted were read in the source.

### 6.1 The continuation of $\zeta_K$, for every number field

Alpoge's archive [2] is the 2026-11-20 submission, preserved as the repository `homeowmorphism/riemann-hypothesis-original`. Its file `TateThesis/DedekindZetaContinuation.lean` (under `src/GroundTheory/GlobalFields/`) proves, for an arbitrary `[NumberField K]` (lines 40, 47 and 52):

```lean
def continuedDedekindZeta : Complex -> Complex
theorem continuedDedekindZeta_eq {s : Complex} (hs : 1 < s.re) :
    continuedDedekindZeta K s = dedekindZeta K s
theorem differentiableOn_continuedDedekindZeta :
    DifferentiableOn Complex (continuedDedekindZeta K) {1}^c
```

The two theorems are, conjunct for conjunct, formal-conjectures' predicate `IsDedekindZeta` for $K$ and $Z=$ `continuedDedekindZeta` $K$ (Definition 4.4), with `dedekindZeta` Mathlib's series. The repository `senamakel/abelian-erh` [18] packages exactly this as the theorem `isDedekindZeta_continuedDedekindZeta`. The construction goes through Tate's thesis (the completed and normalised Dedekind zeta functions of the same directory), that is, Hecke's continuation, not Artin's. It is **not** in Mathlib: Mathlib `v4.34.0`, `NumberTheory/NumberField/DedekindZeta.lean`, has the series `dedekindZeta`, the residue `dedekindZeta_residue` and `tendsto_sub_one_mul_dedekindZeta_nhdsGT`, and no continuation.

### 6.2 ERH for quadratic fields: already in Lean, twice

**(a) Alpoge's archive: the factorization.** `AnalyticClassNumber/Quadratic.lean`, namespace `GroundTheory.Global.Quadratic`, for `K` with `[Algebra.IsQuadraticExtension Rat K]` (line 76), at lines 156 and 165:

```lean
theorem dedekindZeta_eq_mul {s : Complex} (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s * DirichletCharacter.LFunction (kronecker K) s
theorem continuedDedekindZeta_eq_mul {s : Complex} (hs : s != 1) :
    continuedDedekindZeta K s =
      riemannZeta s * DirichletCharacter.LFunction (kronecker K) s
```

Writing $\zeta$ as $L(1\bmod 1,\cdot)$ (Mathlib's `LFunction_modOne_eq`), the first is exactly $\mathrm{DirichletFactorization}\,K$ (Definition 4.20) with two factors. With the archive's own Dirichlet theorem, ERH($K$) for every quadratic $K$ is then the four-line argument of Theorem 4.21. Jaswal's guide draws exactly that conclusion and adds that the archive itself states no Riemann hypothesis for a Dedekind zeta function beyond $\mathbb{Q}$, and the factorization after continuation only for quadratic fields [7, p. 50].

**(b) `senamakel/abelian-erh`: the theorem, for every abelian field.** This repository [18] copies formal-conjectures' `ERH.ExtendedRiemannHypothesis` word for word (the same statement as Definition 4.5) and proves (`AbelianERH/Subfield.lean`, lines 262 and 272):

```lean
theorem extendedRiemannHypothesis_of_algHom
    (hGRH : DirichletLZerosOnLine) (K : Type*) [Field K] [NumberField K]
    {N : Nat} [NeZero N] (phi : K ->a[Rat] CyclotomicField N Rat) :
    ERH.ExtendedRiemannHypothesis K
theorem abelianERH_of_GRH (hGRH : DirichletLZerosOnLine)
    (hKW : KroneckerWeberStatement) : AbelianERHStatement
```

so ERH($K$) for every subfield of a cyclotomic field from $(\mathrm{H}_D)$, and for every abelian $K$ with Kronecker-Weber as a second hypothesis; its `Unconditional/` part discharges both from the archive. Every quadratic field is abelian, so this covers ERH for quadratic $K$. Its README reports standard axioms only and no `sorry`; it describes its own factorization as $E$-twisted (a correction factor $E$, zero-free on $\operatorname{Re} s>0$, built from the primes dividing the modulus), not the exact one of (a), and the repository calls itself "in progress". The same README names a third repository, `TauCetiProject/TauCeti`, as proving the exact factorization for cyclotomic and quadratic fields; we have not read that repository.

### 6.3 What is new, and what is not

| Claim | New? | Why |
|---|---|---|
| ERH for quadratic or abelian $K$, as mathematics | no | Classical from Dirichlet GRH: C1, Washington Thm. 4.3 [23]. |
| The same in Lean | no | (a) and (b) above. |
| The continuation of $\zeta_K$ in Lean | no | R1, every $K$. |
| Quadratic ERH from Mathlib alone | yes: F17 | Before F17, no Lean proof used Mathlib alone; Mathlib itself has neither the continuation nor the factorization for any $K\neq\mathbb{Q}$, and F17 is not upstreamed. |
| This paper's contribution | -- | F17; the match of every statement with the accepted ones (F3-F11); the explicit split (Section 5); and the teaching. |

In one line: our quadratic ERH is **the first from Mathlib alone, not the first in Lean, and not new to mathematics**; it is conditional on $(\mathrm{H}_D)$, the external input, which is not proved here.

### 6.4 ERH for every quadratic field, from Mathlib alone

For a quadratic field $K$ with discriminant $D$, let $\chi_D$ be the Kronecker character: modulo $|D|$, $n\mapsto\bigl(\tfrac{n}{|D|}\bigr)$ (Jacobi symbol) if $D\equiv1\pmod 4$; modulo $4|D|$, $n\mapsto\bigl(\tfrac{D}{n}\bigr)$ on odd $n$ and $0$ on even $n$ if $D\equiv0\pmod 4$.

**Theorem 6.1 (F17; `V9Quad.dedekindZeta_eq_mul`, `V9Quad.dirichletFactorization_quadratic`, `V9Quad.erh_quadratic`).** Let $K$ be a number field with `[Algebra.IsQuadraticExtension Rat K]`. Then (i) $\zeta_K(s)=\zeta(s)\,L(\chi_D,s)$ for $\operatorname{Re} s>1$; (ii) $\mathrm{DirichletFactorization}\,K$; (iii) $(\mathrm{H}_D)\Rightarrow\mathrm{ERH}(K)$, in formal-conjectures' wording. *Status:* **[Lean]** (`V9Quad`, Mathlib alone) from the named hypothesis

*Proof, as formalised.* (i) Compare coefficients, $a_K=1*\chi_D$. Both sides are multiplicative: the ideal count because $(I,J)\mapsto IJ$ is a bijection from pairs of norms $(m,n)$, $\gcd(m,n)=1$, to ideals of norm $mn$ (`card_absNorm_mul`). At a prime power, Mathlib's $\mathcal{O}_{K}\cong\mathbb{Z}[\omega]$ with $\omega^2=\lfloor D/4\rfloor+(D\bmod 4)\,\omega$ makes Kummer-Dedekind apply at every $p$; the factorisation of $X^2-(D\bmod4)X-\lfloor D/4\rfloor$ modulo $p$ gives inert, split or ramified, and in each case $a_K(p^k)=\sum_{i\le k}\chi_D(p)^i$ (`card_absNorm_prime_pow`, `kroneckerFun_prime`), exactly as in Step 3 of Section 4.5. (ii) From (i), with $\chi_1=1$ modulo $1$. (iii) Theorem 4.21.

**Checked.** Lean `v4.37.0-rc2`, Mathlib `master` at `9f5e3ee`; imports Mathlib only; seven files, 877 lines (`Kronecker`, `IdealCount`, `PrimePower`, `Splitting`, `LocalCount`, `Reduction`, `Factorization`); no `sorry`, `axiom`, `admit` or `native_decide`; `#print axioms` of the three theorems above and of `idealCount_eq`, `card_absNorm_mul`, `card_absNorm_prime_pow`, `kroneckerFun_prime`: `[propext, Classical.choice, Quot.sound]` (re-run 2026-12-08, `Check.lean`).

**Caveats.**

* (i) "Mathlib alone" describes the proof's imports. It is **not** in Mathlib: nothing has been upstreamed, no pull request opened, nothing pushed.
* (ii) The reduction is *copied*, not imported, because `V9GRH` is pinned to Lean `v4.34.0` and cannot be imported on Mathlib `master`: `V9Quad/Reduction.lean` repeats the three statements, the uniqueness lemma, `DirichletFactorization` (`Relations.lean:258-260`) and `erh_of_factorization` (`:264-275`). Statements and proofs are identical to `V9GRH/Statements.lean` and `V9GRH/Relations.lean`; only docstrings are shortened.
* (iii) The level of $\chi_D$ is $|D|$ for $D\equiv1$ and $4|D|$ for $D\equiv0\pmod4$, a multiple of the conductor $|D|$ in the second case; but $\chi_D$ takes the same value at every $n$ as the primitive character modulo $|D|$, so its $L$-function, and the factorization, are unaffected.
* (iv) The one quadratic-field fact used beyond the ring-of-integers isomorphism is Mathlib's `QuadraticField.isFundamentalDiscr_discr` (`Int.IsFundamentalDiscr`), and only its first part, $D\bmod4\in\{0,1\}$; being a fundamental discriminant is not needed.
* (v) Mathlib already supplies Kummer-Dedekind (`Ideal.primesOverSpanEquivMonicFactorsMod`) and the quadratic ring of integers, so Mathlib pull request [#44156](https://github.com/leanprover-community/mathlib4/pull/44156) (the splitting of primes in quadratic fields) was not used.
* (vi) Like every result here that uses $(\mathrm{H}_D)$, part (iii) of Theorem 6.1 is conditional on the external Alpoge theorem, which is cited, not proved here.

## 7. A prior route: Masullo's trace-formula gap

This is not a second proof of GRH, and not equally valid as one. It is a prior route, restated against this paper's statements, whose one open step is equivalent to the conclusion.

**The draft and the formalization.** Alessandro Maria Masullo, *The Music of the Primes* [13] (draft, 940 pp., released 2026-11-20; unrefereed, with the author's statement that it is unfinished), claims GRH for the Hecke $L$-functions of every number field via a trace formula. The open formalization `mccorvie/riemann-masullo` [14] (Apache 2.0) isolates the route's one unproved statement as `traceFormula_exteriorZeros`: the zeros outside the band $|\operatorname{Re} s-\tfrac12|<\alpha$ cancel, for every width $\alpha>0$. That project proved the gap equivalent to GRH at the trace formula, over every number field (`introTrace_exterior_cancellation_iff_all_zeros_in_window`, `introTrace_cofinal_exterior_cancellation_iff_critical_line`; its merged pull requests #5853 and #7211). Our Mathlib-only restatement was offered as [mccorvie/riemann-masullo#7519](https://github.com/mccorvie/riemann-masullo/pull/7519) (open; 18 theorems, standard axioms only, Lean/Mathlib `v4.36.0`), whose own description says that it "adds no mathematics the project lacks". This project does not import that PR and did not rebuild it.

**The card is circular.** `masullo_gap_iff_grh` says that the gap at every width is GRH. So the card "open step gives conclusion" is proved and empty: the named hypothesis carries the whole claim.

**Restated here** (`V9GRH/Masullo.lean`; F14). Let $f:\mathbb{C}\to\mathbb{C}$ and $\alpha\in\mathbb{R}$.

**Definition 7.1 (`OnLine`, `Gap`).** $\mathrm{OnLine}(f)$: every zero of $f$ with $0<\operatorname{Re} s<1$ has $\operatorname{Re} s=\tfrac12$. $\mathrm{Gap}(f,\alpha)$: every zero of $f$ with $0<\operatorname{Re} s<1$ has $|\operatorname{Re} s-\tfrac12|<\alpha$.

**Lemma 7.2 (`gap_of_half_le`, `onLine_iff_gap`).** (i) If $\alpha\ge\tfrac12$, then $\mathrm{Gap}(f,\alpha)$ for every $f$. (ii) $\mathrm{OnLine}(f)\Leftrightarrow\forall\alpha>0:\ \mathrm{Gap}(f,\alpha)$. *Status:* **[Lean]**

*Proof.* (i) $0<\operatorname{Re} s<1$ gives $|\operatorname{Re} s-\tfrac12|<\tfrac12\le\alpha$. (ii) ($\Rightarrow$) $|\operatorname{Re} s-\tfrac12|=0<\alpha$. ($\Leftarrow$) If a strip zero had $\operatorname{Re} s\neq\tfrac12$, the gap at $\alpha=|\operatorname{Re} s-\tfrac12|>0$ would fail at $s$.

**Proposition 7.3 (F14; `masullo_gap_iff_rh`, `masullo_gap_iff_dirichlet`, `masullo_gap_of_dirichlet`, `masullo_gap_iff_erh`, `masullo_gap_iff_erhBeyond`).**

* (i) $(\forall\alpha>0:\ \mathrm{Gap}(\zeta,\alpha))\Leftrightarrow\mathrm{RH}$.
* (ii) $(\forall N,\chi,\ \forall\alpha>0:\ \mathrm{Gap}(L(\chi,\cdot),\alpha))\Leftrightarrow(\mathrm{H}_D)$; in particular the left side follows from the external proof.
* (iii) For every number field $K$: $(\forall Z$ continuation for $K$, $\forall\alpha>0:\ \mathrm{Gap}(Z,\alpha)) \Leftrightarrow\mathrm{ERH}(K)$; for $\mathbb{Q}$ this is RH (Theorem 4.19).
* (iv) If $K$ has no Dirichlet factorization, the left side of (iii) is equivalent to $\mathrm{ERHBeyond}\,K$.

*Status:* **[Lean]**

*Proof.* Each item is Lemma 7.2(ii) applied pointwise: (i) with Proposition 4.12, since $\mathrm{OnLine}(\zeta)$ is RHStrip; (ii) since $(\mathrm{H}_D)$ is $\mathrm{OnLine}(L(\chi,\cdot))$ for all $\chi$; (iii) since $\mathrm{ERH}(K)$ is $\mathrm{OnLine}(Z)$ for all continuations $Z$; (iv) from (iii), because under $\neg\mathrm{DirichletFactorization}\,K$ the implication $\mathrm{ERHBeyond}\,K$ is equivalent to $\mathrm{ERH}(K)$.

So this route closes, given the external Dirichlet theorem, the Dirichlet gap; what it leaves is the same open step that this paper already names, $\mathrm{ERHBeyond}$. Hecke characters are not in Mathlib `v4.34.0` and are not stated in Lean here.

## 8. Numerics

Script: `numerics/lfun_zeros.py` **[numerical]**. Zeros of $L(s,\chi)$ for $\zeta$, $\chi_{-3}$, $\chi_{-4}$, the quadratic and a complex character mod $5$, and $\chi_8$, with $0<t<30$: local minima of $|L(\tfrac12+it)|$, refined by `findroot` from $\operatorname{Re} s=0.6$ (so that the line is not built in); 54 zeros, each with $\operatorname{Re} s-\tfrac12$ zero to 30 digits and $|L|<10^{-33}$. First zeros agree with the classical tables ($14.1347\ldots$, $8.0397\ldots$, $6.0209\ldots$). The scan is not a completeness check (no Turing method) and says nothing about zeros elsewhere: it checks conventions, not GRH. The $\mathbb{Z}[i]$ check confirms the coefficients of $\zeta_{\mathbb{Q}(i)}=\zeta\cdot L(\chi_{-4},\cdot)$ up to $3000$, the first case of C1, numerically only. Recorded output, not re-run for this revision.

## 9. What is and is not proved

**Proved in Lean, assuming only the named hypothesis $(\mathrm{H}_D)$ where indicated** (`V9GRH/Relations.lean`, `Card.lean`, `Masullo.lean`; line numbers as of this revision, Lean sources unchanged since revision 4).

| What | Where |
|---|---|
| `RiemannZetaZerosOnLine` $\leftrightarrow$ `RiemannHypothesis` (Prop. 4.10) | `Relations.lean:33` |
| RH $\Leftrightarrow$ RH on the open strip (Prop. 4.12) | `Relations.lean:118` |
| external Dirichlet statement $\Rightarrow$ RH; formal-conjectures' GRH $\Rightarrow$ RH, $\Rightarrow$ primitive external statement $\Rightarrow$ all characters (Props. 4.13, 4.14, Thm. 4.15) | `Relations.lean:122,126,152,161,179,289,311` |
| Dedekind-zeta continuation is unique; $\mathbb{Q}$'s continuation is $\zeta$; ERH($\mathbb{Q}$) $\Leftrightarrow$ RH (Prop. 4.17, Lemma 4.18, Thm. 4.19) | `Relations.lean:189,235,241,245` |
| **Reduction**: Dirichlet factorization of $\zeta_K$ $+$ $(\mathrm{H}_D)$ $\Rightarrow$ ERH($K$); $\mathbb{Q}$ factorizes (Thm. 4.21, Lemma 4.22) | `Relations.lean:258` (def), `:264`, `:278` |
| **Card**: `problem`, `openStep_rat`, `erh_rat_of_external`, `erh_all_iff` (Section 5) | `Card.lean:49,62,65,75` |
| Masullo gap $\Leftrightarrow$ RH / Dirichlet statement / ERH($K$) / $\mathrm{ERHBeyond}\,K$ (Prop. 7.3) | `Masullo.lean:72,76,99,111` |
| **Quadratic $K$** (Mathlib alone, Lean `v4.37.0-rc2`; not upstreamed): $\zeta_K=\zeta\cdot L(\chi_D,\cdot)$, `DirichletFactorization` $K$, $(\mathrm{H}_D)\Rightarrow$ ERH($K$) (Thm. 6.1) | `V9Quad/Factorization.lean:80,113,120` |

**Dependency map.** `depmap.log` (written 2026-12-06 05:40 Europe/Berlin by `check.sh`): 69 entries (13 are compiler-generated structure machinery for `Card.Input`), 68 on the standard axioms, and one (`V9GRH.instDecidableOdd`) on `propext` and `Quot.sound` only; no `sorryAx`; `restsOn` empty everywhere; the external and open statements appear only as hypotheses (`hypsOn`). Recorded, not re-run for revisions 4-5 (no Lean file changed); the key theorems above were re-checked separately on 2026-12-07. Dependency DAG (`dag/CHAIN.md`): 110 nodes, 272 direct edges, 114 implied by longer paths, 158 after reduction.

**Not proved here:** RH; Dirichlet GRH (external, cited); ERH for any non-quadratic $K\neq\mathbb{Q}$, and ERH for quadratic $K$ without $(\mathrm{H}_D)$; $\mathrm{DirichletFactorization}\,K$ for any non-quadratic $K\neq\mathbb{Q}$ (classical for abelian $K$, not in Mathlib); $\mathrm{ERHBeyond}\,K$ for any $K\neq\mathbb{Q}$ (for $\mathbb{Q}$ it holds, Corollary 5.4); any new zero-free region; any statement about Hecke or general automorphic $L$-functions; any Clay statement. Each of these is either a theorem of others (cited, Sections 2 and 6), classical (C1), or the open step O1, which Section 11 resolves into answers, links and a working hypothesis.

**Positivity.** The card has no inner-product, reflection or intersection-form positivity in its hypotheses (`Card.lean:34-59`; `hypsOn` in `depmap.log`). Weil's explicit-formula positivity [24] is a *consequence of* RH (in the full criterion, equivalent to it), so using it to prove RH or ERH would be circular; it is not used here. We take no position on how the external proof works. One public roadmap [15] describes it as a Landau-type [8] positivity step reducing the theorem to a one-sided bound; we have not verified that description against the source. For a reading of the mechanism with files and lines, see Jaswal's guide [7] (Sections 2-4, read at the level of its table of contents and of p. 50; Q6 of Section 11).

## 10. Reproduce

`./check.sh` (about 30 s once built) rebuilds, writes `depmap.log`, exports `dag/`, writes `dag/CHAIN.md`, and searches the sources for `sorry`, `axiom` and `native_decide`. Numerics: `python numerics/lfun_zeros.py` (mpmath 1.4.1, about 25 s). The external proof: the single-file edition documented in Section 2 (Lean `4.35.0`; the 2026-12-06 build took 43,028 s on a shared machine), with the axiom-check receipt in `evidence/`. The card scaffolding (`Problem`, `OpenStep`, `External`) is in `ProofPhase/`, bundled with the project and unchanged (Apache 2.0). The formal-conjectures packages are the diffs of [PR #9593](https://github.com/google-deepmind/formal-conjectures/pull/9593) and of the branch offered in [issue #9628](https://github.com/google-deepmind/formal-conjectures/issues/9628); their recorded checks are described in Section 3. The quadratic project `v9-quadratic-erh` (Lean `v4.37.0-rc2`; `lake-manifest.json` pins Mathlib `9f5e3ee2890d150b4b0cd169c90365256c03287b`): `lake build` (about 14 s with the Mathlib cache), then `lake env lean Check.lean` prints the axiom receipt of Section 6.4; `NOTES.md` summarises it. It is a standalone local project, not yet committed to the repository.

## 11. Open questions: each answered, linked, or given a hypothesis

**The rule.** Every question this paper raises ends in exactly one of three resolutions: **Answer** (settled here, or by the cited sources, with the reason given), **Link** (settled elsewhere; we point to where), or **Hypothesis** (a numbered working hypothesis, marked **[open]**, with the evidence for it, and never used as a premise). A question that would need more than one resolution is split into sub-questions, so that each part gets exactly one.

### Q1. The reach of the external method

**Q1a. Which $L$-functions does the external (Alpoge) method reach, as published?**  
*Answer.* Dirichlet $L$-functions only, $\zeta$ being the case $N=1$. The five theorems of `src/Main.lean` in `leanprover-community/riemann-hypothesis` [10] are all statements about `riemannZeta` and `DirichletCharacter.LFunction`. Rubinstein: "It is not GRH for Dedekind zeta functions or for automorphic L-functions in general" [16]. Jaswal: "Beyond Q the archive states no Riemann hypothesis for a Dedekind zeta function" [7, p. 50]. (The archive's quadratic factorization, R2, gives ERH for quadratic $K$ by a short deduction that the archive does not itself state; Q3b.)

**Q1b. Does the method reach ERH for fields with no Dirichlet factorization?**  
*Hypothesis.*

**Working hypothesis WH1 (the method extends).** The external method extends beyond Dirichlet $L$-functions to ERH for number fields, at least for some fields with no Dirichlet factorization. *Status:* **[open]**; not a premise of anything here

*Evidence, all of it claims, none of it a result here and none of it machine-checked:*

* Alpoge's announcement: "I expect, with more time, the Extended Riemann Hypothesis too" [4].
* His archive of statements without proofs [3] (described file by file in [17]) contains the file `ExtendedRiemannHypothesis.lean`, which states, for every number field $F$, that some differentiable $Z$ equals $(s-1)\zeta_F(s)$ on $\operatorname{Re} s>1$ and has all its zeros with $\operatorname{Re} s>0$ on $\operatorname{Re} s=\tfrac12$. The file ends in the line `theorem statement : Statement := sorry`: a statement, not a proof.
* Baiying Liu, arXiv:2612.00545v2 [11], *claims* ERH for the Dedekind zeta function of every totally real or CM field; the abstract says the comparison of covolume bounds "gives a one-sided bound for a centered prime remainder". A preprint, not refereed here, not checked in Lean. Such fields include non-abelian ones, so the claim, if correct, would reach beyond Dirichlet factorization.
* Lee Marshall, Zenodo record 24662279 [12]: a *conditional*, paper-only reduction extending the method to Hecke $L$-functions of real quadratic fields ("Not peer reviewed and not checked in Lean").

*What would confirm WH1:* a closed Lean term of formal-conjectures' `ERH.ExtendedRiemannHypothesis` $K$, on the standard axioms, for one $K$ with no Dirichlet factorization.

### Q2. Continuations and Artin holomorphy

**Q2a. Does the continuation $Z$ of Definition 4.4 exist in Lean for $K\neq\mathbb{Q}$?**  
*Link.* Yes, for every number field, outside Mathlib: Alpoge's `continuedDedekindZeta` with `continuedDedekindZeta_eq` and `differentiableOn_continuedDedekindZeta` [2], packaged as `isDedekindZeta_continuedDedekindZeta` in [18] (Section 6.1). Not in Mathlib, which has the series and its residue only (Remark 4.9).

**Q2b. Is Artin's holomorphy conjecture needed to state or to check $\mathrm{ERHBeyond}\,K$?**  
*Answer.* No. $\mathrm{ERH}(K)$, and hence $\mathrm{ERHBeyond}\,K$, is a statement about $\zeta_K$ alone; both are already stated as Lean `Prop`s in `V9GRH` against Mathlib only (Definitions 4.5 and 5.2), and the continuation that keeps them non-vacuous is built through Hecke and Tate's thesis, not through Artin $L$-functions (Q2a). Artin's conjecture is open only for the *individual* Artin factors $L(\rho,s)$ of $\zeta_K$ when $K$ is non-abelian; it would matter only for a proof that goes factor by factor. This narrows the framing of earlier revisions, which listed Artin holomorphy as an obstacle to the open step itself.

### Q3. The open step $\mathrm{ERHBeyond}\,K$

**Q3a. Does this paper reduce $\mathrm{ERHBeyond}$?**  
*Answer.* No. Given $(\mathrm{H}_D)$, $\mathrm{ERHBeyond}\,K$ for all $K$ is equivalent to ERH for all number fields (Theorem 5.5, `erh_all_iff`). It is the frontier, named, not shrunk.

**Q3b. Where are cases of it already established?**  
*Link.* For every abelian $K$, ERH($K$) is proved in Lean from $(\mathrm{H}_D)$ and Kronecker-Weber (`abelianERH_of_GRH`, `extendedRiemannHypothesis_of_algHom` [18]); for every quadratic $K$ the exact factorization is in Lean (`dedekindZeta_eq_mul`, `continuedDedekindZeta_eq_mul` [2]), from which Theorem 4.21's argument gives ERH($K$) (Section 6.2); and for every quadratic $K$ it is proved here from Mathlib alone, given $(\mathrm{H}_D)$ (Theorem 6.1). (For these $K$ the premise of $\mathrm{ERHBeyond}\,K$ is false, so what is established is ERH($K$) itself.)

**Q3c. Is $\mathrm{ERHBeyond}\,K$ true for every $K$?**  
*Hypothesis.*

**Working hypothesis WH2 (the open step holds).** $\mathrm{ERHBeyond}\,K$ holds for every number field $K$; equivalently, given $(\mathrm{H}_D)$, ERH holds for every number field. *Status:* **[open]**; not a premise of anything here

*Evidence:* it is the classical expectation that ERH is true; it holds, in Lean, for every abelian $K$ (Q3b); and it is the shape of Alpoge's stated (unproved) `ExtendedRiemannHypothesis` file and the content of Liu's claim for totally real and CM fields (Q1b). We add the guess that a proof for non-abelian $K$ will treat $\zeta_K$ as a whole, through its Hecke continuation, rather than through Artin factors, since that route needs no case of Artin's conjecture (Q2b).

### Q4. The next formalisation target

**Q4a. Is ERH for quadratic fields provable from Mathlib alone?**  
*Answer.* Yes, given $(\mathrm{H}_D)$: Theorem 6.1 (`V9Quad.erh_quadratic`), not upstreamed.

**Q4b. What next?**  
*Answer.* Upstreaming the factorization $\zeta_K=\zeta\cdot L(\chi_D,\cdot)$ to Mathlib, which is unconditional and needs no $(\mathrm{H}_D)$; and, beyond it, the abelian case (C1), for which a non-Mathlib Lean proof exists (R3).

### Q5. A formal-conjectures statement of the open step

**Q5. Should $\mathrm{ERHBeyond}$ be offered to formal-conjectures as a statement?**  
*Answer.* Not as it stands: by Theorem 5.5 it would add a named split, not a smaller conjecture. The upstream gap that is real is the abelian variant `isAbelianGalois`, today `research solved` and statement only (Section 3); a proof of it exists in Lean outside formal-conjectures (R3).

### Q6. How the external proof works

**Q6. What is the mechanism of the external proof?**  
*Link.* This paper takes no position and uses only the statement. Readings of the mechanism: Jaswal's guide [7] (from the five theorems back to their inputs, with files and lines), the public roadmap [15], and Tao's first analysis [21]; Alpoge's own description is in [4]. None of these descriptions was checked here against the Lean source.

### Q7. Masullo's route

**Q7. Does Masullo's trace-formula gap give anything beyond the Dirichlet case?**  
*Answer.* Not in this paper's sense: for a field with no Dirichlet factorization, the gap at every width is exactly $\mathrm{ERHBeyond}\,K$ (Proposition 7.3(iv)), the same open step.

## Appendix A. Provenance and notes on earlier GUID material (not needed to read this paper)

This paper grew from GUID v8 D6 [6] (Part IV, GRH) and from the IM repository (`Arsenal/GRH.lean`, adapted here, not imported). Two observations about D6, kept for the record; no D6 file is changed:

* D6's GRH card has the open step `ScaleSign`; for finite models of zeta's strip zeros it follows from Mathlib's RH (`d6_open_step_of_rh`), and in the finite model with multiplicity weights it is equivalent to the card's conclusion (`d6_open_iff_concl`), so that card restates its conclusion.
* The labels "(the statement; open)" in D6's `ProofPhase/API/GRH.lean` and `ETM/CardBox.lean` are stale since 2026-11-21: RH is a theorem of others. Likewise the source strings "... certified by Lean FRO and Mathlib Initiative 2026-11-21" in `V9GRH/Card.lean` overstate the joint statement for the Dirichlet GRH part (Section 2): the joint statement [9] certifies RH only, not Dirichlet GRH. formal-conjectures now pins the external library at commit `d27f71347abc...` (Section 3), while `V9GRH/Statements.lean` and those source strings still name the single-file edition and Lean `4.35.0`. The Lean sources were deliberately not edited in this revision.

## Appendix B. References

Entries without a note to the contrary were each checked against their source on 2026-12-07, and their links were re-checked on 2026-12-08; entries noted "Added in the LaTeX edition" name sources that the text names without a list entry in the Markdown edition; entries noted "Added in Revision 6" were fetched and read on 2026-12-08.

* [1] 1337isnot1337. riemann-hypothesis-minimal. GitHub repository; the single-file edition `ManyLineRH.lean` was read from a fork at commit `f7c8579`. Added in the LaTeX edition (named in Section 1 of the Markdown). URL: <https://github.com/1337isnot1337/riemann-hypothesis-minimal>.
* [2] L. Alpoge. riemann-hypothesis-original (the Lean submission of 2026-11-20, preserved). GitHub repository `homeowmorphism/riemann-hypothesis-original`, read at commit `dfb571ff830b527224f1af09b00c7cccfc3b7ab3`; files `src/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean` (lines 40, 47, 52) and `src/GroundTheory/GlobalFields/AnalyticClassNumber/Quadratic.lean` (lines 76, 156, 165). Added in Revision 6. Source read, not built here; Lean `v4.33.1`. URL: <https://github.com/homeowmorphism/riemann-hypothesis-original>.
* [3] L. Alpoge. statements_only.tar.gz (forty-one Lean statement files). Added in Revision 6. Downloaded 2026-12-08: 69,913 bytes, SHA-256 beginning `8320c39d8c43ba74`; file `ExtendedRiemannHypothesis.lean` ends in `theorem statement : Statement := sorry`. URL: <https://alpo.ge/statements_only.tar.gz>.
* [4] L. Alpoge. [Note announcing the Lean proof], 20 November 2026. Read: author statement and the "with more time" quote. URL: <https://alpo.ge/remark.pdf>.
* [5] google-deepmind. formal-conjectures. GitHub repository; `FormalConjectures/Millennium/RiemannHypothesis.lean` on `main` at `599cfdf`; pull request #9593; issue #9628. URL: <https://github.com/google-deepmind/formal-conjectures>.
* [6] S. Hrovat. Grand Unified Information Duality v8: The Millennium Prize Problem type as seen through DMP, with certified settling. Draft 6, `docs/paper/D6` of the repository `StevenHrovat/gravity`, 26 November 2026. Added in the LaTeX edition (named in Appendix A of the Markdown). URL: <https://github.com/StevenHrovat/gravity>.
* [7] M. Jaswal. The Riemann hypothesis for Dirichlet $L$-functions [after Levent Alpoge]. Version 2, 55 pp., 21 November 2026. Added in Revision 6. Section 8, p. 50 read (the quadratic factorization and the sentence quoted). URL: <https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf>.
* [8] E. Landau. Ueber einen Satz von Tschebyschef. Math. Ann., 61:527-550, 1906. Journal volume year 1906; the roadmap cites 1905. Cited only for the non-negative-coefficients theorem named in the roadmap.
* [9] Lean FRO and Mathlib Initiative. Lean verification of the Riemann Hypothesis. Joint statement, 21 November 2026. Read: certifies the Riemann Hypothesis; does not name Dirichlet GRH. URL: <https://leanprover-community.github.io/blog/posts/riemann-hypothesis/>.
* [10] leanprover-community. riemann-hypothesis. GitHub repository, files `README.md` and `src/Main.lean`. The five headline theorems as listed in Section 1. URL: <https://github.com/leanprover-community/riemann-hypothesis>.
* [11] B. Liu. On the Extended Riemann Hypothesis for totally real and CM fields. Preprint, `arXiv:2612.00545v2`, 3 December 2026. Added in Revision 6. Abstract read; v1 of 2026-11-30, v2 of 2026-12-03. Not refereed, not checked in Lean. URL: <https://arxiv.org/abs/2612.00545v2>.
* [12] L. Marshall. Extending Alpoge's method to Hecke $L$-functions of real quadratic fields: a conditional reduction. Preprint, Zenodo record 24662279 (resolves to version 24662280, DOI `10.5281/zenodo.24662280`), 29 November 2026. Added in Revision 6. Record metadata read through the Zenodo API; the record says "Not peer reviewed and not checked in Lean". URL: <https://zenodo.org/records/24662279>.
* [13] A. M. Masullo. The Music of the Primes. Unrefereed draft, 940 pp., 20 November 2026. Page count and status from the README of `mccorvie/riemann-masullo`.
* [14] mccorvie. riemann-masullo. GitHub repository (Apache 2.0); pull requests #5853 and #7211 (merged 2026-11-23 and 2026-11-24), #7519 (open). URL: <https://github.com/mccorvie/riemann-masullo>.
* [15] rh-lean-roadmap. A Roadmap to the Alpoge-Claude Lean Proof of the Riemann Hypothesis, 21 November 2026. URL: <https://rh-lean-roadmap.github.io/rh-lean-roadmap/>.
* [16] M. Rubinstein. GRH Lean Check: an independent check of the Lean proof of RH and GRH. Added in Revision 6. Quoted sentence read there. URL: <https://mrubinst.github.io/grh-lean-verification/>.
* [17] M. Rubinstein. Alpoge's 41 Lean files described. Draft 0.5, 7 December 2026. Added in Revision 6. Hosted on Rubinstein's site; the page names its drafting tools. Agrees with our download on the archive's size and hash. URL: <https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/>.
* [18] senamakel. abelian-erh: the extended Riemann hypothesis for abelian number fields from GRH for Dirichlet $L$-functions, in Lean. GitHub repository, read at commit `b0ef73a` (2026-11-25); files `README.md`, `AbelianERH/Subfield.lean` (lines 262, 272), `Unconditional/AbelianERHUnconditional.lean`. Added in Revision 6. Source read, not built here; Lean `v4.36.0`; the repository describes itself as "in progress". URL: <https://github.com/senamakel/abelian-erh>.
* [19] L. Sernau. lsernau/grh-lean. GitHub repository, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, 25 November 2026. Commit exists, author and date confirmed. URL: <https://github.com/lsernau/grh-lean>.
* [20] A. Sutherland. Verification files for the Lean proof of the Riemann Hypothesis. Read; page last updated 2026-11-27. URL: <https://math.mit.edu/~drew/grh/>.
* [21] T. Tao. Unforced Euler singularity, unforced Navier-Stokes singularity, and the Generalized Riemann Hypothesis. Blog post, 20 November 2026. Quoted phrase read there. URL: <https://terrytao.wordpress.com/2026/11/20/unforced-euler-singularity-unforced-navier-stokes-singularity-and-the-generalized-riemann-hypothesis/>.
* [22] The Mathlib Community. Mathlib, the Lean mathematical library. GitHub repository `leanprover-community/mathlib4`; this project uses `v4.34.0`. Added in the LaTeX edition (named throughout the Markdown). URL: <https://github.com/leanprover-community/mathlib4>.
* [23] L. C. Washington. Introduction to Cyclotomic Fields, volume 83 of Graduate Texts in Mathematics. Springer, New York, second edition, 1997. Chapter 4 (pp. 30-46), Theorem 4.3: for a group $X$ of Dirichlet characters and $K$ the associated field, $\zeta_K(s)=\prod_{\chi\in X}L(s,\chi)$ (theorem text read in a scan of the book; chapter pages from the Springer table of contents).
* [24] Andre Weil. Sur les formules explicites de la theorie des nombres premiers. Meddelanden Lunds Univ. Mat. Sem., supplementary volume dedicated to Marcel Riesz, pp. 252-265, 1952. Zbl 0049.03205; Collected Papers II, Springer 1979, pp. 570-583. Added in the LaTeX edition, copied from the GUID v8 D6 bibliography. URL: <https://link.springer.com/doi/10.1007/978-1-4757-1705-1_60>.

[^ai]: Prepared with AI assistance, and reviewed by the author.
[^n1]: The Lean card (`V9GRH/Statements.lean`) names formal-conjectures commit `590d934` for its copies, while this paper references `main` at `599cfdf`. Both commits exist: `590d934` (2026-12-05) is the last of three script-only commits by the author on a branch off `main` at `ea8e3e1` (2026-11-26), not a commit of `main`; `599cfdf` (2026-12-07) is on `main`. The two statement files copied here, `FormalConjectures/Millennium/RiemannHypothesis.lean` and `FormalConjecturesForMathlib/NumberTheory/DirichletCharacter/Basic.lean`, are byte-identical at both commits (checked 2026-12-08).
