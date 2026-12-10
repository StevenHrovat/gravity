/-
GUID v9 / Hodge, step 1: what the Hodge conjecture can be stated against in Lean today.
Released under Apache 2.0.
-/
import ProofPhase.Unified.HodgeAPI

/-!
# The Hodge conjecture, and what it can be stated against

**The Clay statement** (Deligne) **[classical]**. Let `X` be a smooth projective variety over `ℂ`.
A *Hodge class* is a class in `H^{2p}(X, ℚ)` whose image in `H^{2p}(X, ℂ)` lies in the `(p,p)` part
of the Hodge decomposition. The **Hodge conjecture** says every Hodge class is a rational linear
combination of classes of algebraic subvarieties of codimension `p`.

**What is available to state it against (checked on the box, 2026-12-06).**

* **formal-conjectures**: has **no** Hodge file. `FormalConjectures/Millennium/` contains only
  `PvsNP`, `BSD`, `RiemannHypothesis`, `NavierStokes`, `Poincare`; there is no accepted
  formalisation of the Hodge conjecture, of a Hodge class, or of the cycle class map. So, unlike the
  GRH paper (which states against `ERH.ExtendedRiemannHypothesis`) and the BSD paper (weak BSD),
  there is **nothing in formal-conjectures to copy**. This is stated, not shown, in Lean.

* **Mathlib `v4.34.0`**: has `AlgebraicGeometry.AlgebraicCycle X R` (a locally-finite-support
  function `X → R` on a scheme; Giles 2026) but **no cycle class map**, **no Chow group / rational
  equivalence to cohomology**, **no Hodge decomposition**, **no Kaehler package**, and **no de Rham /
  singular comparison** for a complex variety. `H^{2p}(X, ℚ)`, "the `(p,p)` classes", and "the class
  of a subvariety" are therefore **not expressible** as objects tied to a variety. Only the abstract
  linear algebra survives.

* **D6's card** (copied verbatim into `ProofPhase.Unified.HodgeAPI`, from gravity): states the
  conjecture as the submodule inclusion `hodge ≤ alg` inside one `OpenStep` slot, on a **free**
  `ℚ`-module `V` with two **free** submodules `hodge`, `alg`. Faithful as a *shape*; see
  `V9Hodge.Relations` for why a free input makes the card certify non-geometry (the vacuity), and for
  the partial tie back to Deligne's definition that current Mathlib does allow.

So the honest state is: **the Hodge conjecture can be written in Lean only as an abstract submodule
inclusion; it cannot be tied to any variety in current Mathlib, and essentially nothing specific to
Hodge can be proved — only general positivity (Cauchy–Schwarz) and the diagram-chase skeleton of the
known cases, each resting on classical facts supplied as named `External` hypotheses.**
-/

noncomputable section

namespace V9Hodge

open ProofPhase.API ProofPhase.API.Hodge ProofPhase.Hodge

/-- **The abstract Hodge inclusion**: the describable (`hodge`) classes are among the ones that
`exist` (`alg`). This is D6's `HodgeConjecture` with its label stripped; definitionally the same. It
is the *real* conjecture only when `i` is a faithful geometric input, which current Mathlib cannot
certify (see `Relations`). -/
def HodgeInclusion (i : Input) : Prop := i.hodge ≤ i.alg

/-- `HodgeInclusion` is exactly D6's `HodgeConjecture` open step. -/
theorem hodgeInclusion_eq_conjecture (i : Input) : HodgeInclusion i = HodgeConjecture i := rfl

end V9Hodge
