/-
GUID v9 / Poincare-SU(N), step 2: the statements this paper is stated against, copied from accepted
sources or named as external/open. Released under Apache 2.0.
-/
import Mathlib
import ProofPhase.API

/-!
# The statements this paper is stated against

Nothing here is new. The 3-manifold Poincare conjecture is **Perelman's theorem** (external anchor),
stated not reproved. The SU(N) / Lie-group material is *topological rigidity* (surgery theory), which
Mathlib `v4.34.0` cannot express (no structure sets, no surgery L-groups). So each rigidity fact is a
named `External` (proved in the literature or in D6's paper-level surgery computation) or an `OpenStep`
(genuinely unproved). The one Lean content lives in `Rigidity.lean`, on abstract `RigidityData`.

Sources, pinned:
* **Perelman** (Ricci flow with surgery, 2002-2003; accepted; Clay prize 2010): the 3-manifold Poincare
  conjecture and geometrization.
* **Wang**, arXiv:1810.08478v1 (2018), Thm 1.1 & Cor 1.2: closed smooth/topological 8-manifolds
  homotopy equivalent to `SU(3)` are diffeomorphic/homeomorphic to it — SU(3) rigid (A.3j, N = 3).
* **Kreck-Lueck**, arXiv:math/0509238v1 (2005), Thm 1.1 (the surgery criterion): `M` is a Borel
  ("rigid") manifold iff `ho-aut_π(M)` acts transitively on `S^top(M)`; strongly Borel iff
  `|S^top(M)| = 1`. This is the criterion `RigidityData.Rigid` abstracts.
* **Kervaire-Milnor** (1963): the groups `Θ_n` of homotopy spheres; `Θ_10 = Z/6`, `Θ_14 = Z/2` (used in
  the smooth parts of A.5j, A.5p).
* **D6**, `docs/paper/D6`, rows 0.24, A.3j, A.3k, A.5i-A.5v, II.4d, II.4g; `docs/unified/G2-SP2-RIGIDITY.md`.
  IM commit 6b37eb2 (`arsenal/Arsenal/Rigidity.lean`, `Observable.lean`); gravity commit d0593d0
  (`ProofPhase/ETM/G2Rigidity.lean`).
-/

noncomputable section

namespace V9POINCARE

open ProofPhase.API (OpenStep External)

/-! ## The external anchor: Perelman's theorem (copied from IM `Arsenal.Problems.PoincareStatement`) -/

/-- **The 3-manifold Poincare conjecture**, topological form (Mathlib-expressible): every simply
connected, compact Hausdorff topological manifold locally modelled on `ℝ³` (closed) is homeomorphic to
`S³`. This is **Perelman's theorem** (2002-2003), the external anchor; it is *not* reproved here and the
SU(N) material below is *not* an extension of it. -/
def PoincareStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [SimplyConnectedSpace M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Perelman's proof, named as external (accepted; not formalised in Lean, so outside). -/
abbrev Perelman : Prop :=
  External "Perelman 2002-2003: the Poincare conjecture (Ricci flow with surgery); accepted, Clay 2010; not formalised"
    PoincareStatement

/-- The anchor is used exactly as the statement it names (transparent label). -/
theorem poincare_of_perelman (h : Perelman) : PoincareStatement := h

end V9POINCARE
