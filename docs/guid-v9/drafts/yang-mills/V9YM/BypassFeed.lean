/-
GUID v9 / Yang-Mills: the single-scale bypass wired, compiled, to `HandoverSide 2` and to D6's `FineOneBox`
(2026-12-10, round 5 follow-up). Released under Apache 2.0.

Claim discipline. Everything here is [Lean] FROM the stated hypotheses; no `NoFixedPoint`, no continuity of `τ`, no
perturbative start is used. What is still assumed, and NOT derived from the Wilson action:
* the continuum twist angle `F J` of the bypass lies above `π/8 + η` (or tends to a limit above `π/8 + η`);
* the lattice angles `arctan (c i J)` are within `η` of it at the doubling `J`, for every cutoff `i` (artefact control);
* the pointwise twist ratio `c i J` of the slab kernel `K i J` (infimum over boundary configurations, `hpt`);
* `CentreSym` of the slabs and the identification `FineStructureByPaths`.
In the existential (confinement) form, `CentreSym` and `FineStructureByPaths` are assumed at EVERY doubling `J`, because
the doubling that crosses is produced by the argument, not chosen in advance. `FineOneBox T` itself does not depend on `J`.
-/
import V9YM.NoFixedPointFeed
import V9YM.FixedPointReduction

open Real ProofPhase ProofPhase.Unified ProofPhase.OneBox Filter Topology

namespace V9YM.BypassFeed

/-- **Continuum crossing + artefact control at one doubling `J` ⇒ `HandoverSide 2`** (no `NoFixedPoint`). -/
theorem handoverSide_of_continuum {ι : Type*} {Xf : ι → ℕ → Type*} [∀ i j, Fintype (Xf i j)]
    [∀ i j, AddAction (ZMod 2) (Xf i j)] (K : ∀ i j, Xf i j → Xf i j → ℝ) (c : ι → ℕ → ℝ) {F : ℕ → ℝ} {η : ℝ} (J : ℕ)
    (hJ : π / 8 + η < F J) (hart : ∀ i, |arctan (c i J) - F J| ≤ η)
    (hK : ∀ i x y, 0 ≤ K i J x y) (hpt : ∀ i (k : ZMod 2) x y, c i J * K i J x y ≤ K i J x (k +ᵥ y)) :
    HandoverSide 2 (fun i => K i J) :=
  V9YM.NoFixedPointFeed.handoverSide_of_crossing (Xf := fun i => Xf i J) hK (fun i => c i J)
    (V9YM.FixedPointReduction.cross_of_continuum (θ := fun i j => arctan (c i j)) hJ hart) hpt

/-- **Continuum crossing + artefact control at one doubling `J` ⇒ D6's O1 (`FineOneBox`)**, given centre symmetry and the
identification `FineStructureByPaths` for the slabs at `J`. No `NoFixedPoint`. -/
theorem fineOneBox_of_continuum (T : Tuning) {ι : Type} {Xf : ι → ℕ → Type} [∀ i j, Fintype (Xf i j)]
    [∀ i j, AddAction (ZMod 2) (Xf i j)] (K : ∀ i j, Xf i j → Xf i j → ℝ) (c : ι → ℕ → ℝ) {F : ℕ → ℝ} {η : ℝ} (J : ℕ)
    (hJ : π / 8 + η < F J) (hart : ∀ i, |arctan (c i J) - F J| ≤ η)
    (hK : ∀ i x y, 0 ≤ K i J x y) (hpt : ∀ i (k : ZMod 2) x y, c i J * K i J x y ≤ K i J x (k +ᵥ y))
    (hcs : ∀ i, CentreSym 2 (K i J))
    (hF : FineStructureByPaths T 2 (fun i => K i J) 7 ((Lside - 1 : ℕ) : ℝ) (Lside ^ 4)) : FineOneBox T :=
  fineOneBox_of_handoverSide_identification T (Xf := fun i => Xf i J) hK hcs
    (handoverSide_of_continuum K c J hJ hart hK hpt) hF

/-- **Confinement form ⇒ `FineOneBox`**: the continuum angle tends to a limit above `π/8 + η`, the lattice angles are within
`η` of it at every doubling (artefact control), and the slab hypotheses hold at every doubling. No `NoFixedPoint`.
(For the 't Hooft criterion `Z_tw/Z → 1` the limit is `π/4`; see `room_at_confinement`.) -/
theorem fineOneBox_of_confinement (T : Tuning) {ι : Type} {Xf : ι → ℕ → Type} [∀ i j, Fintype (Xf i j)]
    [∀ i j, AddAction (ZMod 2) (Xf i j)] (K : ∀ i j, Xf i j → Xf i j → ℝ) (c : ι → ℕ → ℝ) {F : ℕ → ℝ} {η lim : ℝ}
    (hlim : Tendsto F atTop (𝓝 lim)) (hgap : π / 8 + η < lim) (hart : ∀ i J, |arctan (c i J) - F J| ≤ η)
    (hK : ∀ i j x y, 0 ≤ K i j x y) (hpt : ∀ i j (k : ZMod 2) x y, c i j * K i j x y ≤ K i j x (k +ᵥ y))
    (hcs : ∀ i j, CentreSym 2 (K i j))
    (hF : ∀ J, FineStructureByPaths T 2 (fun i => K i J) 7 ((Lside - 1 : ℕ) : ℝ) (Lside ^ 4)) : FineOneBox T := by
  obtain ⟨J, hJ⟩ := (hlim.eventually (lt_mem_nhds hgap)).exists
  exact fineOneBox_of_continuum T K c J hJ (fun i => hart i J) (fun i x y => hK i J x y) (fun i k x y => hpt i J k x y)
    (fun i => hcs i J) (hF J)

end V9YM.BypassFeed
