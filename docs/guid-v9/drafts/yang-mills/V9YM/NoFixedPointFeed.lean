/-
GUID v9 / Yang-Mills: the NoFixedPoint chain wired, compiled, to `HandoverSide 2` and to D6's `FineOneBox` (2026-12-10, round 5).
Released under Apache 2.0.

Claim discipline. Everything here is [Lean] FROM the named hypotheses. Still assumed (not derived from the Wilson action):
`NoFixedPoint` (+ continuity of `τ`), the artefact bound, the perturbative start, `CentreSym`, `FineStructureByPaths`.
-/
import V9YM.Angle
import V9YM.GridSum
import V9YM.NoFixedPoint

open Real ProofPhase ProofPhase.Unified ProofPhase.OneBox

namespace V9YM.NoFixedPointFeed

/-- **Crossing ⇒ `HandoverSide 2`** (the one-line wiring that was recorded uncompiled in `NoFixedPointFeed.lean.txt`). -/
theorem handoverSide_of_crossing {ι : Type*} {Xf : ι → Type*} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod 2) (Xf i)]
    {Kh : ∀ i, Xf i → Xf i → ℝ} (hK : ∀ i x y, 0 ≤ Kh i x y) (c : ι → ℝ)
    (hcross : ∀ i, π / 8 < arctan (c i))
    (hpt : ∀ i (k : ZMod 2) x y, c i * Kh i x y ≤ Kh i x (k +ᵥ y)) : HandoverSide 2 Kh :=
  let h := V9YM.NoFixedPoint.handover_inputs_of_crossing hK c hcross hpt
  V9YM.Angle.handoverSide_of_twistAngle hK h.1 h.2.1 h.2.2

/-- **NoFixedPoint ⇒ `HandoverSide 2` at the crossing slabs**, uniformly in the cutoff: the full chain, compiled. -/
theorem handoverSide_of_noFixedPoint {ι : Type*} {Xf : ι → ℕ → Type*} [∀ i j, Fintype (Xf i j)]
    [∀ i j, AddAction (ZMod 2) (Xf i j)] {τ : ℝ → ℝ} {a : ℝ} (ha : a ≤ π / 8)
    (hτ : ContinuousOn τ (Set.Icc a (π / 8))) (hnf : V9YM.NoFixedPoint.NoFixedPoint τ a (π / 8)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (K : ∀ i j, Xf i j → Xf i j → ℝ) (c η : ι → ℕ → ℝ),
      (∀ i j x y, 0 ≤ K i j x y) →
      (∀ i j (k : ZMod 2) x y, c i j * K i j x y ≤ K i j x (k +ᵥ y)) →
      (∀ i j, η i j ≤ δ / 2) → (∀ i, a ≤ arctan (c i 0)) →
      (∀ i j, a ≤ arctan (c i j) → arctan (c i j) ≤ π / 8 →
        τ (arctan (c i j)) - η i j ≤ arctan (c i (j + 1))) →
      ∃ J : ι → ℕ, (∀ i, J i ≤ N) ∧ HandoverSide 2 (fun i => K i (J i)) := by
  obtain ⟨δ, hδ, N, h⟩ := V9YM.NoFixedPoint.chain (Xf := Xf) ha hτ hnf
  refine ⟨δ, hδ, N, fun K c η hK hpt hη h0 hs => ?_⟩
  obtain ⟨J, hJN, hc0, hθ, hP⟩ := h K c η hK hpt hη h0 hs
  exact ⟨J, hJN, V9YM.Angle.handoverSide_of_twistAngle (Xf := fun i => Xf i (J i)) (fun i => hK i (J i)) hc0 hθ hP⟩

/-- **NoFixedPoint ⇒ D6's O1 (`FineOneBox`)**, given the hand-over slabs at the crossing doublings are the ones the
identification `FineStructureByPaths` speaks about, and centre symmetry. -/
theorem fineOneBox_of_noFixedPoint (T : ProofPhase.Tuning) {ι : Type} {Xf : ι → ℕ → Type}
    [∀ i j, Fintype (Xf i j)] [∀ i j, AddAction (ZMod 2) (Xf i j)] {τ : ℝ → ℝ} {a : ℝ} (ha : a ≤ π / 8)
    (hτ : ContinuousOn τ (Set.Icc a (π / 8))) (hnf : V9YM.NoFixedPoint.NoFixedPoint τ a (π / 8)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (K : ∀ i j, Xf i j → Xf i j → ℝ) (c η : ι → ℕ → ℝ),
      (∀ i j x y, 0 ≤ K i j x y) →
      (∀ i j (k : ZMod 2) x y, c i j * K i j x y ≤ K i j x (k +ᵥ y)) →
      (∀ i j, η i j ≤ δ / 2) → (∀ i, a ≤ arctan (c i 0)) →
      (∀ i j, a ≤ arctan (c i j) → arctan (c i j) ≤ π / 8 →
        τ (arctan (c i j)) - η i j ≤ arctan (c i (j + 1))) →
      ∃ J : ι → ℕ, (∀ i, J i ≤ N) ∧
        ((∀ i, CentreSym 2 (K i (J i))) →
          FineStructureByPaths T 2 (fun i => K i (J i)) 7 ((Lside - 1 : ℕ) : ℝ) (Lside ^ 4) → FineOneBox T) := by
  obtain ⟨δ, hδ, N, h⟩ := handoverSide_of_noFixedPoint (Xf := Xf) ha hτ hnf
  refine ⟨δ, hδ, N, fun K c η hK hpt hη h0 hs => ?_⟩
  obtain ⟨J, hJN, hH⟩ := h K c η hK hpt hη h0 hs
  exact ⟨J, hJN, fun hcs hF =>
    fineOneBox_of_handoverSide_identification T (Xf := fun i => Xf i (J i)) (fun i => hK i (J i)) hcs hH hF⟩

end V9YM.NoFixedPointFeed
