import FluxCard

open ProofPhase.Unified ProofPhase.API V9YM V9YM.EndFace V9YM.Pipeline V9YM.GenCard V9YM.Flux
open scoped Matrix Classical
set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM.FluxD6

section G

variable {N : ℕ} [NeZero N] {Y : Type*} [AddAction (ZMod N) Y]

theorem secN_diag {K : Y → Y → ℝ} (hs : CentreSym N K) (e : ZMod N) (k : ZMod N) (x y : Y) :
    secN K e (k +ᵥ x) (k +ᵥ y) = secN K e x y := by
  unfold secN
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [vadd_comm j k y, hs k x (j +ᵥ y)]

theorem sec0N_diag {K : Y → Y → ℝ} (hs : CentreSym N K) (k : ZMod N) (x y : Y) :
    sec0N N K (k +ᵥ x) (k +ᵥ y) = sec0N N K x y := by
  unfold sec0N
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [vadd_comm j k y, hs k x (j +ᵥ y)]

/-- The set of end-face pairs where the sector-`e` certificate holds with ratio `c`. -/
def domSet (K : Y → Y → ℝ) (e : ZMod N) (c : ℝ) : Set (Y × Y) :=
  {p | ‖secN K e p.1 p.2‖ ≤ c * sec0N N K p.1 p.2}

/-- **The dominance set is an admissible running set** (`DiagInvariant`, ElectricSUNRunning.lean:65). -/
theorem domSet_diagInvariant {K : Y → Y → ℝ} (hs : CentreSym N K) (e : ZMod N) (c : ℝ) :
    DiagInvariant N (domSet K e c) := by
  intro k z y h
  show ‖secN K e (k +ᵥ z) (k +ᵥ y)‖ ≤ c * sec0N N K (k +ᵥ z) (k +ᵥ y)
  rw [secN_diag hs, sec0N_diag hs]; exact h

theorem twistCertOn_domSet (K : Y → Y → ℝ) (e : ZMod N) (c : ℝ) : twistCertOn N K (domSet K e c) e c :=
  fun _ _ h => h

omit [NeZero N] in
theorem domSet_eq_univ_iff [NeZero N] (K : Y → Y → ℝ) (e : ZMod N) (c : ℝ) :
    domSet K e c = Set.univ ↔ twistCertN N K e c := by
  constructor
  · intro h x y
    have : (x, y) ∈ domSet K e c := h ▸ Set.mem_univ _
    exact this
  · intro h; exact Set.eq_univ_of_forall fun p => h p.1 p.2

end G

section Run

variable {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod 2) (Xf i)]

/-- **D6 alignment.** With the running set the dominance set `R_i = domSet (Kh i) 1 (C · Z_1/Z_0)` — admissible, since
the slab commutes with the centre — D6's `HandoverSideRunning` (ElectricSUNRunning.lean:388) holds as soon as the flux branch
holds with `C u₁ ≤ √2 − 1`. Its content is therefore entirely: *how much of the end-face pair space is in `R_i`*
(`R_i = univ` is `ChannelDominance`; `R_i ≠ univ` needs `RemnantMass`, ElectricSUNRunning.lean:70). -/
theorem handoverSideRunning_of_fluxBranch {Kh : ∀ i, Xf i → Xf i → ℝ} {C u₁ : ℝ} (hC : 0 ≤ C)
    (hF : FluxBranch Kh u₁) (hle : C * u₁ ≤ √2 - 1) (hK : ∀ i x y, 0 ≤ Kh i x y) :
    HandoverSideRunning 2 Kh (fun i => domSet (N := 2) (Kh i) (1 : ZMod 2) (C * fluxRatio (Kh i))) := by
  intro i e he
  have hone : e = 1 := by revert e; decide
  subst hone
  exact twistCertOn_mono (hK i) (twistCertOn_domSet (N := 2) (Kh i) (1 : ZMod 2) _)
    ((mul_le_mul_of_nonneg_left (hF i) hC).trans hle)

/-- `ChannelDominance` (for the sector `e = 1`) is exactly `R_i = univ` for every cutoff. -/
theorem channelDominance_iff_univ (Kh : ∀ i, Xf i → Xf i → ℝ) (C : ℝ) :
    ChannelDominance Kh C ↔ ∀ i, domSet (N := 2) (Kh i) (1 : ZMod 2) (C * fluxRatio (Kh i)) = Set.univ := by
  have hone : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
  constructor
  · intro h i
    rw [domSet_eq_univ_iff]
    intro x y
    have := h i 1 one_ne_zero x y
    simpa using this
  · intro h i e he x y
    rw [hone e he]
    have := (domSet_eq_univ_iff _ _ _).1 (h i) x y
    simpa using this

end Run

end V9YM.FluxD6

#print axioms V9YM.FluxD6.domSet_diagInvariant
#print axioms V9YM.FluxD6.handoverSideRunning_of_fluxBranch
#print axioms V9YM.FluxD6.channelDominance_iff_univ
