/-
GUID v9 / Yang-Mills, part 9: the parts of `FineStructureByPaths`. D6's actual Wilson box law (`ProofPhase.OneBox2`)
supplies the block specification and its covariance; the block cells supply the geometry (`V9YM.Cells`); the box law is
local, so only the cells next to the box can have nonzero influence (this file).
-/
import V9YM.Cells
import ProofPhase.OneBox2.Concrete

open MeasureTheory Finset AreaLaw.Concrete OneScale OneScale.Gauge OneScale.LinkDist ProofPhase ProofPhase.V3
  ProofPhase.OneBox ProofPhase.OneBox2

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace V9YM

/-! ## Locality of the box law -/

section Local

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- **The fine box law reads the outside only through the plaquettes touching the block.** -/
theorem gaugeSpec_congr (β : ℝ) {B : Finset (LatticeLink 4 N)} {U U' : GaugeConnection SU2 4 N}
    (h : ∀ p ∈ touching B, ∀ l ∈ plaqLinks p, l ∉ B → U l = U' l) :
    gaugeSpec (G := SU2) (d := 4) (N := N) 2 (wilsonWeight β) B U =
      gaugeSpec (G := SU2) (d := 4) (N := N) 2 (wilsonWeight β) B U' := by
  have hW : ∀ ξ, plaqProd (G := SU2) 2 (wilsonWeight β) (touching B) (splice B U ξ) =
      plaqProd (G := SU2) 2 (wilsonWeight β) (touching B) (splice B U' ξ) := fun ξ =>
    prod_congr rfl fun p hp => by
      unfold xp
      have e : plaquetteHolonomy (splice B U ξ) p = plaquetteHolonomy (splice B U' ξ) p :=
        plaquetteHolonomy_dependsOn p (splice B U ξ) (splice B U' ξ) fun l hl => by
          by_cases hlB : l ∈ B
          · simp [splice, hlB]
          · simp [splice, hlB, h p hp l hl hlB]
      rw [e]
  have hf : (fun ξ => plaqProd (G := SU2) 2 (wilsonWeight β) (touching B) (splice B U ξ)) =
      fun ξ => plaqProd (G := SU2) 2 (wilsonWeight β) (touching B) (splice B U' ξ) := funext hW
  unfold gaugeSpec locSpec locZ
  rw [hf]
  simp only [hW]

/-- **A cell that no plaquette touching the box reaches has influence `0`** on the lifted Wilson box law, on every
admissible class. -/
theorem wilsonBoxSpec_influence_zero (cell : LatticeLink 4 N → LatticeLink 4 M) (β : ℝ)
    (b : Finset (LatticeLink 4 M)) (Adm : (LatticeLink 4 M → (LatticeLink 4 N → SU2)) →
      ((LatticeLink 4 M → (LatticeLink 4 N → SU2)) → ℝ) → Prop) {z : LatticeLink 4 M}
    (hz : ∀ p ∈ touching (cellPre cell b), ∀ l ∈ plaqLinks p, cell l ≠ z) :
    IsInfluenceBoundOn Adm b (wilsonBoxSpec cell β b) z 0 := by
  intro σ s F L hF hdep _ _
  have hq : gaugeSpec (G := SU2) (d := 4) (N := N) 2 (wilsonWeight β) (cellPre cell b) (cellProj cell σ) =
      gaugeSpec (G := SU2) (d := 4) (N := N) 2 (wilsonWeight β) (cellPre cell b)
        (cellProj cell (Function.update σ z s)) :=
    gaugeSpec_congr β fun p hp l hl _ => by
      simp only [cellProj]; rw [Function.update_of_ne (hz p hp l hl)]
  have hF' : ∀ U', F (liftMap cell (1 : SU2) b (cellPre cell b) (fun _ => 1) σ U') =
      F (liftMap cell (1 : SU2) b (cellPre cell b) (fun _ => 1) (Function.update σ z s) U') := fun U' =>
    hdep _ _ fun i hi => by simp [liftMap, splice, hi]
  simp only [wilsonBoxSpec, liftSpec]
  rw [integral_map (measurable_liftMap _ _ _ _ _ _).aemeasurable hF.meas.aestronglyMeasurable,
    integral_map (measurable_liftMap _ _ _ _ _ _).aemeasurable hF.meas.aestronglyMeasurable, hq]
  simp only [hF', sub_self, abs_zero, zero_mul, le_refl]

end Local

/-! ## The shell of a box, and the block cells -/

section Geometry

variable {M : ℕ} [NeZero M]

/-- `u` is in the shell of `Λ₀`: at sup distance `≤ 1` from some site of the box. -/
def InShell (Λ₀ : Finset (FinLatticeSites 4 M)) (u : FinLatticeSites 4 M) : Prop := ∃ v ∈ Λ₀, siteDist u v ≤ 1

theorem siteDist_sub_right (x y t : FinLatticeSites 4 M) : siteDist (x - t) (y - t) = siteDist x y := by
  unfold siteDist; congr 1; funext i; simp [sub_sub_sub_cancel_right]

end Geometry

/-- **Off the shell, the block-cell Wilson box law feels nothing** [Lean]: a coarse link `z` whose relative site is at
sup distance `≥ 2` from the box has influence `0` on the box law, on every admissible class. -/
theorem blockCell_influence_zero (T : Tuning) (k j : ℕ) (β : ℝ) (Λ₀ : Finset (FinLatticeSites 4 (coarseSide j)))
    (t : FinLatticeSites 4 (coarseSide j))
    (Adm : (LatticeLink 4 (coarseSide j) → (LatticeLink 4 (T.side k j) → SU2)) →
      ((LatticeLink 4 (coarseSide j) → (LatticeLink 4 (T.side k j) → SU2)) → ℝ) → Prop)
    {z : LatticeLink 4 (coarseSide j)} (hz : ¬ InShell Λ₀ (z.site - t)) :
    IsInfluenceBoundOn Adm (boxBlock Λ₀ t) (wilsonBoxSpec (blockCell T k j) β (boxBlock Λ₀ t)) z 0 := by
  refine wilsonBoxSpec_influence_zero _ β _ Adm fun p hp l hl hlz => hz ?_
  simp only [touching, mem_filter, mem_univ, true_and] at hp
  obtain ⟨l₀, hl₀, hl₀B⟩ := hp
  rw [mem_cellPre] at hl₀B
  simp only [boxBlock, mem_filter, mem_univ, true_and] at hl₀B
  refine ⟨(blockCell T k j l₀).site - t, hl₀B, ?_⟩
  rw [← hlz, siteDist_sub_right]
  have h1 : siteDist l.site l₀.site ≤ 1 := by
    have := linkDist_le_one_of_plaq hl₀ hl
    unfold linkDist at this; exact_mod_cast this
  have h2 := mul_siteDist_block_le (side_eq T k j) (T.ℓ_pos k) l.site l₀.site
  have hℓ := T.ℓ_pos k
  simp only [blockCell]
  by_contra hc
  push Not at hc
  have h3 : T.ℓ k * 2 ≤ T.ℓ k * siteDist (blockSite (coarseSide j) (T.ℓ k) l.site)
      (blockSite (coarseSide j) (T.ℓ k) l₀.site) := Nat.mul_le_mul_left _ hc
  omega

/-! ## The named shell hypotheses -/

/-- **Shell influence bound (named; open).** At every level `k ≥ k₀` and every volume that holds a cube of side `L`, each
coarse link in the shell of the cube (relative site at sup distance exactly `1`) has influence at most `C` on the actual
block-cell Wilson box law of the cube, tested on gauge-admissible functions (D6's admissible class). -/
def WilsonShellBound (T : Tuning) (C : ℝ) (L : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ j, L ≤ coarseSide j → ∀ (t : FinLatticeSites 4 (coarseSide j))
    (z : LatticeLink 4 (coarseSide j)), z.site - t ∉ cube (coarseSide j) L →
    InShell (cube (coarseSide j) L) (z.site - t) →
    IsInfluenceBoundOn (ActAdm (liftAct (blockCell T k j) (gaugeAct (T.side k j))) (boxBlock (cube (coarseSide j) L) t))
      (boxBlock (cube (coarseSide j) L) t) (wilsonBoxSpec (blockCell T k j) (T.β k) (boxBlock (cube (coarseSide j) L) t))
      z C

/-- **Shell influence by paths (named; open).** As `WilsonShellBound`, but the shell influences `κ` are bounded by the
path tail of the slab ratios (v9.21's domination, asked only on the shell). -/
def WilsonShellByPaths (T : Tuning) (N : ℕ) [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod N) (Xf i)] (Kh : ∀ i, Xf i → Xf i → ℝ) (d L : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ j, L ≤ coarseSide j → ∃ κ : FinLatticeSites 4 (coarseSide j) → ℝ,
    (∀ (t : FinLatticeSites 4 (coarseSide j)) (z : LatticeLink 4 (coarseSide j)), z.site - t ∉ cube (coarseSide j) L →
      InShell (cube (coarseSide j) L) (z.site - t) →
      IsInfluenceBoundOn (ActAdm (liftAct (blockCell T k j) (gaugeAct (T.side k j))) (boxBlock (cube (coarseSide j) L) t))
        (boxBlock (cube (coarseSide j) L) t)
        (wilsonBoxSpec (blockCell T k j) (T.β k) (boxBlock (cube (coarseSide j) L) t)) z (κ (z.site - t))) ∧
    (∀ u, u ∉ cube (coarseSide j) L → InShell (cube (coarseSide j) L) u → ∀ ρ : ℝ, 0 ≤ ρ → d * ρ < 1 →
      (∀ ω : Outside N Xf, slabRatio (N := N) Kh ω ≤ ρ) →
      κ u ≤ ∑ v ∈ cube (coarseSide j) L, tail (d * ρ) (siteDist u v))

/-- **The shell part of `FineStructureByPaths` (named; open).** For every admissible box (not only cubes): shell
influences on the actual box law, dominated on the shell by the path tail. -/
def WilsonShellByPathsAll (T : Tuning) (N : ℕ) [NeZero N] {ι : Type} {Xf : ι → Type} [∀ i, Fintype (Xf i)]
    [∀ i, AddAction (ZMod N) (Xf i)] (Kh : ∀ i, Xf i → Xf i → ℝ) (d : ℕ) (D₀ : ℝ) (nmax : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ j, ∀ Λ₀ : Finset (FinLatticeSites 4 (coarseSide j)),
    1 ≤ Λ₀.card → Λ₀.card ≤ nmax → (∀ u ∈ Λ₀, ∀ u' ∈ Λ₀, (siteDist u u' : ℝ) ≤ D₀) →
    ∃ κ : FinLatticeSites 4 (coarseSide j) → ℝ,
      (∀ (t : FinLatticeSites 4 (coarseSide j)) (z : LatticeLink 4 (coarseSide j)), z.site - t ∉ Λ₀ →
        InShell Λ₀ (z.site - t) →
        IsInfluenceBoundOn (ActAdm (liftAct (blockCell T k j) (gaugeAct (T.side k j))) (boxBlock Λ₀ t))
          (boxBlock Λ₀ t) (wilsonBoxSpec (blockCell T k j) (T.β k) (boxBlock Λ₀ t)) z (κ (z.site - t))) ∧
      (∀ u, u ∉ Λ₀ → InShell Λ₀ u → ∀ ρ : ℝ, 0 ≤ ρ → d * ρ < 1 →
        (∀ ω : Outside N Xf, slabRatio (N := N) Kh ω ≤ ρ) → κ u ≤ ∑ v ∈ Λ₀, tail (d * ρ) (siteDist u v))

theorem tail_nonneg' {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : 0 ≤ tail x n := by
  unfold tail; exact div_nonneg (pow_nonneg h0 n) (by linarith)

/-- **`FineStructureByPaths` = its shell part** [Lean]: the cells (`cellGeometry_blockCell`), the block specification
and its covariance (D6's `wilsonBlockSpec`, `wilsonBoxSpec_covariant`), the off-shell influences (`0`, by locality) and
the off-shell path domination are all discharged; what is left is `WilsonShellByPathsAll`. -/
theorem fineStructureByPaths_of_shell (T : Tuning) {N : ℕ} [NeZero N] {ι : Type} {Xf : ι → Type}
    [∀ i, Fintype (Xf i)] [∀ i, AddAction (ZMod N) (Xf i)] {Kh : ∀ i, Xf i → Xf i → ℝ} {d : ℕ} {D₀ : ℝ} {nmax : ℕ}
    (h : WilsonShellByPathsAll T N Kh d D₀ nmax) : FineStructureByPaths T N Kh d D₀ nmax := by
  obtain ⟨k₀, hk⟩ := h
  refine ⟨blockCell T, 1, 1, cellGeometry_blockCell T, k₀, fun k hk₀ j Λ₀ h1 hn hD => ?_⟩
  obtain ⟨κ, hinf, hpath⟩ := hk k hk₀ j Λ₀ h1 hn hD
  refine ⟨fun u => if InShell Λ₀ u then κ u else 0, wilsonBlockSpec (blockCell T k j) (T.β k) Λ₀, fun t => rfl,
    fun t => wilsonBoxSpec_covariant (blockCell T k j) (T.β k) (boxBlock Λ₀ t), fun t z hz => ?_, ?_⟩
  · have hz' : z.site - t ∉ Λ₀ := by simpa [wilsonBlockSpec_block, boxBlock] using hz
    show IsInfluenceBoundOn _ _ (wilsonBoxSpec (blockCell T k j) (T.β k) (boxBlock Λ₀ t)) z _
    by_cases hs : InShell Λ₀ (z.site - t)
    · simp only [hs, ite_true]; exact hinf t z hz' hs
    · simp only [hs, ite_false]; exact blockCell_influence_zero T k j (T.β k) Λ₀ t _ hs
  · intro ρ hρ hdρ hr u hu
    by_cases hs : InShell Λ₀ u
    · simp only [hs, ite_true]; exact hpath u hu hs ρ hρ hdρ hr
    · simp only [hs, ite_false]
      exact sum_nonneg fun v _ => tail_nonneg' (mul_nonneg (Nat.cast_nonneg d) hρ) hdρ _

end V9YM
