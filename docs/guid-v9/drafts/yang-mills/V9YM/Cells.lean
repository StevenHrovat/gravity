/-
GUID v9 / Yang-Mills, part 8: the cell geometry. The block map `x ↦ ⌊x/ℓ_k⌋` from the fine torus of side `2(j+1)ℓ_k` to
the coarse torus of side `2(j+1)` satisfies D6's `CellGeometry` with `c₀ = c₁ = 1`.
-/
import V9YM.GridSum

/-!
# Cells of physical size `L₁`

`blockCell T k j` sends a fine link to the coarse link with the same direction whose site is the coordinatewise integer
part `⌊x_i/ℓ_k⌋`. Two cyclic estimates (any `N = M·ℓ`, wrap-around included):

* `mul_cyc_block_le`: `ℓ · cyc_M(⌊x/ℓ⌋ − ⌊y/ℓ⌋) ≤ cyc_N(x − y) + ℓ`;
* `cyc_le_mul_cyc_block`: `cyc_N(x − y) ≤ ℓ · cyc_M(⌊x/ℓ⌋ − ⌊y/ℓ⌋) + ℓ`.

With `a_k = L₁/ℓ_k` they are the two halves of `CellGeometry T blockCell 1 1` (`cellGeometry_blockCell`).
-/

open Finset ProofPhase ProofPhase.V3 OneScale.LinkDist AreaLaw.Concrete

namespace V9YM

/-- `cyc a ≤ |m|` for every integer representative `m` of `a`. -/
theorem cyc_le_natAbs {N : ℕ} [NeZero N] {a : ZMod N} {m : ℤ} (h : (m : ZMod N) = a) : cyc a ≤ m.natAbs :=
  ZMod.natAbs_min_of_le_div_two N a.valMinAbs m (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le a)

/-- Integer division moves a difference by less than one step: `ℓ |a/ℓ − b/ℓ − (a−b)/ℓ| `-type bound,
`|ℓ (a/ℓ − b/ℓ) − (a − b)| ≤ ℓ − 1`. -/
theorem abs_mul_ediv_sub_le {ℓ : ℤ} (hℓ : 0 < ℓ) (a b : ℤ) : |ℓ * (a / ℓ - b / ℓ) - (a - b)| ≤ ℓ - 1 := by
  have ha := Int.emod_add_mul_ediv a ℓ
  have hb := Int.emod_add_mul_ediv b ℓ
  have h1 := Int.emod_nonneg a hℓ.ne'
  have h2 := Int.emod_lt_of_pos a hℓ
  have h3 := Int.emod_nonneg b hℓ.ne'
  have h4 := Int.emod_lt_of_pos b hℓ
  rw [abs_le]; constructor <;> nlinarith

section Block

variable {N M ℓ : ℕ} [NeZero N] [NeZero M]

/-- The coarse coordinate `⌊x/ℓ⌋` in `ZMod M`. -/
def blockCoord (M ℓ : ℕ) (x : ZMod N) : ZMod M := ((x.val / ℓ : ℕ) : ZMod M)

theorem blockCoord_sub (x y : ZMod N) :
    blockCoord M ℓ x - blockCoord M ℓ y = (((x.val : ℤ) / ℓ - (y.val : ℤ) / ℓ : ℤ) : ZMod M) := by
  unfold blockCoord
  rw [Int.ofNat_ediv_ofNat, Int.ofNat_ediv_ofNat]
  simp only [Int.cast_sub, Int.cast_natCast]

theorem val_sub_rep (x y : ZMod N) : (((x.val : ℤ) - y.val : ℤ) : ZMod N) = x - y := by
  push_cast; simp [ZMod.natCast_zmod_val]

/-- **Coarse distance ≤ fine distance / ℓ + 1.** -/
theorem mul_cyc_block_le (hN : N = M * ℓ) (hℓ : 0 < ℓ) (x y : ZMod N) :
    ℓ * cyc (blockCoord M ℓ x - blockCoord M ℓ y) + 1 ≤ cyc (x - y) + ℓ := by
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨m, hmc, hmrep⟩ : ∃ m : ℤ, cyc (x - y) = m.natAbs ∧ ((m : ZMod N)) = x - y :=
    ⟨(x - y).valMinAbs, rfl, ZMod.coe_valMinAbs _⟩
  have hdvd : (N : ℤ) ∣ (x.val : ℤ) - y.val - m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmrep, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hY : (y.val : ℤ) / ℓ = ((x.val : ℤ) - m) / ℓ - M * k := by
    have hNz : (N : ℤ) = M * ℓ := by exact_mod_cast hN
    have : (x.val : ℤ) - m = y.val + ℓ * (M * k) := by linear_combination hk + k * hNz
    rw [this, Int.add_mul_ediv_left _ _ hℓ'.ne']; ring
  have hrep : ((((x.val : ℤ) / ℓ - ((x.val : ℤ) - m) / ℓ) : ℤ) : ZMod M) = blockCoord M ℓ x - blockCoord M ℓ y := by
    rw [blockCoord_sub, hY, show (x.val : ℤ) / ℓ - (((x.val : ℤ) - m) / ℓ - M * k) =
      ((x.val : ℤ) / ℓ - ((x.val : ℤ) - m) / ℓ) + M * k by ring, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
  have hc := cyc_le_natAbs hrep
  have hb := abs_mul_ediv_sub_le hℓ' (x.val : ℤ) ((x.val : ℤ) - m)
  rw [show (x.val : ℤ) - ((x.val : ℤ) - m) = m by ring] at hb
  set A := (x.val : ℤ) / ℓ - ((x.val : ℤ) - m) / ℓ
  have key : (ℓ : ℤ) * |A| + 1 ≤ |m| + ℓ := by
    have := abs_sub_abs_le_abs_sub ((ℓ : ℤ) * A) m
    rw [abs_mul, abs_of_pos hℓ'] at this; linarith
  have hc' : ((cyc (blockCoord M ℓ x - blockCoord M ℓ y) : ℕ) : ℤ) ≤ |A| := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hc
  have : ((ℓ * cyc (blockCoord M ℓ x - blockCoord M ℓ y) + 1 : ℕ) : ℤ) ≤ ((cyc (x - y) + ℓ : ℕ) : ℤ) := by
    push_cast; rw [hmc, Int.natCast_natAbs]; nlinarith
  exact_mod_cast this

/-- **Fine distance ≤ ℓ · coarse distance + ℓ.** -/
theorem cyc_le_mul_cyc_block (hN : N = M * ℓ) (hℓ : 0 < ℓ) (x y : ZMod N) :
    cyc (x - y) ≤ ℓ * cyc (blockCoord M ℓ x - blockCoord M ℓ y) + ℓ := by
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨n, hnc, hnrep⟩ : ∃ n : ℤ, cyc (blockCoord M ℓ x - blockCoord M ℓ y) = n.natAbs ∧
      ((n : ZMod M)) = blockCoord M ℓ x - blockCoord M ℓ y :=
    ⟨_, rfl, ZMod.coe_valMinAbs _⟩
  have hdvd : (M : ℤ) ∣ (x.val : ℤ) / ℓ - (y.val : ℤ) / ℓ - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hnrep, ← blockCoord_sub, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hrep : ((((x.val : ℤ) - y.val - N * k) : ℤ) : ZMod N) = x - y := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hc := cyc_le_natAbs hrep
  have hb := abs_mul_ediv_sub_le hℓ' (x.val : ℤ) (y.val : ℤ)
  have hm' : ((x.val : ℤ) - y.val - N * k) - ℓ * n = ((x.val : ℤ) - y.val) - ℓ * ((x.val : ℤ) / ℓ - (y.val : ℤ) / ℓ) := by
    have hNz : (N : ℤ) = M * ℓ := by exact_mod_cast hN
    linear_combination (ℓ : ℤ) * hk - k * hNz
  set m' := (x.val : ℤ) - y.val - N * k
  have key : |m'| ≤ ℓ * |n| + ℓ := by
    have h1 := abs_sub_abs_le_abs_sub m' (ℓ * n)
    rw [hm', abs_mul, abs_of_pos hℓ'] at h1
    rw [abs_sub_comm] at hb
    linarith
  have hc' : ((cyc (x - y) : ℕ) : ℤ) ≤ |m'| := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
  have : ((cyc (x - y) : ℕ) : ℤ) ≤ ((ℓ * cyc (blockCoord M ℓ x - blockCoord M ℓ y) + ℓ : ℕ) : ℤ) := by
    push_cast; rw [hnc, Int.natCast_natAbs]; linarith
  exact_mod_cast this

/-- The site map. -/
def blockSite (M ℓ : ℕ) (x : FinLatticeSites 4 N) : FinLatticeSites 4 M := fun i => blockCoord M ℓ (x i)

theorem mul_siteDist_block_le (hN : N = M * ℓ) (hℓ : 0 < ℓ) (x y : FinLatticeSites 4 N) :
    ℓ * siteDist (blockSite M ℓ x) (blockSite M ℓ y) + 1 ≤ siteDist x y + ℓ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty
    (fun i => cyc (blockSite M ℓ x i - blockSite M ℓ y i))
  have : siteDist (blockSite M ℓ x) (blockSite M ℓ y) = cyc (blockCoord M ℓ (x i) - blockCoord M ℓ (y i)) := hi
  rw [this]
  exact (mul_cyc_block_le hN hℓ (x i) (y i)).trans (by have := cyc_le_siteDist x y i; omega)

theorem siteDist_le_mul_block (hN : N = M * ℓ) (hℓ : 0 < ℓ) (x y : FinLatticeSites 4 N) :
    siteDist x y ≤ ℓ * siteDist (blockSite M ℓ x) (blockSite M ℓ y) + ℓ :=
  siteDist_le fun i => (cyc_le_mul_cyc_block hN hℓ (x i) (y i)).trans
    (by have := cyc_le_siteDist (blockSite M ℓ x) (blockSite M ℓ y) i
        have := Nat.mul_le_mul_left ℓ this; simp only [blockSite] at *; omega)

end Block

/-- **The block cell map** of level `k`, volume `j`. -/
def blockCell (T : Tuning) (k j : ℕ) : LatticeLink 4 (T.side k j) → LatticeLink 4 (coarseSide j) :=
  fun e => ⟨blockSite (coarseSide j) (T.ℓ k) e.site, e.dir⟩

theorem side_eq (T : Tuning) (k j : ℕ) : T.side k j = coarseSide j * T.ℓ k := rfl

/-- **`CellGeometry` holds for the block cells with `c₀ = c₁ = 1`** [Lean]. -/
theorem cellGeometry_blockCell (T : Tuning) : CellGeometry T (blockCell T) 1 1 := by
  have hL := T.L₁_pos
  refine ⟨fun k j e e' => ?_, fun k j e e' => ?_⟩
  · have hℓ := T.ℓ_pos k
    have h := siteDist_le_mul_block (side_eq T k j) hℓ e.site e'.site
    have hℓr : (0 : ℝ) < T.ℓ k := by exact_mod_cast hℓ
    simp only [linkDist, blockCell, Tuning.a]
    have h' : (siteDist e.site e'.site : ℝ) ≤ T.ℓ k * siteDist (blockSite (coarseSide j) (T.ℓ k) e.site)
        (blockSite (coarseSide j) (T.ℓ k) e'.site) + T.ℓ k := by exact_mod_cast h
    rw [div_mul_eq_mul_div, div_le_iff₀ hℓr]
    nlinarith
  · have hℓ := T.ℓ_pos k
    have h0 := mul_siteDist_block_le (side_eq T k j) hℓ e.site e'.site
    have h : T.ℓ k * siteDist (blockSite (coarseSide j) (T.ℓ k) e.site) (blockSite (coarseSide j) (T.ℓ k) e'.site)
        ≤ siteDist e.site e'.site + T.ℓ k := by omega
    have hℓr : (0 : ℝ) < T.ℓ k := by exact_mod_cast hℓ
    simp only [linkDist, blockCell, Tuning.a]
    have h' : (T.ℓ k : ℝ) * siteDist (blockSite (coarseSide j) (T.ℓ k) e.site)
        (blockSite (coarseSide j) (T.ℓ k) e'.site) ≤ siteDist e.site e'.site + T.ℓ k := by exact_mod_cast h
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hℓr]
    nlinarith

end V9YM
