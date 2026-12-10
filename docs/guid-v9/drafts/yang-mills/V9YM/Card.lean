/-
GUID v9 / Yang-Mills, part 4: the v9 card in the D6 form-layer shape.
Released under Apache 2.0.
-/
import V9YM.Bridge

/-!
# The Yang-Mills v9 card: input + proved structure + one named open step

D6's card (`API/YangMills.lean`) takes an abstract cost function `Fe` and has `YMOneBox` as its slot. The v9 card takes
the **kernel** data instead (one hand-over slab per cutoff) and its open step is the kernel statement D6 names in Part X,
`HandoverSide`. The proved structure is `card_concl_of_handoverSide` (`V9YM/Bridge.lean`): the D6 card's conclusion for
the physical `3 L_h` slab ratios.

* **Input** (`Input`): `N ≥ 1` (centre `Z_N`), cutoffs `ι`, finite end-face spaces `Xf i` with the centre action, one
  nonnegative centre-symmetric slab kernel `Kh i` per cutoff, a number `d ≤ 14` of continuations, a chain of outsides.
* **Open step**: `OpenStep "HandoverSide" (HandoverSide N Kh)`.
* **Conclusion**: the path sum of the `3 L_h` slab ratios decays at a rate `κ − log d > 0` and is summable.

No axioms; the open step is a hypothesis of `proved`.
-/

open ProofPhase.Unified ProofPhase.API

noncomputable section

namespace V9YM

/-- The well-defined input of the v9 card. -/
structure Input where
  N : ℕ
  [hN : NeZero N]
  ι : Type
  Xf : ι → Type
  [fin : ∀ i, Fintype (Xf i)]
  [act : ∀ i, AddAction (ZMod N) (Xf i)]
  Kh : ∀ i, Xf i → Xf i → ℝ
  Kh_nonneg : ∀ i x y, 0 ≤ Kh i x y
  Kh_sym : ∀ i, CentreSym N (Kh i)
  d : ℕ
  d_pos : 0 < d
  d_le : d ≤ 14
  chain : ℕ → Outside N Xf

attribute [instance] Input.hN Input.fin Input.act

/-- The conclusion: the path sum of the physical `3 L_h` slab ratios decays at a positive rate and is summable. -/
def Concl (I : Input) : Prop :=
  ∃ κ : ℝ, Real.log (Fintype.card (Fin I.d)) < κ ∧
    (∀ n, pathSum (fun ω (_ : Fin I.d) => slabRatio (N := I.N) I.Kh ω) I.chain n ≤
      Real.exp (-(n * (κ - Real.log (Fintype.card (Fin I.d)))))) ∧
    Summable (pathSum (fun ω (_ : Fin I.d) => slabRatio (N := I.N) I.Kh ω) I.chain)

/-- **The v9 Yang-Mills card.** Open step: `HandoverSide`. -/
def card : Problem where
  name := "Yang-Mills v9: the hand-over side gives tubes for the physical 3 L_h slab ratios"
  Input := Input
  Open I := OpenStep "HandoverSide: every cutoff, nontrivial sector, end-face outside: ‖Z_e‖ ≤ (√2 − 1) Z_0"
    (HandoverSide I.N I.Kh)
  Concl := Concl
  proved I h := by
    exact card_concl_of_handoverSide I.Kh_nonneg I.Kh_sym h I.d_pos I.d_le I.chain

/-- The card read once. -/
theorem card_holds (I : Input) (h : HandoverSide I.N I.Kh) : Concl I := card.holds I h

end V9YM
