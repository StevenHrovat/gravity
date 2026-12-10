/-
GUID v9 / BSD, step 1b: a break test of D6's ledger card (`ProofPhase/Unified/BSDAPI.lean`, `LedgerInput`, `ledgerCard`).
Released under Apache 2.0.
-/
import ProofPhase.Closures.EulerCurve

/-!
# The ledger card's prime data are not tied to the curve

`LedgerInput` takes a curve `W`, a continuation `Λ`, prime data `D : EulerData` and Goldfeld's theorem as an
`External` slot: `∀ r, D.Balance r → analyticOrderAt Λ 1 = r`. Nothing ties `D` to `W`: `D.N` is any sequence obeying a
Hasse-type bound. Goldfeld's theorem is about the curve's own counts; for other `D` the slot is a false statement, so
the slot is not an external theorem for every input. The same pattern as D6's `YMOneBox` (a free cost function).

* `unitLedger`: `N_p = p` at every prime (every step factor is `1`); it obeys the bound and has `Balance 0`.
* `slot_forces_order_zero`: with `D = unitLedger` the slot says `L(E, 1) ≠ 0`, for an arbitrary curve.
* `slot_false_of_rootNumber_neg`: for a curve whose completed L-function has root number `-1` (37a1 is one: [external],
  LMFDB), that slot is `False`.
* The fix (`TiedLedgerInput`): require `D = ofCurve Wz hH` for an integral model `Wz` of `W` (D6 already has
  `ofCurve`, `ProofPhase/Closures/EulerCurve.lean`; the card does not use it). The card then proves BSD exactly as before.
-/

namespace V9BSD.Ledger

open ProofPhase.API ProofPhase.API.BSD ProofPhase.Closures.EulerCurve Arsenal.BSD Filter Topology

/-- **The unit ledger**: `N_p = p` at every prime, so every step factor `N_p / p` is `1`. -/
noncomputable def unitLedger : EulerData where
  N n := (Nat.nth Nat.Prime n : ℤ)
  hasse n := by
    have h1 : (1 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast (Nat.prime_nth_prime n).one_lt
    push_cast
    nlinarith

theorem unitLedger_fac (n : ℕ) : unitLedger.fac n = 1 := by
  have h1 : (1 : ℝ) < EulerData.p n := EulerData.p_gt_one n
  simp only [EulerData.fac, EulerData.a, unitLedger, EulerData.p] at *
  field_simp
  push_cast
  ring

theorem unitLedger_P (n : ℕ) : unitLedger.P n = 1 := by
  simp [EulerData.P, unitLedger_fac]

/-- **The unit ledger has the balance of rank `0`** (constant product `1`). -/
theorem unitLedger_balance_zero : unitLedger.Balance 0 :=
  ⟨1, one_pos, by simp only [unitLedger_P, pow_zero, div_one]; exact tendsto_const_nhds⟩

/-- **With `D = unitLedger` the Goldfeld slot forces order `0`**, i.e. `L(E, 1) ≠ 0`, whatever the curve. -/
theorem slot_forces_order_zero (i : LedgerInput) (hD : i.D = unitLedger) : analyticOrderAt i.Λ 1 = 0 := by
  have := i.goldfeld 0 (hD ▸ unitLedger_balance_zero)
  exact_mod_cast this

theorem slot_forces_nonvanishing (i : LedgerInput) (hD : i.D = unitLedger) : i.Λ 1 ≠ 0 :=
  (analyticOrderAt_eq_zero.1 (slot_forces_order_zero i hD)).resolve_left (fun h => h i.cont.analyticAt_one)

/-- **The slot is false for a curve with root number `-1`**: with the functional equation `ξ(2 - s) = -ξ(s)`, the
unit ledger's Goldfeld slot is `False`. (37a1 has root number `-1`: [external], LMFDB; so the `External` claim of
`LedgerInput` is not a theorem for every input.) -/
theorem slot_false_of_rootNumber_neg (W : WeierstrassCurve ℚ) (Λ : ℂ → ℂ) (hΛ : IsContinuation W Λ)
    (hfe : FunctionalEquation ℚ Λ (-1))
    (goldfeld : ∀ r : ℕ, unitLedger.Balance r → analyticOrderAt Λ 1 = r) : False := by
  have h0 : analyticOrderAt Λ 1 = ((0 : ℕ) : ℕ∞) := goldfeld 0 unitLedger_balance_zero
  have := analytic_parity hΛ.analyticAt_one hfe h0
  norm_num at this

/-! ## The fix: tie the ledger to the curve -/

/-- **The tied input**: the prime data are `ofCurve Wz hH` for an integral model `Wz` of `W`. Goldfeld's theorem is then
the classical statement about the curve's own counts. (Its exponent `r` is unchanged by the finitely many primes dividing
the discriminant of a non-minimal model, since each step factor is positive; that remark is **[paper]**, not in Lean.) -/
structure TiedLedgerInput where
  W : WeierstrassCurve ℚ
  Wz : WeierstrassCurve ℤ
  model : Wz.map (Int.castRingHom ℚ) = W
  Λ : ℂ → ℂ
  cont : External "modularity with Hecke's theory: L(E, s) continues to an entire function" (IsContinuation W Λ)
  hH : External "Hasse 1933-36: |p + 1 - N_p| <= 2 sqrt p for every elliptic curve over F_p (nonsingular points at bad p)"
    (∀ n, ((pr n : ℝ) + 1 - curveCount Wz n) ^ 2 ≤ 4 * (pr n : ℝ))
  goldfeld : External "Goldfeld 1982, for the curve's own counts: growth C (log x)^r of the partial Euler products gives
    a zero of order r at s = 1" (∀ r : ℕ, (ofCurve Wz hH).Balance r → analyticOrderAt Λ 1 = r)

/-- The tied input is a `LedgerInput` (forgetting the tie). -/
noncomputable def TiedLedgerInput.toLedgerInput (i : TiedLedgerInput) : LedgerInput where
  W := i.W
  Λ := i.Λ
  cont := i.cont
  D := ofCurve i.Wz i.hH
  goldfeld := i.goldfeld

/-- **The tied ledger card** proves BSD from the ledger form, exactly as D6's `ledgerCard`. -/
theorem tied_ledger_bsd (i : TiedLedgerInput)
    (h : ∃ r : ℕ, algRank i.W = r ∧ (ofCurve i.Wz i.hH).Balance r) : BSDStatement i.W :=
  ledgerCard.proved i.toLedgerInput h

end V9BSD.Ledger
