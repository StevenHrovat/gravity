import Foundation.FirstOrder.LK.Completeness
import Foundation.Meta.ClProver

/-!
# GUID v9: the vBox — conditional certification via Goedel completeness

A *vBox* is a conditional box: a first-order theory `T` together with a *named* hypothesis
`H` (an open step, such as O1) yields a sentence `X`, i.e. `insert H T ⊢ X`.

The box never certifies `H`. It certifies only the implication from `H`, and the open step
stays visible in its type. The three results below say what such a box is worth.

* **Theorem 1 (model guarantee).** Soundness: if the box exists, `X` holds in every model of
  `T ∪ {H}`; and if `T ∪ {H}` is consistent there is such a model (Goedel completeness).
  Completeness: conversely, if `X` holds in every model of `T ∪ {H}`, the box exists.
* **Theorem 2 (collapse).** If `T ∪ {H}` is inconsistent (for example `H = ⊥`, or `T ⊢ ¬H`),
  the box contains every sentence: it certifies everything, hence nothing. A box collapses
  exactly when `T ∪ {H}` has no model.
* **Theorem 3 (independence).** `H` is independent of `T` iff both `T ∪ {H}` and `T ∪ {¬H}`
  are consistent; then there are models of `T` that disagree on `H`, so no proof from `T`
  settles `H` either way. The box `T ∪ {H} ⊢ H` exists but cannot be discharged to `T ⊢ H`.

Goedel's completeness theorem, soundness, and the deduction theorem are used from
FormalizedFormalLogic/Foundation (pinned in `lakefile.toml`); nothing is re-proved here and no
axiom is added.
-/

namespace GUIDv9.VBox

set_option linter.dupNamespace false

open FFL FFL.FirstOrder FFL.Entailment

universe u

variable {L : Language.{u}}

/-- The vBox: the theory `T` together with the named open step `H` proves `X`. -/
def VBox (T : Theory L) (H X : Sentence L) : Prop := insert H T ⊢ X

variable {T : Theory L} {H X : Sentence L}

/-- A vBox is exactly a proof of the implication `H → X` from `T` alone (deduction theorem):
the open step is carried as an explicit antecedent, never assumed. -/
theorem vbox_iff_imply : VBox T H X ↔ T ⊢ H 🡒 X := deduction_iff

/-- The open step is always inside its own box. -/
theorem vbox_self (T : Theory L) (H : Sentence L) : VBox T H H :=
  by_axm (Set.mem_insert H T)

/-! ## Theorem 1: the model guarantee -/

/-- **Theorem 1a (soundness).** If the box exists, `X` holds in every model of `T ∪ {H}`. -/
theorem vbox_sound (hb : VBox T H X) (M : Type u) [Nonempty M] [Tarski.Structure L M]
    (hM : M↓[L] ⊧* insert H T) : M↓[L] ⊧ X :=
  models_of_provable hM hb

/-- **Theorem 1b (model guarantee, via Goedel completeness).** If `T ∪ {H}` is consistent and
the box exists, there is a model of `T ∪ {H}` (so of `T`, and of `H`) in which `X` holds. -/
theorem model_guarantee (hc : Consistent (insert H T)) (hb : VBox T H X) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M),
      M↓[L] ⊧* insert H T ∧ M↓[L] ⊧ X := by
  obtain ⟨M, hne, hs, hM⟩ :=
    satisfiable_iff.mp (Theory.small_satisfiable_of_consistent hc)
  exact ⟨M, hne, hs, hM, vbox_sound hb M hM⟩

/-- **Theorem 1c (completeness).** If `X` holds in every model of `T ∪ {H}`, the box exists. -/
theorem vbox_of_models
    (h : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M], M↓[L] ⊧* insert H T → M↓[L] ⊧ X) :
    VBox T H X :=
  Theory.Proof.complete (consequence_iff.mpr h)

/-- **Theorem 1 (both directions).** The box exists iff `X` holds in every model of
`T ∪ {H}`. -/
theorem vbox_iff_models :
    VBox T H X ↔
      ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M], M↓[L] ⊧* insert H T → M↓[L] ⊧ X :=
  ⟨fun hb M _ _ hM ↦ vbox_sound hb M hM, vbox_of_models⟩

/-! ## Theorem 2: the collapse -/

/-- **Theorem 2a (collapse).** If `T ∪ {H}` is inconsistent, the box contains every sentence. -/
theorem collapse (h : Inconsistent (insert H T)) (X : Sentence L) : VBox T H X := h X

/-- **Theorem 2b.** A box that certifies everything is exactly an inconsistent one. -/
theorem collapse_iff : (∀ X, VBox T H X) ↔ Inconsistent (insert H T) := Iff.rfl

/-- **Theorem 2c.** A box collapses exactly when `T ∪ {H}` has no model: a premise that is
true nowhere certifies everything, hence nothing. -/
theorem collapse_iff_no_model : (∀ X, VBox T H X) ↔ ¬Satisfiable (insert H T) := by
  rw [collapse_iff, ← not_consistent_iff_inconsistent,
    Theory.satisfiable_iff_satisfiable.{u, u}.symm, Theory.satisfiable_iff_consistent.{u, u}]

/-- **Theorem 2d.** If `T` refutes the open step, its box collapses. -/
theorem collapse_of_refutable (h : T ⊢ ∼H) (X : Sentence L) : VBox T H X :=
  vbox_iff_imply.mpr (by cl_prover [h])

/-- **Theorem 2e.** The never-true premise `⊥` (think `1 = 0`) yields a box with everything. -/
theorem collapse_falsum (T : Theory L) (X : Sentence L) : VBox T ⊥ X :=
  vbox_iff_imply.mpr (by cl_prover)

/-- A consistent box is informative: some sentence lies outside it. -/
theorem informative_of_consistent (hc : Consistent (insert H T)) : ∃ X, ¬VBox T H X :=
  hc.exists_unprovable

/-! ## Theorem 3: independence keeps the open step open -/

/-- **Theorem 3a.** `H` is independent of `T` iff both `T ∪ {H}` and `T ∪ {¬H}` are
consistent. -/
theorem independent_iff_consistent_both :
    Independent T H ↔ Consistent (insert H T) ∧ Consistent (insert (∼H) T) := by
  have h₁ : T ⊬ H ↔ Consistent (insert (∼H) T) := unprovable_iff_consistent_adjoin
  have h₂ : T ⊬ ∼H ↔ Consistent (insert H T) := by
    have h := unprovable_iff_consistent_adjoin (𝓢 := T) (φ := ∼H)
    simp at h
    exact h
  unfold Independent
  rw [h₁, h₂]
  exact and_comm

/-- **Theorem 3b.** If `H` is independent of `T`, there are two models of `T` that disagree on
`H`: one where it holds and one where it fails (Goedel completeness, applied twice). -/
theorem independent_models_disagree (h : Independent T H) :
    (∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M), M↓[L] ⊧* T ∧ M↓[L] ⊧ H) ∧
    (∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M), M↓[L] ⊧* T ∧ ¬M↓[L] ⊧ H) := by
  obtain ⟨hc, hc'⟩ := independent_iff_consistent_both.mp h
  obtain ⟨M, hne, hs, hM, -⟩ := model_guarantee hc (vbox_self T H)
  obtain ⟨N, hne', hs', hN, hN'⟩ := model_guarantee hc' (vbox_self T (∼H))
  have hMT : M↓[L] ⊧* T := models_of_ss hM (Set.subset_insert H T)
  have hNT : N↓[L] ⊧* T := models_of_ss hN (Set.subset_insert (∼H) T)
  refine ⟨⟨M, hne, hs, hMT, ?_⟩, ⟨N, hne', hs', hNT, ?_⟩⟩
  · exact Semantics.ModelsSet.models _ (Set.mem_insert H T)
  · simpa using hN'

/-- **Theorem 3c (the open step stays open).** If `H` is independent of `T`, then `H` cannot be
settled from `T` (`T ⊬ H` and `T ⊬ ¬H`), the box `T ∪ {H} ⊢ H` exists, and it is not
degenerate: some sentence lies outside it. The box keeps `H` as a named hypothesis; it does
not and cannot turn it into a theorem of `T`. -/
theorem open_step_stays_open (h : Independent T H) :
    T ⊬ H ∧ T ⊬ ∼H ∧ VBox T H H ∧ ∃ X, ¬VBox T H X :=
  ⟨h.1, h.2, vbox_self T H,
    informative_of_consistent (independent_iff_consistent_both.mp h).1⟩

end GUIDv9.VBox
