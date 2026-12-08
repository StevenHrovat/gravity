import VBox.Basic
import Foundation.FirstOrder.Incompleteness.Examples

/-!
# Worked example of Theorem 3: the consistency of PA

By Goedel's second incompleteness theorem (as formalized in FormalizedFormalLogic/Foundation,
`FFL.FirstOrder.Arithmetic.inconsistent_independent`), the consistency sentence `Con(PA)` is
independent of Peano arithmetic `𝗣𝗔`. Theorem 3 then gives two models of `𝗣𝗔` that disagree
on `Con(PA)`, and a vBox with `Con(PA)` as its named open step that cannot be discharged.
-/

namespace GUIDv9.VBox

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

/-- `Con(PA)` is independent of `PA` (Goedel's second incompleteness theorem, from Foundation). -/
theorem pa_con_independent : Independent 𝗣𝗔 𝗣𝗔.consistent.val :=
  inconsistent_independent 𝗣𝗔

/-- There is a model of `PA` in which `Con(PA)` holds and one in which it fails. -/
theorem pa_con_models_disagree :
    (∃ (M : Type) (_ : Nonempty M) (_ : Tarski.Structure ℒₒᵣ M),
      M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ M↓[ℒₒᵣ] ⊧ 𝗣𝗔.consistent.val) ∧
    (∃ (M : Type) (_ : Nonempty M) (_ : Tarski.Structure ℒₒᵣ M),
      M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ ¬M↓[ℒₒᵣ] ⊧ 𝗣𝗔.consistent.val) :=
  independent_models_disagree pa_con_independent

/-- The vBox with open step `Con(PA)` stays open: `PA` proves neither `Con(PA)` nor its
negation, and the box is consistent (some sentence lies outside it). -/
theorem pa_con_stays_open :
    𝗣𝗔 ⊬ 𝗣𝗔.consistent.val ∧ 𝗣𝗔 ⊬ ∼𝗣𝗔.consistent.val ∧
      VBox 𝗣𝗔 𝗣𝗔.consistent.val 𝗣𝗔.consistent.val ∧
      ∃ X, ¬VBox 𝗣𝗔 𝗣𝗔.consistent.val X :=
  open_step_stays_open pa_con_independent

end GUIDv9.VBox
