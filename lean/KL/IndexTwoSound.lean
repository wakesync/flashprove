-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexTwoSound.lean: with several programs on one copy and one index, the prover names the program in each proof. As KL/GuardTwoSound. -/
import KL.IndexTwo
import KL.GuardTwoSound
import KL.IndexModes
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Cast
open Function FlashProve FlashProve.Compiler VerifiableInference _root_.KL.Guarded
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {I : Type} (C : Cast p I) {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles)
def odds : Iop.FamilyErrors C.Mode := { C.S.odds with string := up strung, online := fun m => (C.room m.1).chances.online }
variable {C} (base : C.S.Vouched round total) (each : ∀ i, (C.room i).Vouched round total)
include base each
variable (apart : Injective fun m : C.Mode => (C.shift m.1).describe m.2) (mode : C.S.Mode) {lens : List ℕ} (masks : ∀ i, 16 * volume (C.room i).maskShape ∈ lens)
include apart mode masks
theorem spunRegular : Iop.Family.Regular (T := C.types T proof) C.strings C.spun C.odds (up round) (up strung) (up <| C.charge total ·) lens.length where
  pieces := pieces_ok base.passes
  model := (base.regular T proof mode).model
  safeguard := (base.regular T proof mode).safeguard
  online m := have := (Vouched.regular (S := C.room m.1) T proof m.2 (each m.1)).online; this
  string := le_rfl
  sample := ⟨le_rfl, (Pair.bounded_round base.count.1).1⟩
  sums o := by
    refine ⟨((congrArg List.sum (C.S.credits false o).1).trans (up_sum _)).trans_le (le_most (fun b => (C.S.creditedOnce false false b).sum) _),
      ((congrArg List.sum (C.S.credits true o).1).trans (up_sum _)).trans_le (le_most (fun b => (C.S.creditedOnce false true b).sum) _),
      ((congrArg List.sum (C.S.credits false o).2.1).trans (up_sum _)).trans_le (le_most (fun b => (C.S.creditedOnce true false b).sum) _),
      ((congrArg List.sum (C.S.credits true o).2.1).trans (up_sum _)).trans_le (le_most (fun b => (C.S.creditedOnce true true b).sum) _),
      fun m => (congrArg List.sum ((C.room m.1).credits false o).2.2).trans_le (le_add_self.trans (Pair.bounded_total (each m.1).count.1 false false false false _))⟩
  seals := ⟨fun _ => lens, fun _ => le_rfl, fun m _ => ⟨16 * volume (C.room m.1).maskShape,
    fun _ _ _ _ => Iop.Proof.enforces_all (Name := ℕ) (fun _ => rfl) _ _ _, fun _ _ _ _ _ => masks _⟩⟩
  words m := ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, fun _ outcome slot masks _ prompt output h => by
    have h : (C.room m.1).client m.2 outcome slot masks prompt output = true := h
    simp only [client, System.wellFormed, decide_eq_true_eq] at h
    exact h.1.2.2⟩
  label _ := labels_small "batch" (by decide)
  labels _ := show ["batch", "weights", "sample", "link", "safeguard", "sample2", "link2"].Nodup by decide
  apart _ _ _ h := apart h
end KL.Cast
