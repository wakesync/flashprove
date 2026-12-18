-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceFew.lean: under keys for batch and one-time files an accepted output is one of few, and a yes needs a valid request. -/
import KL.FinalOnce
import KL.FinalSeeds
import KL.FinalLong
noncomputable section
namespace KL.Final.Once
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
variable (setup : Setup)
/-- **An accepted output is one of few**, but for the error of soundness under keys and the share of poor seeds. -/
theorem soundness_amongFew (formed : setup.FormedOnce) (prover spare) :
    SoundAfterSeed (setup.onceSystem prover) setup.extractor (fun weights text seed prompt output => setup.ValidOutput weights prompt output ∧ AmongFew setup spare weights text seed prompt output)
      (keyedError · + manyShare setup.words setup.positions setup.logits hashedNoise spare) := by
  refine afterSeed (soundness setup formed prover).1 _ (fun w text => le_iSup_of_le w (le_iSup_of_le text le_rfl)) fun w text seed lt p o v good => ⟨v, ?_⟩
  rintro rfl warm rfl q m e
  obtain ⟨fit, P, is, -⟩ := id v
  obtain ⟨a, b⟩ := (fewOutputsUnderIdealNoise w is).1 p o v
  have words : P.ends.vocabulary = setup.words := congrArg (·.vocabulary) ((Final.Proof.facts setup).2.2.2.2.2 _ (List.mem_of_getElem? is))
  rw [Nat.mod_eq_of_lt lt, warm, words, show P.logits w.tensors = setup.logits w by rw [Setup.logits, show w.function = _ from is]; rfl] at a
  refine ⟨⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (b _ (List.mem_map_of_mem (f := Prod.fst) m) e))⟩, within_finite, not_le.1 fun many => good ⟨⟨?_, fun x k => fit.2.2.2.2.2.1 x (List.mem_append_left _ k)⟩, _, ?_, q, m, many⟩⟩
  · exact List.length_pos_iff.1 (by simpa [request] using fit.2.2.1)
  · have := fit.2.2.2.2.2.2.2; simp only [Request.length, request, List.length_append] at this; unfold Setup.positions; split at this <;> omega
/-- Under any hash function and any seal, a yes needs a valid request. -/
theorem yesNeedsAValidRequest {hash commitment prompt output proof} (yes : (setup.onceVerify commitment prompt output proof).evaluate hash = true) :
    (request prompt output).Valid setup.schedules.terms ∧ (¬setup.shared ∨ setup.classifier.isSome → setup.WellFormed prompt output) := by
  obtain ⟨_, run⟩ := Option.isSome_iff_exists.1 (((evaluate_underRule ..).trans (evaluate_bind ..)).symm.trans yes)
  replace run := Check.does_of_at run
  rw [Paths.Outer.check, Check.does_bind] at run
  obtain ⟨⟨root, outcome⟩, _, _, -, run, -⟩ := run
  rw [Paths.asClient, Reading.does_whole] at run
  iterate 5 rw [Reading.read_bind] at run; obtain ⟨_, _, -, -, run⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨⟨reply, mask⟩, _, _, _, -, run, -⟩ := run
  simp only [] at run
  iterate 2 rw [Reading.lift_bind] at run; obtain ⟨_, run, -⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, _, _, -, run, -⟩ := run
  obtain ⟨slot, masks, c⟩ : ∃ slot masks, setup.kernel.client proof.1.1 outcome slot masks prompt output := ⟨_, _, (Reading.does_guard.1 run).1⟩
  simp only [Guarded.client, System.input, System.wellFormed, decide_eq_true_eq, List.cons_append, List.forall_mem_cons, List.forall_mem_append] at c
  have v : (request prompt output).Valid setup.schedules.terms := by_contra fun n => by
    have e : setup.kernel.inputs proof.1.1 prompt output = none := by clear * - n; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> exact if_neg n
    simp [e] at c
  exact ⟨v, fun long => ⟨(Final.Proof.facts setup).1 ▸ c.1.2.1, c.1.2.2.2.2.1, by rw [long.elim (Final.Proof.allRows setup) (Final.Proof.behind setup · |>.2.2.2)]; exact v⟩⟩
end KL.Final.Once
