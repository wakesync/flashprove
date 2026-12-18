-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalFew.lean: how many outputs are valid, with ideal noise and without noise. -/
import KL.FinalStrong
import KL.FewReplies
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve
variable {setup : Setup} (weights : setup.Weights) {function : Player} (is : function ∈ weights.function)
include is
/-- **Few outputs are valid under ideal noise, for all weights.** A valid output is among the replies counted at the numbers of its seed. If such numbers are independent and uniform,
then at temperature 1 the mean number of replies of 1,000 tokens within class 1, 2, 3, 4 or 5 of the sum is at most 2^226, 2^303, 2^417, 2^596 or 2^912. That BLAKE2b's numbers behave so is not stated; at most 2^18 words. -/
theorem fewOutputsUnderIdealNoise : let V := function.ends.vocabulary; let logits := function.logits weights.tensors
    (∀ prompt output, setup.ValidOutput weights prompt output → let r := request prompt output
      output ∈ Ends.within V logits (noiseNumber (keyAt 256 (r.seed % 2 ^ 256))) r.temperature (prompt.drop 10) output.length r.G ∧ ∀ k ∈ [1, 2, 3, 4, 5], r.scoreClass % 7 = k → r.G ≤ (output.length + 128) * 2 ^ (k + 1)) ∧
    (V ≤ 2 ^ 18 → ∀ text ≠ [], ∀ positions, text.length + 1000 ≤ positions → ∀ q ∈ [(1, 226), (2, 303), (3, 417), (4, 596), (5, 912)],
      idealMean positions V (fun source => (Ends.within V logits source 256 text 1000 ((1000 + 128) * 2 ^ (q.1 + 1))).ncard) ≤ 2 ^ q.2) := by
  refine ⟨fun prompt output ⟨fit, P, m, scored⟩ => ?_, fun few text some positions room => few_within _ _ _ few some room⟩
  cases Option.mem_unique m is
  have v : function.ends.vocabulary = setup.schedules.terms.vocabulary := congrArg (·.vocabulary) ((Proof.facts setup).2.2.2.2.2 _ (List.mem_of_getElem? is))
  rw [Proof.oneRace weights is] at scored
  have long : (request prompt output).replyLength = output.length := by simp [Request.replyLength, Request.length, request]
  refine ⟨?_, fun k m e => ?_⟩
  · have := scored_within function.ends.vocabulary (function.logits weights.tensors) (request prompt output).temperature (prompt.drop 10) (c := (request prompt output).scoreClass) (seed := (request prompt output).seed) (reply := output)
      (List.length_pos_iff.1 (by simpa [request] using fit.2.2.1)) fun w m => v ▸ fit.2.2.2.2.2.1 w (List.mem_append_right _ m)
    rw [List.length_drop] at this
    exact this scored
  · rw [Request.G, e, long]; refine (min_le_right _ _).trans (Nat.mul_le_mul_left _ ?_); clear e; revert k; decide
/-- **Without noise no such bound holds**: at temperature 0, under flat logits, every well-formed output is valid at every class but the exact ones. That such weights are in the format is not stated. -/
theorem flatLogitsPassAll (flat : ∀ text word, function.logits weights.tensors text word = 0) (prompt output) (fit : setup.WellFormed prompt output)
    (cold : (request prompt output).temperature = 0) (loose : (request prompt output).scoreClass % 7 ≠ 0) : setup.ValidOutput weights prompt output := by
  have v : function.ends.vocabulary = setup.schedules.terms.vocabulary := congrArg (·.vocabulary) ((Proof.facts setup).2.2.2.2.2 _ (List.mem_of_getElem? is))
  refine ⟨fit, function, is, ?_⟩
  rw [Proof.oneRace weights is]
  exact flat_scored _ _ _ cold flat (v ▸ Nat.lt_of_lt_of_le two_pos (Proof.facts setup).2.2.2.2.1.1) loose (by have := fit.2.2.1; simp only [Request.judged, Request.replyLength, Nat.card_Ico]; omega)
end KL.Final
