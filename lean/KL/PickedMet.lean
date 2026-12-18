-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedMet.lean: the schemes whose step 2 hashes by the oracle, beside the programs: klv seal gives their check, and under BLAKE2b they are the schemes of KL/OnceSchemeSetup and KL/OnceSchemeRooms. Their errors in numbers. -/
import KL.PickedSetupTop
import KL.PickedRoomsTop
import KL.FinalKeyedFrames
noncomputable section
namespace KL.Picked
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open scoped ENNReal Classical
/-- The queries of step 2 and of the indexer count as the adversary's. With the sealers below they are 454 for a setup and 11,118 for rooms. -/
theorem pickedError_le (q : ℕ) : pickedError (310 + 144) q ≤ q / 2 ^ 128 + 1 / 2 ^ 118 + 4 * collisionError (q + 2 ^ 55) ∧ pickedError (6634 + 4484) q ≤ q / 2 ^ 128 + 3 / 2 ^ 116 + 4 * collisionError (q + 2 ^ 55) := by
  have k (paid : ℕ) (c : ℚ≥0) (le : paid / 2 ^ 128 + 1 / 2 ^ 119 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125 ≤ c) : pickedError paid q ≤ q / 2 ^ 128 + up c + 4 * collisionError (q + 2 ^ 55) := by
    refine le_of_eq_of_le (b := q / 2 ^ 128 + up (paid / 2 ^ 128 + 1 / 2 ^ 119 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125) + 4 * collisionError (q + 2 ^ 55)) ?_ (by gcongr; exact up_mono le)
    rw [pickedError, setupError, Nat.cast_add, ENNReal.add_div]; simp only [up_add]; simp [up, div_eq_mul_inv]; ring
  exact ⟨(k _ (1 / 2 ^ 118) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]), (k _ (3 / 2 ^ 116) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up])⟩
variable [Lifetime]
/-- **At the program.** Where the check of KL/OnceSchemeSetup passes and klv seal took the files, some sealer is admitted, and under BLAKE2b all steps and the extractor are those whose verifier is klv pair's. -/
theorem OneSetup.atTheProgram (rules : Keyed.OneSetup.Rules) : ∃ sealer : OneSetup.Sealer 310, ∀ pp (passes : Once.OneSetup.Passes pp) {build}, passes.toPasses.setup.SealedAllAs build →
    OneSetup.Admitted sealer pp ∧ let X := OneSetup.named OneSetup.inner rules pp ((OneSetup.digests sealer pp).evaluate blake2b); let Y := Once.OneSetup.named rules pp
      X.argument = Y.argument ∧ X.linking ≍ Y.linking ∧ X.extractor ≍ Y.extractor := by
  obtain ⟨sealer, k⟩ := OneSetup.someSealer
  refine ⟨sealer, fun pp passes build sealed => ?_⟩
  have c : OneSetup.Checked pp := ⟨passes.toPasses, passes.formed, sealed.formed.2.1⟩
  refine ⟨(k pp c).1, ?_⟩
  rw [(k pp c).2, OneSetup.named, NamedAfter.ifPasses_pos (show OneSetup.Takes pp (pp.files.own, true) from ⟨c, rfl, c.formed⟩), show Once.OneSetup.named rules pp = _ from dif_pos passes]
  exact OneSetup.atOwnBytes ..
/-- The same for rooms that pin the same one-time texts, which no program here compares. -/
theorem Rooms.atTheProgram (rule : Keyed.Rooms.Rule) : ∃ sealer : Rooms.Sealer 6634, ∀ pp (passes : Once.Rooms.Passes pp) {build : pp.Room → String}, (∀ room, (passes.toPasses.rooms.setup room).SealedAllAs (build room)) → Rooms.OneText pp →
    Rooms.Admitted sealer pp ∧ let X := Rooms.named Rooms.inner rule pp ((Rooms.digests sealer pp).evaluate blake2b); let Y := Once.Rooms.named rule pp
      X.argument = Y.argument ∧ X.linking ≍ Y.linking ∧ X.extractor ≍ Y.extractor := by
  obtain ⟨sealer, k⟩ := Rooms.someSealer
  refine ⟨sealer, fun pp passes build sealed one => ?_⟩
  have c : Rooms.Checked pp := ⟨passes.toPasses, passes.formed, fun room => (sealed room).formed.2.1⟩
  have takes := (k pp c one).1 blake2b
  refine ⟨(k pp c one).1, ?_⟩
  rw [(k pp c one).2] at takes ⊢
  rw [Rooms.named, NamedAfter.ifPasses_pos takes, show Once.Rooms.named rule pp = _ from dif_pos passes]
  exact Rooms.atOwnBytes ..
end KL.Picked
