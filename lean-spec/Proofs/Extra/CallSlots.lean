-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.Calls
import Proofs.Goals.ExtraCallSlots

open Statements Proofs.Calls

attribute [local irreducible] KL.Hash.blake concreteHash in
theorem Proved.cachedCallsCheckSlots : delta% Statements.Goal.cachedCallsCheckSlots := by
  intro pp i build o B slots S
  refine ⟨gives pp i build o B slots, by simp only [S, flashProveCachingVerifier, cachingVerifierWithSlots, cachingCalls], fun some answers => ?_, fun hash => ?_⟩
  · have k := split_iff (B.records.map (KL.Entry.asked B.sent)) (slots.map fun x => (⟨x.slot, x.bits, x.opening.toByteArray⟩ : KL.Klv.Veiled)) answers
    rw [List.length_map, List.length_map] at k
    rw [← k]
    show KL.Entry.exit _ _ _ _ ≠ 0 ∧ (KL.Entry.exit _ _ _ _ ≠ 1 ↔ _)
    have ne : (slots.map fun x => (⟨x.slot, x.bits, x.opening.toByteArray⟩ : KL.Klv.Veiled)).length ≠ 0 := by simpa using some
    unfold KL.Entry.exit; split <;> rename_i yes
    · rw [if_neg fun z => ne z.1.2]; exact ⟨by decide, iff_of_true (by decide) yes.1⟩
    · exact ⟨by decide, iff_of_false (by decide) fun z => yes ⟨z, .inr ne⟩⟩
  · rw [hash_L, printedDigest, KL.Entry.filesDigest, Proofs.Surface.toList_eq]
    cases B.batchLayout <;> simp only [List.toByteArray_append, Proofs.Calls.hash_eq, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some] <;> rfl
