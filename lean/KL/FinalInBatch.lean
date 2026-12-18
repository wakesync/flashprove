-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalInBatch.lean: the single statement for one client in a shared batch, at every path of the verifier (whole or shared slots, the stock safeguard or a statement's own); the other requests of the batch are the witness.
Binding adds nothing beyond statement 6: the relation's language at weights w is {x | ValidOutput w x ∧ Enters x}, and the extractor's witness is a filler made from the instance.
What is new is completeness for batch proofs and privacy of the weights and of the other requests. -/
import KL.FinalMore
import KL.FinalBatches
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference CommitAndProve HashCore.F128
open scoped ENNReal Classical

/-! ## The relation, the extractor's company and V's first test -/

noncomputable section
/-- **V's first test**, on the instance alone: the number is that of a slot, with a classifier in the first half, and with shared slots the request has room there behind empty texts.
The executable verifier reads no number and makes no such test. -/
def PublicFiles.Enters : (files : PublicFiles) → files.Places → PlacedRequest → Prop
  | ⟨files, _, true⟩, places, x => x.slot < files.schedules.slots ∧ if files.schedules.spans = 0 then x.slot < files.schedules.slots / 2 else roomy files.schedules places (x.batch (.replicate x.slot ([], [])))
  | ⟨files, _, false⟩, _, x => x.slot < files.schedules.slots
/-- The extractor's company, a filler that is a function of the instance alone: copies of the client's request with whole slots or a classifier, empty texts with shared slots.
So binding says nothing of the real company. -/
def PublicFiles.filler : (files : PublicFiles) → PlacedRequest → Company
  | ⟨files, _, true⟩, x => .replicate x.slot (if files.schedules.spans = 0 then (x.prompt, x.output) else ([], []))
  | ⟨_, _, false⟩, x => .replicate x.slot (x.prompt, x.output)
end

/-! ## Lemmas on the paths -/

/-- A batch that is admitted lets its client's instance in. -/
theorem Proof.enters_of_admitted (path : PublicFiles) (places : path.Places) {x : PlacedRequest} {others : Company} (le : x.slot ≤ others.length)
    (admitted : path.Admitted places ((x.batch others).map fun text => (⟨0, text.1, text.2⟩ : ClientRequest))) : path.Enters places x := by
  obtain ⟨files, further, _ | _⟩ := path
  · replace admitted := admitted.1
    rw [List.length_map, PlacedRequest.batch_length] at admitted
    show x.slot < files.schedules.slots; omega
  · obtain ⟨long, room⟩ := admitted
    rw [List.length_map, PlacedRequest.batch_length] at long
    rw [System.texts, PlacedRequest.texts, Says.Further.placed] at room
    refine ⟨by omega, ?_⟩
    split at room <;> rename_i z <;> [(rw [if_pos z]; have := room.1; rw [PlacedRequest.batch_length] at this; omega); rw [if_neg z]]
    have own (i : ℕ) (text : List Token × List Token) (m : text ∈ (x.batch (.replicate x.slot ([], [])))[i]?) (valid : (request text.1 text.2).Valid files.schedules.terms) :
        text ∈ (x.batch others)[i]? := by
      by_cases e : i = x.slot
      · subst e
        rw [Option.mem_def, PlacedRequest.batch_slot (List.length_replicate ..).ge] at m
        exact (PlacedRequest.batch_slot le).trans m
      · obtain rfl : text = ([], []) := by
          simp only [PlacedRequest.batch, List.take_replicate, List.drop_replicate, Nat.min_self, Nat.sub_self, List.replicate_zero, Option.mem_def, List.getElem?_append,
            List.length_replicate] at m
          split at m
          · exact List.eq_of_mem_replicate (List.mem_of_getElem? m)
          · obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 m
            simp at lt; omega
        exact absurd valid.1 (by simp [request])
    exact fun i text m valid => room i text (own i text m valid) valid
/-- An instance that V lets in, with a valid request, sits in the batch of the extractor's company. -/
theorem Proof.admitted_filler (path : PublicFiles) (places : path.Places) {x : PlacedRequest} (valid : (request x.prompt x.output).Valid path.schedules.terms)
    (enters : path.Enters places x) : x.slot ≤ (path.filler x).length ∧
      path.Admitted places ((x.batch (path.filler x)).map fun text => (⟨0, text.1, text.2⟩ : ClientRequest)) := by
  obtain ⟨files, further, _ | _⟩ := path
  · replace enters : x.slot < files.schedules.slots := enters
    refine ⟨(List.length_replicate ..).ge, ?_, fun r m => ?_⟩
    · rw [List.length_map, PlacedRequest.batch_length]; show (List.replicate x.slot _).length + 1 ≤ _; rw [List.length_replicate]; exact enters
    · obtain ⟨t, among, rfl⟩ := List.mem_map.1 m
      obtain rfl : t = (x.prompt, x.output) := by
        rcases List.mem_append.1 among with m | m
        · exact List.eq_of_mem_replicate (List.mem_of_mem_take m)
        · exact (List.mem_cons.1 m).elim id fun m => List.eq_of_mem_replicate (List.mem_of_mem_drop m)
      exact valid
  · replace enters : x.slot < files.schedules.slots ∧ if files.schedules.spans = 0 then x.slot < files.schedules.slots / 2 else roomy files.schedules places (x.batch (.replicate x.slot ([], []))) := enters
    refine ⟨(List.length_replicate ..).ge, ?_, ?_⟩
    · show List.length _ ≤ _; rw [List.length_map, PlacedRequest.batch_length]; show (List.replicate x.slot _).length + 1 ≤ _; rw [List.length_replicate]; exact enters.1
    · show Says.Further.placed _ _ (System.texts _); rw [System.texts, PlacedRequest.texts, Says.Further.placed, PublicFiles.filler]; have := enters.2
      split <;> rename_i z <;> simp only [z, if_true, if_false] at this; swap; · exact this
      refine ⟨by rw [PlacedRequest.batch_length, List.length_replicate]; exact this, fun t among => ?_⟩
      obtain rfl : t = (x.prompt, x.output) := (List.mem_append.1 among).elim (fun m => List.eq_of_mem_replicate (List.mem_of_mem_take m)) fun m => (List.mem_cons.1 m).elim id fun m => List.eq_of_mem_replicate (List.mem_of_mem_drop m)
      exact valid
/-- A request in the relation is valid for the schedules' terms. -/
theorem Proof.valid_of (setup : Setup) {w p o} (yes : setup.ValidOutput w p o) : (request p o).Valid setup.schedules.terms :=
  yes.1.2.2.more (Proof.facts setup).2.2.2.1.2.1
end KL.Final
