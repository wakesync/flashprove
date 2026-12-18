-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.ProgramCalls
/-! The keys under which the Rust verifier runs are those that are read from the string of keys. -/
noncomputable section
set_option maxRecDepth 20000
namespace Statements.Bridge
open Proofs Readable
theorem rustCalls (files : AuxiliaryFiles) (n : Published) (i) : let R := rustVerifier files; let P := ((publishedProtocols files).protocol n).iop
    ∃ read, ReadsKeys (explicitSlotVerifier files n) i read ∧ ∀ keys, let x := read keys
      (∀ layout C strings requests bySlot, R.batch n i keys layout C strings requests bySlot → (bySlot = [] → requests ≠ []) ∧ ∃ bytes ∈ [layout, some (layout.getD [])],
        explicitSlotVerifier files n false i bytes x.1 C { strings with weights.key := x.2.1, safeguard.key := x.2.2 } requests bySlot = (.replicate requests.length true, .replicate bySlot.length true)) ∧
      ∀ C string, (R.commit n i keys false C string → (P.weights.passes false P.drawString C (x.2.1, string)).evaluate blake2bHash = true) ∧
        (R.commit n i keys true C string → (P.safeguard.passes true P.drawString C (x.2.2, string)).evaluate blake2bHash = true) := by
  letI : Aux := ⟨files⟩
  let r := realizedSlots
  obtain ⟨K, kept, v⟩ := r.slotVerifier n
  refine ⟨Closed.keysIn (K i), readsBack files n i v, fun keys => ?_⟩
  obtain no | ⟨lt, room, e, h⟩ := realizedRust.batch n i
  · have no {p} (m : bytecode Aux.files n i keys.toByteArray = some p) : False := by rw [no] at m; cases m
    exact ⟨fun _ _ _ _ _ ⟨_, _, _, _, m, _⟩ => (no m).elim, fun _ _ => ⟨fun ⟨_, _, _, m, _⟩ => (no m).elim, fun ⟨_, _, _, m, _⟩ => (no m).elim⟩⟩
  intro x
  obtain ⟨key, a, b, cut, k⟩ := h.keyed (keys := keys.toByteArray) (kept _).1 (kept _).2
  rw [Quick.Run.L_toByteArray] at cut
  obtain ⟨u, u', u''⟩ := Closed.parts_inj (k := x.1) (a := x.2.1) (b := x.2.2) cut
  rw [u, u', u'']
  rw [← e] at k; erw [r.protocol]; simp only [← List.map_const']
  refine ⟨?_, fun _ _ => ⟨?_, ?_⟩⟩
  · rintro _ _ _ _ _ ⟨p, w, g, b, m, yes, ⟨⟩⟩
    obtain ⟨one, l, m, z, -⟩ := (k p m).2 w g b yes
    refine ⟨by simpa [requestsOf] using one, l.map Quick.Run.L, ?_, (v ..).trans ((if_pos (Nat.le_of_lt_succ lt)).trans z)⟩
    unfold fv.files.Batch.places at m; revert m; cases b.layout <;> rintro (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [.head _, .tail _ (.head _), .head _, .head _]
  · rintro ⟨p, z, _, m, yes, ⟨⟩⟩; exact (if_neg Bool.false_ne_true).mp ((k p m).1 false z _ yes)
  · rintro ⟨p, z, _, m, yes, ⟨⟩⟩; exact (if_pos rfl).mp ((k p m).1 true z _ yes)
open Extra.EqualStamps in
theorem rustTwins (files : AuxiliaryFiles) (n : PublishedSameWeights) : ∃ read : Bytes → IndexKey,
    (∀ C M r π opening, sameWeightsVerifier files n false C M r π opening → read (Closed.pack {} π.weights.key {}) = π.weights.key) ∧
    ∀ keys C M r strings opening, (rustVerifier files).sameWeights n keys C M r strings opening → sameWeightsVerifier files n false C M { r with bits := 0 } { strings with weights.key := read keys } opening := by
  letI : Aux := ⟨files⟩
  obtain ⟨K, kept, form, v⟩ := realizedTwins.verifier n
  refine ⟨fun s => keyIn s.toByteArray, fun C M r π opening yes => ?_, fun keys => ?_⟩
  · erw [v] at yes
    have key := (of_decide_eq_true (Bool.and_eq_true_iff.1 yes).1).2.2
    generalize π.weights.key = a at key ⊢; obtain ⟨id, c⟩ := a
    dsimp only; rw [keyIn, KL.Bridge.Tie.toList_eq, Quick.Run.L_toByteArray]
    split at key; swap; · cases ClosedTwin.blank_iff.1 key; rfl
    have long : (id ++ (c.drop 32).take 32).length = 64 := by dsimp only at key; rw [List.length_append, List.length_take, List.length_drop]; omega
    rw [show Closed.pack {} ⟨id, c⟩ {} = id ++ (c.drop 32).take 32 ++ c from List.append_nil _]
    exact congrArg₂ _ (by rw [List.append_assoc]; exact List.take_left' key.1) (List.drop_left' long)
  rintro _ _ _ ⟨_, _, _, _, _⟩ _ ⟨p, own, root, b, m, yes, ⟨⟩, mem⟩
  obtain ⟨room, e, h⟩ := realizedRust.twin n
  obtain ⟨c, score, prompt, one, words, k⟩ := h.keyed (realized.closed n.claim.served).files kept form (e ▸ m) own root b yes
  simp only [requestsOf, one, List.map_singleton, List.mem_singleton, words] at mem; cases mem
  erw [v]; exact k
end Statements.Bridge
