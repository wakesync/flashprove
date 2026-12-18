-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Emit.Guarantee
import Proofs.Family.ClosedTwins
import Proofs.Stated.PublishedRust

/-! The Rust verifier on the programs that emit, seal and lower make. -/

noncomputable section
namespace Proofs
open Statements Readable
variable [Aux] [∀ n : Published, n.Expands]

/-- The programs are those of rooms, whose keys and twins are the closed ones. -/
structure RealizedRust (r : RealizedSlots) (s : RealizedTwins r.toRealized) : Prop where
  batch : ∀ n i, bytecode Aux.files n i = (fun _ => none) ∨ ∃ (lt : i < (r.closed n).V.last + 1) (room : Room),
    bytecode Aux.files n i = room.bytecode Aux.files false ∧ room.In (filesOn Aux.files) (r.closed n) ⟨i, lt⟩
  «twin» : ∀ n, ∃ (room : Room),
    sameWeightsBytecode Aux.files n = room.bytecode Aux.files true ∧ room.Twins (filesOn Aux.files) (s.twin n)
theorem realizedRust : RealizedRust realizedSlots realizedTwins where
  batch n i := by
    unfold bytecode; rw [n.rooms_eq]; dsimp only
    by_cases lt : i < n.family.last + 1
    · exact .inr ⟨lt, n.family.room ⟨i, lt⟩, by simp only [List.getElem?_ofFn, dif_pos lt, Option.bind_some], (n.built Aux.files).holds _⟩
    · exact .inl (by simp only [List.getElem?_ofFn, dif_neg lt, Option.bind_none])
  «twin» n := ⟨_, congrArg (Room.bytecode · _ _) (Published.first_eq n), (Published.built Aux.files n).twins (Published.hasRoot n) rfl⟩

theorem RealizedRust.accepts {r s} (u : RealizedRust r s) : atFiles% Stated.rustVerifierAcceptsOnlyWhatPasses := fun keys => by
  refine ⟨fun n i => ?_, fun n => ⟨Extra.EqualStamps.keyIn keys.toByteArray, ?_⟩⟩
  · obtain no | ⟨lt, room, e, h⟩ := u.batch n i
    · have no {p} (m : bytecode Aux.files n i keys.toByteArray = some p) : False := by rw [no] at m; cases m
      exact ⟨{}, {}, {}, fun _ _ _ _ _ ⟨_, _, _, _, m, _⟩ => (no m).elim, fun _ _ => ⟨fun ⟨_, _, _, m, _⟩ => (no m).elim, fun ⟨_, _, _, m, _⟩ => (no m).elim⟩⟩
    obtain ⟨K, kept, v⟩ := r.slotVerifier n
    obtain ⟨key, x, y, -, k⟩ := h.keyed (keys := keys.toByteArray) (kept _).1 (kept _).2
    rw [← e] at k; rw [r.protocol]; simp only [v, if_pos (Nat.le_of_lt_succ lt)]
    refine ⟨key, x, y, ?_, fun _ _ => ⟨?_, ?_⟩⟩
    · rintro _ _ _ _ _ ⟨p, w, g, b, m, yes, ⟨⟩⟩
      obtain ⟨one, l, m, z, -⟩ := (k p m).2 w g b yes
      refine ⟨by simpa [requestsOf] using one, l.map Quick.Run.L, ?_, z⟩
      unfold fv.files.Batch.places at m; revert m; cases b.layout <;> rintro (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [.head _, .tail _ (.head _), .head _, .head _]
    · rintro ⟨p, z, _, m, yes, ⟨⟩⟩; exact (if_neg Bool.false_ne_true).mp ((k p m).1 false z _ yes)
    · rintro ⟨p, z, _, m, yes, ⟨⟩⟩; exact (if_pos rfl).mp ((k p m).1 true z _ yes)
  rintro _ _ _ ⟨_, _, _, _, _⟩ _ ⟨p, own, root, b, m, yes, ⟨⟩, mem⟩
  obtain ⟨room, e, h⟩ := u.twin n; obtain ⟨K, kept, form, v⟩ := s.verifier n
  obtain ⟨c, score, prompt, one, words, k⟩ := h.keyed (r.closed n.claim.served).files kept form (e ▸ m) own root b yes
  simp only [requestsOf, one, List.map_singleton, List.mem_singleton, words] at mem; cases mem
  rw [v]; exact k
end Proofs

open Proofs in
theorem Bridged.rustVerifierAcceptsOnlyWhatPasses [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.rustVerifierAcceptsOnlyWhatPasses := fun files => letI : Statements.Aux := ⟨files⟩; realizedRust.accepts
