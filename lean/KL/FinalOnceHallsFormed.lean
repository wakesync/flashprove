-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceHallsFormed.lean: KL/FinalOnceOneIndex for picked halls. -/
import KL.FinalOnceOneIndex
import KL.FinalOnceHalls
namespace KL.Final
open KL.Klv KL.Main KL.Bridge HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
/-- The half of the files that holds a seat's one-time program, under its bytes if it is sealed. -/
def Seat.onceHalf (seat : Seat) (guard : Bool) : Half := let T := match seat with | .kit s => (s.rooms.setup 0).schedules | .sealed s b => (s.rooms.sealed b 0).schedules | .judge j .. => j.schedules
  bif guard then T.guard else T.model
def Hall.half {G : Floor} (J : Hall G) : J.Program → Half := fun y => (J.seat y.1).onceHalf y.2
theorem Once.Proof.sealedSpeaks (u : Setup) (y : Seal) (formed : u.FormedOnce) (g) : let S := Guarded.stack (u.kernel.named (u.names y)) g; let T := (u.sealed y).schedules; let h := bif g then T.guard else T.model
    S.once.near.isSome → (Speaks S h ∧ (u.sealed y).onceFrame g = h.indexFrame) ∧ S.FormedOnce := by
  have k := Guarded.sides (S := u.kernel.named (u.names y)) (Pair.passes_named _ _ (Final.Proof.checked u.accepted).1.passes); have F := (Spun.formedOnceNamed (u.names y) formed.2.1).1 g
  obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := u <;> cases g <;> intro _ _ _ has <;> first | exact ⟨⟨⟨k.1, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, F has⟩ | exact ⟨⟨⟨k.2, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, F has⟩
theorem Once.Proof.seatSpeaks (seat : Seat) (formed : seat.FormedOnce) (g) (has : (seat.onceOf g).1.once.near.isSome) :
    (Speaks (seat.onceOf g).1 (seat.onceHalf g) ∧ (seat.onceOf g).2 = (seat.onceHalf g).indexFrame) ∧ (seat.onceOf g).1.FormedOnce := by
  obtain s | ⟨s, b⟩ | ⟨j, _⟩ := seat
  · exact ⟨setupSpeaks _ g, (formed.2 0).1.2.1.1 g (by cases g <;> exact has)⟩
  · exact sealedSpeaks _ _ (formed.2 0).1 g has
  · exact ⟨judgeSpeaks _ g, formed.2.1.1 g (by cases g <;> exact has)⟩
/-- **Picked halls have the form** if each seat has it, and the frames name their indexes; short of a collision in a hall. -/
theorem Halls.formedOnce {G : Floor} {J : Halls G} (seats : ∀ ids i, let seat := (J.hall ids).seat i; seat.FormedOnce ∧ ∀ guard, onceTied (seat.onceHalf guard))
    (noCollision : ∀ ids, Set.InjOn hexDigest {x | ∃ y, x ∈ onceNaming ((J.hall ids).half y)}) : J.FormedOnce := fun ids => by
  let H := J.hall ids
  have each : ∀ y, H.indexes.has y → let S := H.indexes.system y; ((Once.Proof.Speaks S (H.half y) ∧ H.indexes.frame y = (H.half y).indexFrame) ∧ S.FormedOnce) ∧ S.once.near.isSome := by
    rintro ⟨i, g⟩ has
    exact ⟨Once.Proof.seatSpeaks _ (seats ids i).1 g has, has⟩
  exact ⟨fun i => (seats ids i).1, fun y z a b e => have u := each y a; have v := each z b
    Once.Proof.oneIndex u.1.1.1 v.1.1.1 ⟨(seats ..).2 _, (seats ..).2 _⟩ ⟨u.1.2, v.1.2⟩ ⟨u.2, v.2⟩ (u.1.1.2.symm.trans (e.trans v.1.1.2)) ((noCollision ids).mono fun _ m => m.elim (fun u => by exact ⟨y, u⟩) fun u => by exact ⟨z, u⟩)⟩
end KL.Final
