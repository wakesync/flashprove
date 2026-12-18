-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSealedRoomsRead.lean: rooms that the programs read meet the premise of the rooms' sealing. -/
import KL.FinalSealedRoomsArgument
import KL.FinalSets
namespace KL.Final.Rooms
open KL.Klv KL.Main KL.Bridge
theorem Proof.oneLast {f} {x y : Option String} (a : (x = none → ¬", states ".toUTF8.toList <:+: f) ∧ ∀ t ∈ x, Says.Last f t) (b : (y = none → ¬", states ".toUTF8.toList <:+: f) ∧ ∀ t ∈ y, Says.Last f t) :
    x.map (Says.digest ·.toUTF8.toList) = y.map (Says.digest ·.toUTF8.toList) := by
  have has {x} (k : Says.Last f x) : ", states ".toUTF8.toList <:+: f :=
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans ((show _ = _ from k) ▸ List.take_prefix ..)).isInfix.trans (List.drop_suffix ..).isInfix
  cases x <;> cases y; exacts [rfl, absurd (has (b.2 _ rfl)) (a.1 rfl), absurd (has (a.2 _ rfl)) (b.1 rfl), congrArg some ((a.2 _ rfl).digest (b.2 _ rfl))]
theorem Proof.oneMark {f} {x y : Option String} (a : ∀ t ∈ x, Says.Last f t) (b : ∀ t ∈ y, Says.Last f t) (m : x.isSome = y.isSome) : x.map (Says.digest ·.toUTF8.toList) = y.map (Says.digest ·.toUTF8.toList) := by
  cases x <;> cases y; exacts [rfl, (nomatch m), (nomatch m), congrArg some ((a _ rfl).digest (b _ rfl))]
/-- **Rooms whose files klv read can be sealed**, unless one-time files or the statements' parts of two rooms collide under BLAKE2b. keptAndLined_giveRooms gives such rooms. -/
theorem keptRoomsAreRead {kinds : ℕ → Bool} (rooms : Rooms kinds) {pin texts statement tokens : rooms.Room → _} (kept : ∀ room, (rooms.setup room).Read (pin room) (texts room) (statement room) (tokens room))
    (noCollision : ∀ room, let Apart {α β : Type} (digest : α → β) (x : rooms.Room → α) := digest (x room) = digest (x 0) → x room = x 0; let T room := (rooms.files room).schedules
      (∀ part < 2, Apart hexDigest (fun i => firstBytes (texts i) part (T i).kinds (programsOf (T i) part) (tapesAt (T i) part) (keyedAt (T i) part)) ∧ Apart digests fun i => ((rolesOf part).map (texts i)).reduceOption) ∧
      Apart (Option.map fun x : String => Says.digest x.toUTF8.toList) (fun i => (rooms.setup i).part (statement i)) ∧
      Apart (Option.map fun x : String => Says.digest x.toUTF8.toList) fun i => (rooms.setup i).modelPart (statement i)) :
    ∃ read : rooms.Read, (read.texts = texts ∧ read.statement = statement) ∧ Ties read.sealing := by
  suffices ∃ read : rooms.Read, read.texts = texts ∧ read.statement = statement from this.imp fun read k => ⟨k, (sealing_ties read).2⟩
  refine ⟨⟨texts, statement, fun i => ⟨_, _, kept i⟩, fun i => ?_⟩, rfl, rfl⟩
  have h := rooms.alike i; obtain ⟨u, v, z⟩ := h.programs
  have p := (noCollision i).2.1 (Proof.oneLast (Final.Proof.naming (kept i)).1 (by have := (Final.Proof.naming (kept 0)).1; dsimp only [setup] at this ⊢; rwa [← v] at this))
  have q : (rooms.setup i).modelPart (statement i) = (rooms.setup 0).modelPart (statement 0) := (noCollision i).2.2 <| by
    have a := Final.Proof.weighing (kept i); have b := Final.Proof.weighing (kept 0); have n := congrArg Option.isSome p
    simp only [Says.modelFrame, setup, u] at a b
    simp only [PublicFiles.part, Option.isSome_map] at n; have m : ((rooms.setup i).modelPart (statement i)).isSome = ((rooms.setup 0).modelPart (statement 0)).isSome := by simpa only [PublicFiles.modelPart, Option.isSome_map] using n
    exact Proof.oneMark a b m
  refine ⟨fun part lt => List.map_inj_left.2 (first_fixed (Final.Proof.first (kept i)) (Final.Proof.first (kept 0)) (part := part) (by omega) ?_ ((noCollision i).1 part lt).1 ((noCollision i).1 part lt).2 fun _ => ?_).1,
    ⟨p, q⟩, funext fun | false => h.reading | true => ?_⟩
  · rcases part with _ | _ | _; exacts [congrArg (·.bound) u, congrArg (·.bound) v, by omega]
  · rcases part with _ | _ | _; exacts [congrArg (tapesIn ·.data |>.eraseDups) u, congrArg (tapesIn ·.data |>.eraseDups) v, by omega]
  simp only [Bridge.reading, Setup.reading, if_true, u, v, show (rooms.files i).schedules.index.spare = (rooms.files 0).schedules.index.spare from congrArg (·.spare) z, h.layout, h.function.2]
end KL.Final.Rooms
