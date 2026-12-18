-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderEven.lean: when the defined test of a try is the service's. After KL/FinalOnceEven. -/
import KL.KeyedInOrderRooms
import KL.FinalOnceEven
namespace KL.Final.Rooms
/-- **The test doesn't follow the string** where the room reads the safeguard's own rows alone, if the routine's batch tables don't read the string, or meet the rules wherever some tables do. -/
theorem Routine.firstEven_ofTheTexts {kinds} {rooms : Rooms kinds} {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights) {places : rooms.Places} (bare : staff.first places.1 → staff.ReadsBare places.1)
    (fill : (∀ string other, routine.fill string = routine.fill other) ∨ ∀ requests, routine.troupe.Fits (weights, safeguard) places requests → routine.troupe.Met (weights, safeguard) places requests) (scoreClass request) :
    routine.FirstEven places scoreClass request := fun s s' y => by
  let C := routine.troupe; let x : C.Secrets := (weights, safeguard); let l := [Keyed.alone scoreClass request]
  have a ω s s' : let D := Proof.constant C ω; (D.crew s x).Met (D.W.load s x) places l → (D.crew s' x).Met (D.W.load s' x) places l := Proof.elsewhere (m := places) (l := l) (s := s) (s' := s') routine (bare y.1) ω
  have b : (∀ s s', C.tables s = C.tables s') ∨ (C.Fits x places l → C.Met x places l) := fill.imp (fun e => e) fun able => able l
  exact ⟨y.1, Proof.spread C x places l a b s s' y.2⟩
end KL.Final.Rooms
