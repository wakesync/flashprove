-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeKeysMet.lean: acceptance by klv's keep and seal and by klr gives the check of KL/PathsSchemeKeys. -/
import KL.PathsSchemeKeys
namespace KL.Keyed.Late.Any
open KL.Klv KL.Final KL.Klp.Rooms
open KL.Bridge hiding Setup
open Keyed.Any (PublicParameters)
/-- klr passed a roster whose first line is that of number 0, and which holds this key. Each key may have a roster of its own, made at any time. -/
def Rostered (pp : PublicParameters) (line : Line) (name : pp.Name) : Prop := ∃ kinds, ∃ rooms : Final.Rooms kinds, ∃ (room : rooms.Room) (plans : rooms.Room → Option Scrolls) (first : rooms.Room → Bool) (lines : rooms.Room → Line),
  ((rooms.setup 0).toPublicFiles = pp.publicFiles pp.base ∧ (rooms.setup room).toPublicFiles = pp.publicFiles name) ∧ (∀ r, (rooms.setup r).Lined (plans r) (first r) (lines r)) ∧ (Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines)) ∧
  ((plans 0).map Klp.Rooms.wide = some (pp.plans 0) ∧ (plans room).map Klp.Rooms.wide = some (pp.plans name)) ∧ (first 0 = pp.first 0 ∧ first room = pp.first name) ∧ lines 0 = line
theorem Rostered.keys {pp : PublicParameters} {line} (rosters : ∀ name, Rostered pp line name) : pp.AreKeys := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩ <;> obtain ⟨_, rooms, room, _, _, _, ⟨a, b⟩, -⟩ := rosters n
  exacts [b ▸ rooms.accepted room, b ▸ rooms.listed room, (congrArg₂ Files.Alike (congrArg (·.toFiles) b) (congrArg (·.toFiles) a)).mp (rooms.alike room),
    (congrArg (·.further.map (·.1)) b).symm.trans ((rooms.settings room).trans (congrArg (·.further.map (·.1)) a))]
/-- **Not empty**: given the tie to the spec, klv's keep and seal on each key and klr's yeses, with weights, the check passes within the printed numbers. No program compares two rosters: that first bytes differ
and that masks have at most 32 lengths is shown by one roster for its own rooms and is assumed otherwise. Short of a collision among the digests of the indexes. -/
theorem notEmpty [Lifetime] (pp : PublicParameters) {line} (rosters : ∀ name, Rostered pp line name) (tied : ∀ name : pp.Name, (pp.pinned name).States (pp.publicFiles name) (pp.spec name) (pp.par.at name))
    {build : pp.Name → String} (seals : ∀ name, ((Rostered.keys rosters).keys.setup name).SealedAs (build name)) (apart : (Rostered.keys rosters).keys.Apart)
    (noCollision : ∀ name other : pp.Name, let T := (pp.files name).schedules; let T' := (pp.files other).schedules
      (hexDigest (indexBytes T) = hexDigest (indexBytes T') → indexBytes T = indexBytes T') ∧ (digests (dataOf T) = digests (dataOf T') → dataOf T = dataOf T'))
    (weights : Nonempty pp.Weights) (requests : 1 ≤ pp.par.requests ∧ pp.par.requests ≤ min line.serves Lifetime.turns) (links : pp.par.links ≤ min line.links (2 ^ 15)) : Passes pp := by
  have each (n : pp.Name) : ∃ kinds, ∃ rooms : Final.Rooms kinds, ∃ room, ∃ staff : rooms.Staff, (rooms.files 0 = pp.files 0 ∧ rooms.files room = pp.files n ∧ rooms.further room = pp.further n ∧ kinds room = pp.kinds n) ∧
      (staff.plans 0 = pp.plans 0 ∧ staff.plans room = pp.plans n) ∧ (staff.first 0 = pp.first 0 ∧ staff.first room = pp.first n) ∧ staff.Renews ⟨pp.par.links, pp.par.requests⟩ := by
    obtain ⟨_, rooms, room, _, _, _, ⟨a, b⟩, lined, yes, ⟨p, q⟩, f, rfl⟩ := rosters n
    obtain ⟨staff, ⟨planned, rfl, -⟩, -, renews⟩ := (roomsChecker_givesStaff rooms lined yes).1 (.inr (show Nonempty (rooms.setup 0).toPublicFiles.Weights from a ▸ weights)) fun _ => []
    exact ⟨_, rooms, room, staff, ⟨congrArg (·.toFiles) a, congrArg (·.toFiles) b, congrArg (·.further) b, congrArg (·.shared) b⟩, ⟨Option.some.inj ((planned 0).symm.trans p), Option.some.inj ((planned room).symm.trans q)⟩, f,
      renews _ links (le_min_iff.1 requests.2).1⟩
  have planned : (Rostered.keys rosters).keys.Planned (pp.plans ·) (pp.first ·) := by
    refine ⟨⟨?_, fun n => ?_⟩, fun n => ?_⟩
    · obtain ⟨_, _, _, staff, -, -, ⟨f, -⟩, -⟩ := each pp.base; exact fun e => (Rooms.Proof.sizes staff.accepted).1 (f.trans e)
    · obtain ⟨_, rooms, room, staff, ⟨a, b, c, d⟩, ⟨p, q⟩, ⟨-, f⟩, -⟩ := each n
      have k := ((Keys.ofRooms_eq rooms).2.2.2 _ _ staff.accepted).1.2 room
      simp only [Keys.ofRooms, a, b, c, d, p, q, f] at k; exact k
    · obtain ⟨_, rooms, room, staff, ⟨-, b, -⟩, ⟨-, q⟩, -⟩ := each n; have k := (staff.accepted.2 room).1; rw [b, q] at k; exact k
  obtain ⟨_, rooms, _, staff, ⟨a, -⟩, ⟨p, -⟩, -, r⟩ := each pp.base
  simp only [Rooms.Staff.Renews, Rooms.Staff.serves, a, p] at r
  exact ⟨⟨Rostered.keys rosters, apart, tied, planned, ⟨requests.1, le_min r.2.2 (le_min_iff.1 requests.2).2⟩, r.1, r.2.1⟩, Keys.formed_ofSeals _ seals noCollision⟩
end KL.Keyed.Late.Any
