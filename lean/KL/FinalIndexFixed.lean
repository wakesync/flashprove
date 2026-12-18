-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalIndexFixed.lean: the frame of an index fixes its rows, so rooms that klv kept and sealed have the form that keys ask. -/
import KL.FinalKeyed
import KL.FinalKeyedFrames
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
/-- The bytes that name the two indexes, and the files that they read, don't collide under BLAKE2b. -/
def IndexesApart (setup other : Setup) : Prop := (hexDigest (indexBytes setup.schedules) = hexDigest (indexBytes other.schedules) → indexBytes setup.schedules = indexBytes other.schedules) ∧
  (digests (dataOf setup.schedules) = digests (dataOf other.schedules) → dataOf setup.schedules = dataOf other.schedules)
/-- **7b. The index's frame fixes the index** of files that klv kept and sealed: the names of the string, sizes and code, and at each string the rows; short of a collision. -/
theorem frameFixesTheRows {setup other : Setup} {build build'} (sealed : setup.SealedAs build ∧ other.SealedAs build') (sameFrame : setup.indexFrame = other.indexFrame) (noCollision : IndexesApart setup other) :
    setup.schedules.index.labels = other.schedules.index.labels ∧ setup.SameIndex other :=
  PublicFiles.sameIndex_of_frame (.of setup.accepted sealed.1.formed.1 sealed.1.formed.2.1) (.of other.accepted sealed.2.formed.1 sealed.2.formed.2.1) ⟨sealed.1.named, sealed.2.named⟩ sameFrame noCollision
/-- **Rooms that klv kept and sealed have the form that keys ask**, so the statements of Rooms.Keyed hold of them, unless the indexes of two rooms collide. -/
theorem Rooms.sealedAreFormed {kinds : ℕ → Bool} (rooms : Rooms kinds) {build : rooms.Room → String} (sealed : ∀ room, (rooms.setup room).SealedAs (build room))
    (noCollision : ∀ room other, IndexesApart (rooms.setup room) (rooms.setup other)) : rooms.Formed :=
  rooms.formed_of (sealed · |>.named) (fun room => ⟨(sealed room).formed.1, (sealed room).formed.2.1, (sealed room).formed.2.2.trans (sealed 0).formed.2.2.symm⟩) noCollision
end KL.Final
