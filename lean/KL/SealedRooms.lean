-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealedRooms.lean: definitions and lemmas under statements 4 and 5 for rooms whose files are sealed under the hash function of the game. After KL/RoomsProvider and RoomsServe. -/
import KL.SealedServe
import KL.SealedTroupe
import KL.RoomsServe
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted PublicFiles
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- The bytes that hold digests: frames and first bytes of the one-time proofs, for all rooms, and the first bytes of each room's batches with what they name. -/
structure Seal where
  (frame safeguardFrame oneTime safeguardOneTime : Bytes)
  (batch states indexFrame : rooms.Room → Bytes)
  onceFrames : Option (Bytes × Bytes) := none
variable {rooms} in
def Seal.at (bytes : rooms.Seal) (room : rooms.Room) : Final.Seal := { bytes with batch := bytes.batch room, states := bytes.states room, indexFrame := bytes.indexFrame room }
/-- The files of a room with these bytes. -/
abbrev sealed (bytes : rooms.Seal) (room : rooms.Room) : PublicFiles := (rooms.setup room).sealed (bytes.at room)
def names (bytes : rooms.Seal) : Names rooms.Places := ⟨bytes.oneTime, bytes.safeguardOneTime, bytes.frame, bytes.safeguardFrame, fun places => ((rooms.setup places.1).names (bytes.at places.1)).describe places.2⟩
variable {rooms}
namespace Provider
variable (provider : rooms.Provider) (sealer : RandomizedOracleAlgorithm rooms.Seal) (bytes : rooms.Seal) (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash)
/-- Served, by the checks of the sealed files of the room that ran. -/
def ServedUnder (asked : ServiceView rooms.interface) : Prop := let view := asRun asked
  (∀ shown ∈ asked.batches, shown.2.1.1.map provider.standsFor = shown.1) ∧
  ∃ first ∈ view.published.head?, let commitments := (view.commitment, first.safeguardCommitment)
  (rooms.sealed bytes 0).Opens safeguard weights hash commitments ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.1) ∧
  ∀ index places file packages, view.withoutLinks.batches[index]? = some (places, file, packages) → ∃ evidence reports, let room := places.1; let sealed := rooms.sealed bytes room
    let proof files : sealed.Proof := (Places.sealed places.2 _, besideSetup (first.weights, first.safeguardWeights) files)
    (∀ part, (index, (), part) ∈ view.withoutLinks.parts → part = some (file.1, evidence, reports)) ∧
    (∀ slot < (rooms.files room).schedules.slots, (sealed.readings hash commitments (proof file.1) evidence slot).isSome) ∧
    ∀ member slot own, (member, slot, own) ∈ packages → if (rooms.setup (provider.standsFor places).1).WellFormed (0 :: member.prompt) member.output then
      ∃ client ∈ own, sealed.Proved (safeguard.at room) (weights.at room) hash commitments (provider.score weights room member) member (proof { file.1 with client }) fun shared evidence' => shared = proof file.1 ∧ evidence' = evidence
    else own = none
end Provider
namespace Proof
def Opened {W G} (O : Once W G) (w : W) (s : G) (h : Hash) (c c' : Commitment) : Prop :=
  (∃ r, c = ((O.model.dress O.laid).salted.commit O.pieces w r).evaluate h) ∧ ∃ r, c' = ((O.guard.dress O.laid').salted.commit O.pieces s r).evaluate h
theorem opened {I} {C : Troupe p128 I} {first x h c c'} (k : C.Opens first x h c c') : Opened C.S.oneTime x.1 x.2 h c c' := ⟨k.1, k.2 _ rfl⟩
theorem Opened.files {files : PublicFiles} {w s h c c'} (k : Opened files.kernel.oneTime w s (endRule.on h) c c') : files.Opens s w h (c, c') :=
  ⟨k.1.imp fun _ a => a.trans (evaluate_underRule ..).symm, k.2.imp fun _ a => a.trans (evaluate_underRule ..).symm⟩
theorem once_sealed (files : PublicFiles) (bytes d) : (files.kernel.named { files.names bytes with describe := d }).oneTime = (files.sealed bytes).kernel.oneTime :=
  have a (S : Spun p128) (x d) : (S.named { x with describe := d }).oneTime = (S.named x).oneTime := rfl
  have b {S S' : Spun p128} (e : S = S') : S.oneTime ≍ S'.oneTime := by cases e; rfl
  (a ..).trans (eq_of_heq (b (files.sealedKernel_eq bytes)))
variable (staff : rooms.Staff) (bytes : rooms.Seal)
theorem opens_under {w : rooms.Weights} {s : rooms.Safeguard} {h c c'} (k : (staff.troupe.best.named (rooms.names bytes)).Opens staff.somePlaces (w, s) (endRule.on h) c c') : (rooms.sealed bytes 0).Opens s w h (c, c') :=
  Opened.files ((congrArg (Opened · w s _ c c') (once_sealed (rooms.setup 0) (bytes.at 0) (rooms.setup 0).kernel.describe)).mp (opened k))
end Proof
end KL.Final.Rooms
