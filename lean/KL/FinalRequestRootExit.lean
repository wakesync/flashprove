-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestRootExit.lean: klv pair and klo together are the verifier of requests under a root. After KL/FinalRootOnceExit. -/
import KL.FinalRequestRoot
import KL.FinalRootOnceExit
import KL.RequestRun
import KL.RequestCommitted
import KL.RequestRootDigests
namespace KL.Final.OnRequests
open KL.Klv KL.Main KL.Hash KL.Bond KL.Cards FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- **Bits at a slot, under a root**, are right for any request whose own check passes on the same batch file at this slot. -/
theorem committedBitsUnderRoot (setup : Setup) (formed : setup.FormedOnce) (root : Bond.Root) (shaped : TwinFormed setup root) : SoundUnderTheRoot setup root ((setup.outer.pairedVerifier fun _ => setup.allows).underRule endRule) id
    setup.safeguardExtractor (fun _ => setup.Holds) setup.Gaps (withTwinOnce keyedErrorForMany) :=
  Final.Proof.soundUnderTheRoot shaped (Final.Proof.rows setup).1 (Final.Proof.still' setup) (committedBits setup formed).2 (fun _ _ _ _ h => h.2.1) (Final.Proof.nearAt setup)
theorem _root_.KL.Final.Rooms.OnRequests.committedBitsUnderRoot {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (room : rooms.Room) (root : Bond.Root) (shaped : TwinFormed (rooms.setup room) root) :
    SoundUnderTheRoot (rooms.setup room) root ((rooms.outer.pairedVerifier fun places => (rooms.setup places.1).allows).underRule endRule) (fun weights : rooms.Weights => weights.at room) rooms.safeguardExtractor rooms.Holds
      (fun weights line gap => ∃ other, (rooms.setup other).Gaps (Rooms.Weights.at weights other) line gap) (withTwinOnce keyedErrorForMany) :=
  Final.Proof.soundUnderTheRoot shaped (Rooms.Proof.rows rooms room).1 (Final.Proof.still' (rooms.setup 0)) (Rooms.OnRequests.committedBits rooms formed) (fun _ _ _ _ h => h.2.1) (Final.Proof.nearIn rooms)
/-- **Both programs.** Where klv answers at the plan's own commitment (program_isTheVerifier) and klo passes the twin (Once.twinExits), the twin passes, each request is answered as by the verifier under the told root, and each slot as at the own commitment. -/
theorem underRoot_atThePrograms {setup : Setup} {tag sealed told own safeguardCommitment bytes shared links asked veiled answer twinPin twinTexts certificates files stamp code}
    (answers : Answer setup tag sealed (own, safeguardCommitment) bytes shared links asked veiled answer) (passed : Once.TwinPassed setup twinPin twinTexts certificates told own files stamp code) :
    ∃ root : Bond.Root, (papers twinTexts = .ok (root.papers, true) ∧ root = rootOf root.papers (laidOf twinTexts).1 certificates) ∧ TakesRoot setup root ∧ (setup.FormedOnce → TwinFormed setup root) ∧ (code = 0 ↔ ¬root.alone) ∧
      ∃ first : Tag, (setup.kernel.hasIndex false → first.1 = (L stamp).take 64) ∧ let given := (files.given false told own, first, (L stamp).drop 64)
      (twinToOnce setup root told own given).evaluate blake2b = true ∧ match setup.readPlaces bytes with
      | none => answer = noToAll asked veiled
      | some chosen => let proof file : setup.KeyedProof := ((chosen, tag), L sealed, shared.files safeguardCommitment file, links.files)
        answer = (asked.map fun x => verifiesUnderRoot setup root (told, safeguardCommitment) x.request own given (proof x.client.2.2) (L x.opening),
          veiled.map fun x => verifiesCommitted setup (own, safeguardCommitment) x.slot x.bits (proof .empty) (L x.opening)) := by
  obtain ⟨root, ⟨-, d, e, x, y, -⟩, taken, ⟨first, tagged, yes⟩, named⟩ := passed
  refine ⟨root, ⟨d, e⟩, taken, fun F => Final.Proof.twinFormed F taken ⟨y, by rw [x]⟩, named, first, tagged, ?_⟩
  replace yes : (twinToOnce setup root told own (files.given false told own, first, (L stamp).drop 64)).evaluate blake2b = true := by unfold twinToOnce; exact yes
  refine ⟨yes, ?_⟩
  unfold Answer at answers; revert answers; cases setup.readPlaces bytes; · exact id
  rintro rfl
  exact Prod.ext (List.map_congr_left fun _ _ => by rw [verifiesUnderRoot_eq, yes, Bool.true_and]) rfl
end KL.Final.OnRequests
namespace KL.Keyed.Joined.UnderRoot
open KL.Klv hiding turns
open KL.Final KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open OwnRoot (PublicParameters TwinPasses)
open Quick.Run (L)
attribute [local irreducible] Entry.keep Entry.opening Entry.holding Entry.held Entry.sealingAll verifyKept verifyHeld blake Entry.noteOf Tree.RightRequest Tree.WrongRequest verifies in
/-- **klv pair plays the game on digests** beside a twin that passes, behind keep and seal on the files of a room: on the sealed file, and behind hold, with split and join or without (with join, short of two bases under one note).
After its yes the request is right in this room (in the room asked: rightWhereAsked_onRequests), or its files win the game at BLAKE2b. -/
theorem pair_isInTheGame_onRequests [Lifetime] {copies : ℕ} {order} {pp : PublicParameters} (passes : Passes copies order pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp}
    (tied : TwinPasses passes.once kit c.1 own bond stamp) {build kept sealed out} (keeps : ((passes.once.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) :
    let told := c.2 (pp.guardOf kit); let T := passes.once.tree
    let InTheGame (tag : Tag) (oneTime : Shared) (links batch) (bytes : Option ByteArray) (asked : List Asked) (answer : Verdicts) : Prop :=
      ∀ x, (x, true) ∈ asked.zip answer.1 → ∃ places ∈ ((pp.kits.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, T.RightRequest c trace kit room x.request ∨
        T.WrongRequest (endRule.on blake2b) c trace ⟨kit, (own, bond, stamp), .inr (x.request, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told x.client.2.2, Links.files links), L x.opening)⟩
    (∃ tag, ((pp.kits.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log oneTime links batch bytes asked veiled,
      InTheGame tag oneTime links batch bytes asked (verifyKept log (Entry.opening given log own told oneTime links build (blake false out) out) batch bytes asked veiled)) ∧
    ∀ {file givenAtHold logAtHold oneTime links heads held}, heads ∈ Entry.holding givenAtHold logAtHold own told oneTime links build (blake false file) file → Reached build file heads (own, told) out held →
      ∃ tag, ((pp.kits.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch bytes asked veiled,
        InTheGame tag oneTime links batch bytes asked (verifyHeld log (Entry.held given own told build (blake false held) held) batch bytes asked veiled) := by
  intro told T InTheGame
  have no {tag oneTime links batch bytes asked veiled} : InTheGame tag oneTime links batch bytes asked (noToAll asked veiled) := fun x yes => by cases Final.Proof.zipped yes
  have one {tag oneTime links batch bytes asked veiled answer} {P : Prop} [Decidable P] (k : if P then OnRequests.Answer ((pp.kits.kit kit).room room) tag sealed (own, told) (Option.getD bytes .empty) { oneTime with batch } links asked veiled answer
      else answer = noToAll asked veiled) : InTheGame tag oneTime links batch bytes asked answer := by
    split at k; swap; · exact k ▸ no
    unfold OnRequests.Answer at k; split at k; swap; · exact k ▸ no
    rename_i places read; subst k
    exact fun x yes => ⟨places, read, yes_isInTheGame_onRequests passes c kit room tied (Final.Proof.zipped yes :)⟩
  refine ⟨?_, fun holds road => ?_⟩
  · obtain ⟨_, _, _, _, r, k⟩ := keeps
    obtain ⟨_, r', e, -, tag, named, y⟩ := OnRequests.program_isTheVerifier k seals; obtain rfl := Final.Proof.sameSetup r r' e
    exact ⟨tag, named, fun given log oneTime links batch bytes asked veiled => one ((y log (own, told) oneTime links).1 given batch bytes asked veiled)⟩
  obtain ⟨-, tag, named, k⟩ := OnRequests.joined_isTheVerifier (commitments := (own, told)) holds _ keeps sealed out seals _ road
  exact ⟨tag, named, fun given log batch bytes asked veiled => one ((k given log batch bytes veiled).1 asked)⟩
end KL.Keyed.Joined.UnderRoot
