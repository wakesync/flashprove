-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestInGame.lean: klv pair's answers are those of the single theorem's verifier, and play the game on digests. -/
import KL.RequestDigests
import KL.RequestRun
noncomputable section
namespace KL.Keyed
open KL.Klv hiding turns
open KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Top (CutAtHeads cutAtHeads proofOfFiles)
open Quick.Run (L)
open scoped ENNReal Classical
attribute [local irreducible] blake2b in
theorem Once.Proof.verified {files : PublicFiles} {tag sealed c c' shared} {links : Option (ByteArray × ByteArray)} {places} {scoreClass : ℕ} {words reply file bits opening}
    (fit : files.WellFormed (scoreClass :: words) reply) (listed : files.allows (scoreClass :: words)) : let cuts := cutAtHeads files c c' shared links
    (CutAtHeads files cuts.1 cuts.2.1 cuts.2.2 ∧ Once.OnceAccepts files places tag sealed scoreClass cuts.1 cuts.2.1 cuts.2.2 ⟨words, reply, some bits⟩ { proofOfFiles shared file with evidence := [opening] }) ↔
      verifies files (c, c') ⟨scoreClass :: words, reply, bits⟩ ((places, tag), sealed, shared.files c' file, Links.files (links.map (·.1), links.map (·.2))) opening := by
  intro cuts
  have e : whole cuts.1 cuts.2.1 { proofOfFiles shared file with evidence := [opening] } = shared.files c' file := by simp only [whole, cuts, cutAtHeads, cut, List.take_append_drop]; rfl
  have e' : linkFiles cuts.2.2 = Links.files (links.map (·.1), links.map (·.2)) := by cases links <;> simp [linkFiles, cuts, cutAtHeads, Links.files]
  have k := Once.onceAccepts_iff files places tag sealed scoreClass cuts.1 cuts.2.1 cuts.2.2 words reply bits { proofOfFiles shared file with evidence := [opening] } opening rfl
  rw [e, e'] at k
  refine ⟨fun y => (k.1 ⟨listed, y.2⟩).2, fun y => ⟨?_, (k.2 ⟨fit, y⟩).2⟩⟩
  have one := (Once.Proof.verifier_eq ..).symm.trans ((verifies_iff ..).1 y).2.1.1
  obtain ⟨_, batch, -⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans (Keyed.Proof.Sound.isSome_unit.1 one))
  obtain ⟨a, b⟩ := Once.Proof.cut_of_batch (modes := files.tagged) (place := id) (Y := files.outer) (part := files.safeguardPart) rfl batch
  refine ⟨a, fun _ m => ?_⟩
  obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
  exact ⟨b.1 _ rfl, b.2 _ rfl⟩
attribute [local irreducible] Entry.opening Entry.holding Entry.held Entry.sealingAll blake in
/-- **klv pair is its two steps.** Behind keep and seal its answer to a request is the test of the listed score, and the steps' answer on this request's receipt and opening alone. Ties that are stated for the steps (Final.Once.Answer, with openings of some slots) so reach the program. -/
theorem _root_.KL.Final.OnRequests.program_isItsSteps {setup : Setup} {build kept sealed out} (keeps : setup.KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) (log commitment safeguardCommitment shared links given batch places) :
    letI : SlotsRead := ⟨false⟩; let opened := Entry.opening given log commitment safeguardCommitment shared links build (blake false out) out
    verifyKept log opened batch places = byCalls setup.allows (onSealed log opened batch places) ∧ ∀ atHold logAtHold, ∀ held ∈ Entry.holding atHold logAtHold commitment safeguardCommitment shared links build (blake false out) out,
      let read := Entry.held given commitment safeguardCommitment build (blake false held) held; verifyHeld log read batch places = byCalls setup.allows (onSealedHeld log read batch places) :=
  OnRequests.Proof.steps keeps seals log commitment safeguardCommitment shared links given batch places
variable [Lifetime]
attribute [local irreducible] blake2b verifies in
/-- **The single theorem's verifier is the program's.** On any seals, with both links or none, its steps on the cut files say what klv pair says to a well-formed request whose score is listed. -/
theorem Once.OneSetup.underSeals_isTheProgram {pp} (passes : Once.OneSetup.Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses) {tag sealed commitments bytes shared} {links : Option (ByteArray × ByteArray)} {asked veiled answer}
    (answers : OnRequests.Answer pp.files tag sealed commitments bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer) {places} (placed : pp.files.readPlaces bytes = some places)
    {i : ℕ} {scoreClass : Fin 42} {words reply file bits opening} (asks : asked[i]? = some ⟨(scoreClass.1 :: words, reply, file), bits, opening⟩) (wellFormed : pp.files.WellFormed (scoreClass :: words) reply) (listed : pp.files.allows (scoreClass :: words)) :
    let (model, safeguard, link) := cutAtHeads pp.files commitments.1 commitments.2 shared links
    (Once.OneSetup.underSeals passes rule model.1 safeguard.1 ((tag, L sealed), (places, scoreClass), (model.2, safeguard.2), some ⟨words, reply, some bits⟩, .inr (link, { proofOfFiles shared file with evidence := [L opening] }))).run blake2b =
      PMF.pure (answer.1.getD i false) := by
  unfold OnRequests.Answer at answers; rw [placed] at answers
  refine (Once.run_underSeals (modes := pp.files.tagged) (place := id) (key := pp.key) rfl blake2b tag _ (places, scoreClass) ..).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (Once.Proof.accepts_iff.trans ?_))))
  rw [show answer = _ from answers, List.getD_eq_getElem?_getD, List.getElem?_map, asks]; exact Once.Proof.verified wellFormed listed
attribute [local irreducible] blake2b verifies in
/-- The same on the files of the key's room. -/
theorem Once.Rooms.underSeals_isTheProgram {pp} (passes : Once.Rooms.Passes pp) (rule : passes.toPasses.Rule) (room : pp.Room) {tag sealed commitments bytes shared} {links : Option (ByteArray × ByteArray)} {asked veiled answer}
    (answers : OnRequests.Answer (pp.room room) tag sealed commitments bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer) {places} (placed : (pp.room room).readPlaces bytes = some places)
    {i : ℕ} {scoreClass : Fin 42} {words reply file bits opening} (asks : asked[i]? = some ⟨(scoreClass.1 :: words, reply, file), bits, opening⟩) (wellFormed : (pp.room room).WellFormed (scoreClass :: words) reply) (listed : (pp.room room).allows (scoreClass :: words)) :
    let (model, safeguard, link) := cutAtHeads (pp.room room) commitments.1 commitments.2 shared links
    (Once.Rooms.underSeals passes rule model.1 safeguard.1 ((tag, L sealed), (⟨room, places⟩, scoreClass), (model.2, safeguard.2), some ⟨words, reply, some bits⟩, .inr (link, { proofOfFiles shared file with evidence := [L opening] }))).run blake2b =
      PMF.pure (answer.1.getD i false) := by
  unfold OnRequests.Answer at answers; rw [placed] at answers
  refine (Once.run_underSeals (modes := Indexed.Rooms.modes passes.rooms) (place := Indexed.Rooms.place _) (key := pp.key) rfl blake2b tag _ (⟨room, places⟩, scoreClass) ..).trans
    (congrArg PMF.pure (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ((Once.Rooms.Proof.joined_iff passes room ..).trans ?_))))
  rw [show answer = _ from answers, List.getD_eq_getElem?_getD, List.getElem?_map, asks]; exact Once.Proof.verified wellFormed listed
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll verifyHeld blake Entry.noteOf blake2b in
/-- **klv pair plays the game on digests**, behind keep, seal and hold on the files of the room that ran, with split and join or without. -/
theorem Joined.pair_playsOnRequests {copies : ℕ} {order} {pp : OwnCounts.PublicParameters} (passes : InOrder.OwnCounts.Passes copies order pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (asked : (pp.kit kit).Mode) (bit : Bool)
    {build keptFile sealed out file givenAtHold logAtHold oneTime links heads held} : let room := (if bit then order pp kit asked else asked).1; let told := c.2 (pp.guardOf kit); let J := passes.once.beside
    ((passes.once.each kit).rooms.setup room).KeptAs build keptFile → Entry.sealingAll build (blake false keptFile) keptFile sealed = some out →
    heads ∈ Entry.holding givenAtHold logAtHold c.1 told oneTime links build (blake false file) file → Reached build file heads (c.1, told) out held →
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch (bytes : Option ByteArray) requests veiled,
      ∀ x, (x, true) ∈ List.zip requests (verifyHeld log (Entry.held given c.1 told build (blake false held) held) batch bytes requests veiled).1 → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace,
        (((pp.kit kit).room room).allows x.client.1 ∧ ∃ weights ∈ Sets.extractor J.sets c.1 trace, ∃ safeguard ∈ (J.sets kit).safeguardExtractor told trace, let files := (J.sets kit).setup asked.1; let own := Final.Rooms.Weights.at (weights.1 kit) asked.1
          files.ValidOutput own x.client.1 x.client.2.1 ∧ files.IsVerdict own (Final.Rooms.Safeguard.at safeguard asked.1) x.client.1 x.client.2.1 x.bits) ∨
        Beside.WrongRequest J (endRule.on blake2b) c trace ⟨kit, .inr (x.request, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told x.client.2.2, Links.files links), L x.opening)⟩ := by
  intro room told J keeps seals holds road
  obtain ⟨-, tag, named, k⟩ := OnRequests.joined_isTheVerifier (commitments := (c.1, told)) holds _ keeps sealed out seals held road
  refine ⟨tag, named, fun given log batch bytes requests veiled x yes => ?_⟩
  have k := (k given log batch bytes veiled).1 requests
  have no (e : verifyHeld log (Entry.held given c.1 told build (blake false held) held) batch bytes requests veiled = noToAll requests veiled) : False := by rw [e] at yes; exact absurd (Final.Proof.zipped (f := fun _ => false) yes) nofun
  split at k; swap; · exact (no k).elim
  unfold OnRequests.Answer at k; split at k; swap; · exact (no k).elim
  rename_i places read; rw [show verifyHeld _ _ _ _ _ _ = _ from k] at yes; replace yes := Final.Proof.zipped yes
  refine ⟨places, read, fun trace => (em _).imp ?_ fun wrong => ⟨?_, wrong⟩⟩
  · rintro ⟨w, u, g, v, a, valid, verdict⟩; refine ⟨a, w, u, g, v, ?_⟩
    cases bit; · exact ⟨valid, verdict⟩
    have k := Final.Rooms.sameTerms_sameClaims (rooms := J.sets kit) (i := room) (j := asked.1) ((passes.ordered kit).terms asked)
    exact ⟨(k ..).1 valid, (k ..).2 _ _ verdict⟩
  have e := Final.Rooms.OnRequests.verify_eq_room (J.sets kit) (passes.once.formed.2.1 kit) (c.1, told) x.request ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told x.client.2.2, Links.files links) (L x.opening)
  exact (Outer.verifier_iff ..).1 ((evaluate_underRule ..).symm.trans ((congrArg (·.evaluate blake2b) e).trans yes))
end KL.Keyed
