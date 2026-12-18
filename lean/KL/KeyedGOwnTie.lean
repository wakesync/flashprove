-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnTie.lean: the programs klv pair and klv commit, on one kit's files, play the game on digests. -/
import KL.KeyedGOwnGame
import KL.KeyedOnceKitsTie
import KL.FinalOnceCommit
noncomputable section
namespace KL.Keyed.Own
open KL.Klv KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Proof.Sound
open Quick.Run (L)
open SeveralKits (PublicParameters)
open scoped ENNReal Classical
attribute [local irreducible] blake2b
namespace Proof
theorem atFiles [reads : SlotsRead] {files : PublicFiles} {tag sealed c c' bytes shared links} {clients : List Client} {evidence answer} (k : Final.Once.Answer files tag sealed c c' bytes shared links clients evidence answer)
    {i : ℕ} {client} (asks : clients[i]? = some client) (yes : answer.1.getD i false = true) : ∃ places ∈ files.readPlaces bytes, let h := endRule.on blake2b
      let π file : files.outer.Proof := ((places, tag), L sealed, file, links.files); let own := shared.files c' client.2.2
      Check.at h (files.outer.check false c client.1 client.2.1 (π own)) = some () ∧
      ∀ slot, ∀ bits ∈ answer.2.bind (·.lookup slot), (Check.at h (files.outer.readSome (c, c') (π { own with client := [] }) (evidence.map L))).bind (·.lookup slot) = some bits := by
  unfold Final.Once.Answer at k
  revert k; rcases files.readPlaces bytes with _ | places
  · rintro rfl; simp [Entry.no, List.getD_eq_getElem?_getD] at yes
  intro k
  refine ⟨places, rfl, ?_, fun slot bits m => ?_⟩
  · rw [k.1, List.getD_eq_getElem?_getD, List.getElem?_map, asks, Option.map_some, Option.getD_some] at yes
    exact isSome_unit.1 ((Once.Proof.verifier_eq ..).symm.trans yes)
  let π : files.outer.Proof := ((places, tag), L sealed, { shared.files c' client.2.2 with client := [] }, links.files)
  have w := congrFun k.2 slot; have r := Final.Once.Proof.read_at files.outer blake2b (c, c') π (evidence.map L)
  rw [show _ = some bits from m] at w
  generalize reads.all = every at w; cases every
  · rw [cond_false] at w; unfold Final.Once.bitsReadOfSome PublicFiles.onceBitCheckSome at w
    exact Option.bind_eq_some_iff.2 (Keyed.Top.Proof.reads.1 ((congrFun r.2 _).symm.trans w.symm))
  rw [cond_true] at w; unfold onceBitsRead PublicFiles.onceBitCheck at w
  obtain ⟨v, a, b⟩ := Keyed.Top.Proof.reads.1 ((congrFun r.1 _).symm.trans w.symm)
  exact Option.bind_eq_some_iff.2 ⟨v, Outer.some_of_all a, b⟩
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (formed : rooms.FormedOnce)
include formed
/-- The program's yes and bits at a room, in the checks of the rooms. -/
theorem atRoom [reads : SlotsRead] {room tag sealed c c' bytes shared links} {clients : List Client} {evidence answer} (k : Final.Once.Answer (rooms.setup room) tag sealed c c' bytes shared links clients evidence answer)
    {i : ℕ} {client} (asks : clients[i]? = some client) (yes : answer.1.getD i false = true) : ∃ places ∈ (rooms.setup room).readPlaces bytes, let h := endRule.on blake2b
      let π file : rooms.outer.Proof := ((⟨room, places⟩, tag), L sealed, file, links.files); let files := shared.files c' client.2.2
      Check.at h (rooms.outer.check false c client.1 client.2.1 (π files)) = some () ∧
      ∀ slot, ∀ bits ∈ answer.2.bind (·.lookup slot), (Check.at h (rooms.outer.readSome (c, c') (π { files with client := [] }) (evidence.map L))).bind (·.lookup slot) = some bits := by
  obtain ⟨places, read, checked, bits⟩ := atFiles k asks yes
  have e cs file := Final.Rooms.Once.Proof.batch_eq rooms formed cs ((⟨room, places⟩, tag), L sealed, file, links.files)
  exact ⟨places, read, (congrArg (fun x => Check.at _ (x >>= _)) (e ..)).trans checked, fun slot v m => (congrArg (fun x => (Check.at _ (x >>= _)).bind _) (e ..)).trans (bits slot v m)⟩
/-- What klv commit checks at a room, in the terms of room 0. -/
theorem committed {room} {sealed : ByteArray} {guard c file} (yes : let setup := rooms.setup room; ∀ places, let Y := setup.outer; let K := Y.once places (L sealed); let h := endRule.on blake2b; let _ := setup.tagged.names
      setup.FormedOnce ∧ Check.at h (Y.take places (L sealed)) = some () ∧
      (Check.at h (bif guard then Paths.Once.lone K.2 setup.safeguardPart setup.tagged.randomString c (L file) else Paths.Once.lone K.1 setup.tagged.model setup.tagged.randomString c (L file))).isSome) :
    let first := rooms.setup 0; let once := Once.Proof.unpack first.kernel (rooms.setup room).kernel.ownLength (L sealed); let h := endRule.on blake2b
    let M := Indexed.Rooms.modes rooms; let K := rooms.outer.keys once; let _ := M.names
    Check.at h (takeBoth (first.kernel.takeOnce first.onceFrame) once) = some () ∧
    Check.at h (bif guard then Paths.Once.perhaps K.2 first.safeguardPart M.randomString c (some (L file)) else Paths.Once.perhaps K.1 M.model M.randomString c (some (L file))) = some () := by
  intro first once h M K _
  obtain ⟨-, took, passes⟩ := yes (Final.Proof.facts (rooms.setup room)).2.1.some
  let A := rooms.setup room
  have e := Guarded.packed_same (Final.Proof.checked (rooms.accepted 0)).1 (Final.Proof.checked (rooms.accepted room)).1 (formed.2 0).1.2.1 (formed.2 room).1.2.1 (Final.Rooms.Once.Proof.shared rooms 0 room) A.kernel.ownLength first.onceFrame
  have key : K = A.kernel.onceAtPacked A.kernel.ownLength (L sealed) := congrFun e.1 _
  refine ⟨(Once.Proof.unpacks ..).2 ((congrArg (Check.at h) ((congrFun e.2 _).trans (by rw [← (formed.2 room).2]; rfl))).trans took), ?_⟩
  have same := Final.Rooms.Proof.once rooms (fun O => (bif guard then Paths.Once.lone K.2 (O.guard.dress O.laid').salted O.pieces c (L file) else Paths.Once.lone K.1 (O.model.dress O.laid).salted O.pieces c (L file) : Check _)) room
  replace passes : (Check.at h (bif guard then Paths.Once.lone K.2 first.safeguardPart M.randomString c (L file) else Paths.Once.lone K.1 M.model M.randomString c (L file))).isSome := by
    refine (congrArg (fun x => (Check.at h x).isSome) same).symm.trans ?_
    rw [key]; exact passes
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 passes
  cases guard <;> exact (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, a, rfl⟩)
end
end Proof
variable [Lifetime] {copies : ℕ} {pp : PublicParameters}
namespace Proof
theorem soundOnDigests (passes : Once.Kits.Passes copies pp) : let J := passes.beside
    OnDigests (Once.both (Beside.index J (Beside.roomOf (J := J) pp.key)) (Beside.outers J).make) (Beside.WrongOnDigests J) indexedError :=
  Beside.onDigests passes.rooms passes.formed _ passes.few.1 passes.oneFrame passes.kept
theorem oneExtraction (passes : Once.Kits.Passes copies pp) (log : QueryLog) (c : Commitment) (kit : pp.Kit) : let sets := passes.beside.sets
    (sets kit).extractor c log = (Sets.extractor sets c log).map (·.1 kit) ∧
    ∀ other, pp.guardOf other = pp.guardOf kit → ((sets other).safeguardExtractor c log).map (·.1) = ((sets kit).safeguardExtractor c log).map (·.1) :=
  ⟨(Sets.kitsShare passes.oneFrame kit).1 c log, fun _ => Beside.oneVector passes.common c log⟩
theorem yes_isInTheGame [SlotsRead] (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {tag sealed bytes shared links} {clients : List Client} {evidence answer}
    (answers : Final.Once.Answer ((pp.kit kit).room room) tag sealed c.1 (c.2 (pp.guardOf kit)) bytes shared links clients evidence answer) {i : ℕ} {client} (asks : clients[i]? = some client) (yes : answer.1.getD i false = true) :
    ∃ places ∈ ((pp.kit kit).room room).readPlaces bytes, ∀ log, RightOnDigests passes c log kit room client answer ∨ Beside.WrongOnDigests passes.beside (endRule.on blake2b) c log
      ⟨kit, .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, shared.files (c.2 (pp.guardOf kit)) client.2.2, links.files), evidence.map L)⟩ := by
  obtain ⟨places, read, checked, bits⟩ := atRoom (rooms := passes.beside.sets kit) (passes.formed.2.1 kit) (room := room) answers asks yes
  refine ⟨places, read, fun log => (em _).imp_right fun wrong => ⟨⟨rfl, checked⟩, fun ⟨_, m, g, m', valid, verdict⟩ => ?_⟩⟩
  obtain ⟨w, found, rfl⟩ := Option.map_eq_some_iff.1 m
  exact wrong ⟨w, found, g, m', valid, fun v shown => verdict v (bits _ v shown)⟩
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll onSealedHeld blake Entry.noteOf Final.Once.Answer in
theorem pair_isInTheGame [SlotsRead] (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out file givenAtHold logAtHold oneTime links heads held}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    heads ∈ Entry.holding givenAtHold logAtHold c.1 told oneTime links build (blake false file) file → Reached build file heads (c.1, told) out held →
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch (bytes : Option ByteArray) (clients : List Client) evidence, let answer := onSealedHeld log (Entry.held given c.1 told build (blake false held) held) batch bytes clients evidence
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes c trace kit room client answer ∨
        Beside.WrongOnDigests passes.beside (endRule.on blake2b) c trace ⟨kit, .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told client.2.2, Links.files links), evidence.map L)⟩ := by
  intro told holds road
  obtain ⟨-, tag, named, k⟩ := Final.Once.joined_playsTheGames (commitments := (c.1, told)) holds _ keeps sealed out seals held road
  refine ⟨tag, named, fun given log batch bytes clients evidence => ?_⟩
  intro answer i client asks yes
  have k := k given log batch bytes evidence clients
  split at k; · exact yes_isInTheGame passes c kit room k asks yes
  rw [show answer = _ from k] at yes
  simp [Entry.no, List.getD_eq_getElem?_getD] at yes
attribute [local irreducible] Entry.keep Entry.opening Entry.sealingAll onSealed blake Entry.noteOf Final.Once.Answer in
theorem pairOnSealed_isInTheGame [SlotsRead] (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log oneTime links batch (bytes : Option ByteArray) (clients : List Client) evidence,
      let answer := onSealed log (Entry.opening given log c.1 told oneTime links build (blake false out) out) batch bytes clients evidence
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes c trace kit room client answer ∨
        Beside.WrongOnDigests passes.beside (endRule.on blake2b) c trace ⟨kit, .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told client.2.2, Links.files links), evidence.map L)⟩ := by
  intro told
  obtain ⟨_, _, _, _, r, k⟩ := keeps
  obtain ⟨_, r', e, -, tag, named, y⟩ := Final.Once.sealedAndHeld_eq_verifier k seals; obtain rfl := Final.Proof.sameSetup r r' e
  refine ⟨tag, named, fun given log oneTime links batch bytes clients evidence => ?_⟩
  intro answer i client asks yes
  have k := (y log c.1 told oneTime links).1 given batch bytes clients evidence
  split at k; · exact yes_isInTheGame passes c kit room k asks yes
  rw [show answer = _ from k] at yes
  simp [Entry.no, List.getD_eq_getElem?_getD] at yes
attribute [local irreducible] Entry.committing Entry.committingBase Entry.split Entry.sealingAll blake Entry.noteOf in
theorem commit_isInTheGame (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else c.1
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part own d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, own) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest own digest' otherPart file) → ∀ trace, let sets := passes.beside.sets
      let once := Once.Proof.unpack ((pp.kit kit).room 0).kernel ((pp.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((sets kit).safeguardExtractor told trace).isSome else (Sets.extractor sets told trace).isSome) = true ∨ Beside.WrongOnDigests passes.beside (endRule.on blake2b) c trace ⟨kit, .inl (once, guard, L file)⟩ := by
  intro told yes trace
  have k := committed (rooms := passes.beside.sets kit) (room := room) (passes.formed.2.1 kit) fun places => yes.elim (fun ⟨_, yes⟩ => Final.Once.commit_atTheProgram keeps seals yes places)
    fun ⟨_, _, _, _, _, _, _, _, _, a, b, apart, yes⟩ => (Final.Once.commitOnABase_atTheProgram keeps seals a b apart yes places).2
  refine (em _).imp_right fun no => ?_
  cases guard
  · exact ⟨k, Option.map_eq_none_iff.2 (Option.not_isSome_iff_eq_none.1 no)⟩
  · exact ⟨k, Option.not_isSome_iff_eq_none.1 no⟩
end Proof
end KL.Keyed.Own
