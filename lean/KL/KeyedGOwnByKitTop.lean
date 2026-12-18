-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnByKitTop.lean: keys that share a commitment, for a verifier that reads the files of its own kit alone, where each kit has its own N and links. Steps and scheme: KL/KeyedGOwnSteps, KL/KeyedGOwnByKit.
No other kit's one-time file, link or proof is read. The indexer's check still asks all kits' public files and plans; a verifier of one kit runs it on all or trusts who did.
The limits at the heads of KL/KeyedGOwnTop, KL/KeyedGByKey and KL/KeyedGCountTop hold, but for those on equal links, on links of all kits, and on step 5 reading all kits' files. Further:
- This is the form with links by key, beside KL/KeyedNotion's; with one kit it is the notion's. A link renews the kit of its key. One count of turns spans all kits; the service counts by shares, site by site.
- All kits begin together, and no first room is tried: neither long bf16 as it is served nor kits beside it are covered. No run shows kits with different links passing. -/
import KL.KeyedGOwnByKitProof
import KL.KeyedGOwnByKitMet
import KL.KeyedGOwnTie
import KL.KeyedGOwnBinds
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Top (cutAtHeads proofOfFiles CutAtHeads)
open Keyed.Kits.Outers.Own (only modelOf safeguardOf)
open Quick.Run (L)
open CommitAndProve.Preprocessing (NamedByKey)
open scoped ENNReal Classical
attribute [local irreducible] blake2b
theorem Beside.ownByKit_atKey [Lifetime] {J : Final.Beside} {Key : Type} (key : Key → (seals J).Place × ℕ) (rule : Rule J) (formed : J.FormedOnce) :
    let A := Kits.Outers.Own.ByKit.linked (outers J) rule.onceProvider key (index J (roomOf key)); let h := endRule.on blake2b; let once kit := ((J.sets kit).setup 0).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name c c' (files : Bytes × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) request proof,
      let kit := (key name).1.1; let setup := (J.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      let model := modelOf (K := tagged J) kit c files.1; let safeguard := safeguardOf (K := tagged J) kit c' files.2
      (A.acceptsAll keys c c' (name, (only (K := tagged J) kit files.1, only (K := tagged J) kit files.2), some request, .inr (link, files, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads ((J.sets kit).setup 0) model safeguard link ∧ Once.OnceAccepts setup (key name).1.2.2 made.tag ((J.sets kit).outer.pack (key name).1.2 made.sealed (once kit)) (key name).2 model safeguard link request proof)) := by
  intro A h once
  let Y := outers J; let I := index J (roomOf key); let P := rule.onceProvider
  have runs := Kits.Outers.Own.ByKit.index_run (Y := Y) (provider := P) (key := key) (index := I) blake2b
  rw [Once.Proof.both_eq, Kits.Outers.Proof.make_eq] at runs
  refine ⟨Kits.Outers.Own.ByKit.allKeys Y P key I (I.evaluate h, once), runs, fun name c c' files link request proof => ?_⟩
  have taken := (index_honest (fun kit => (formed kit).1) (roomOf key) h name (key name).1.2.2).taken
  intro kit setup made model safeguard
  rw [← show I.evaluate h name = made from at_index (roomOf key) h name]
  exact Kits.Outers.Own.ByKit.run_only (Y := Y) (provider := P) (key := key) (index := I) (fun _ => rfl) blake2b (I.evaluate h) once name c c' request link files proof _ taken
    (oncePacks h _ (_, _) _ _ taken (onceHonest formed h _).2) (Once.Kits.Proof.joined_iff (formed _))
namespace Own.ByKit
open OwnCounts (PublicParameters)
theorem Proof.anyBelow {K : Kits} {Y : K.Outers} {Key} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner count) :
    let of P := Keyed.Kits.Outers.Own.simulatorByKit Y P key index (Y.namedByKit P key index model safeguards inner count).simulator; let S := of one; let S' := of other
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
variable [Lifetime] {copies : ℕ} {pp : PublicParameters}

/-! ## The game on digests -/

/-- **The games on digests** of Own.soundOnDigests and Own.bindsOnDigests, at these kits. -/
theorem soundOnDigests (passes : pp.Passes copies) : let J := passes.beside; let indexers := Once.both (Beside.index J (Beside.roomOf (J := J) pp.key)) (Beside.outers J).make
    OnDigests indexers (Beside.WrongOnDigests J) indexedError ∧ OnDigests indexers (Beside.OpensOtherModel J) indexedError ∧ OnDigests indexers (Beside.OpensOtherSafeguard J) indexedError :=
  ⟨Beside.onDigests passes.rooms passes.formed _ passes.few.1 passes.oneFrame passes.kept, Beside.bindsOnDigests passes.rooms passes.formed _ passes.few.1 passes.oneFrame⟩
/-- **What the kits extract is one.** Each kit's own extractor finds its reading of the one vector of weights, and kits on one master find one vector, or none does. -/
theorem oneExtraction (passes : pp.Passes copies) (log : QueryLog) (c : Commitment) (kit : pp.Kit) : let sets := passes.beside.sets
    (sets kit).extractor c log = (Sets.extractor sets c log).map (·.1 kit) ∧
    ∀ other, pp.guardOf other = pp.guardOf kit → ((sets other).safeguardExtractor c log).map (·.1) = ((sets kit).safeguardExtractor c log).map (·.1) :=
  ⟨(Sets.kitsShare passes.oneFrame kit).1 c log, fun _ => Beside.oneVector passes.common c log⟩
/-- **The program plays this game.** If its answer at a room is yes for a client, on any seals, places and links and in either mode of the bit check, then its files win the game at BLAKE2b, or request and printed bits are right. No other kit's one-time file, link or proof is read; the indexer's check asks all kits' public files and plans. -/
theorem yes_isInTheGame [SlotsRead] (passes : pp.Passes copies) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {tag sealed bytes shared links} {clients : List Client} {evidence answer}
    (answers : Final.Once.Answer ((pp.kit kit).room room) tag sealed c.1 (c.2 (pp.guardOf kit)) bytes shared links clients evidence answer) {i : ℕ} {client} (asks : clients[i]? = some client) (yes : answer.1.getD i false = true) :
    ∃ places ∈ ((pp.kit kit).room room).readPlaces bytes, ∀ log, RightOnDigests passes.beside c log kit room client answer ∨ Beside.WrongOnDigests passes.beside (endRule.on blake2b) c log
      ⟨kit, .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, shared.files (c.2 (pp.guardOf kit)) client.2.2, links.files), evidence.map L)⟩ := by
  obtain ⟨places, read, checked, bits⟩ := Own.Proof.atRoom (rooms := passes.beside.sets kit) (passes.formed.2.1 kit) (room := room) answers asks yes
  refine ⟨places, read, fun log => (em _).imp_right fun wrong => ⟨⟨rfl, checked⟩, fun ⟨_, m, g, m', valid, verdict⟩ => ?_⟩⟩
  obtain ⟨w, found, rfl⟩ := Option.map_eq_some_iff.1 m
  exact wrong ⟨w, found, g, m', valid, fun v shown => verdict v (bits _ v shown)⟩
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll onSealedHeld blake Entry.noteOf Final.Once.Answer in
/-- **So does klv pair** behind keep, seal and hold on that kit's files, with split and join or without; with join, short of two bases under one note. -/
theorem pair_isInTheGame [SlotsRead] (passes : pp.Passes copies) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out file givenAtHold logAtHold oneTime links heads held}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    heads ∈ Entry.holding givenAtHold logAtHold c.1 told oneTime links build (blake false file) file → Reached build file heads (c.1, told) out held →
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch (bytes : Option ByteArray) (clients : List Client) evidence, let answer := onSealedHeld log (Entry.held given c.1 told build (blake false held) held) batch bytes clients evidence
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes.beside c trace kit room client answer ∨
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
/-- The same on the sealed file, without hold. -/
theorem pairOnSealed_isInTheGame [SlotsRead] (passes : pp.Passes copies) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log oneTime links batch (bytes : Option ByteArray) (clients : List Client) evidence,
      let answer := onSealed log (Entry.opening given log c.1 told oneTime links build (blake false out) out) batch bytes clients evidence
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes.beside c trace kit room client answer ∨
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
/-- **And klv commit**, behind keep and seal on a room of that kit, on the sealed file or on a base beside the room's own part (two bases must not have one digest): after its yes the secret is extracted from the digest, or its file wins the game at BLAKE2b. -/
theorem commit_isInTheGame (passes : pp.Passes copies) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else c.1
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part own d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, own) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest own digest' otherPart file) → ∀ trace, let sets := passes.beside.sets
      let once := Once.Proof.unpack ((pp.kit kit).room 0).kernel ((pp.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((sets kit).safeguardExtractor told trace).isSome else (Sets.extractor sets told trace).isSome) = true ∨ Beside.WrongOnDigests passes.beside (endRule.on blake2b) c trace ⟨kit, .inl (once, guard, L file)⟩ := by
  intro told yes trace
  have k := Own.Proof.committed (rooms := passes.beside.sets kit) (room := room) (passes.formed.2.1 kit) fun places => yes.elim (fun ⟨_, yes⟩ => Final.Once.commit_atTheProgram keeps seals yes places)
    fun ⟨_, _, _, _, _, _, _, _, _, a, b, apart, yes⟩ => (Final.Once.commitOnABase_atTheProgram keeps seals a b apart yes places).2
  refine (em _).imp_right fun no => ?_
  cases guard
  · exact ⟨k, Option.map_eq_none_iff.2 (Option.not_isSome_iff_eq_none.1 no)⟩
  · exact ⟨k, Option.not_isSome_iff_eq_none.1 no⟩

/-! ## The single theorem -/

theorem Proof.secure (passes : pp.Passes copies) (rule : Beside.Rule passes.beside) : (keyed passes rule).Secure pp.relation pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0
    (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have below := OwnCounts.secure passes rule
  rw [OwnCounts.Proof.relation_eq passes.toAreKits] at below ⊢
  let J := passes.beside
  have game := Beside.onDigests passes.rooms passes.formed (Beside.roomOf (J := J) pp.key) passes.few.1 passes.oneFrame passes.kept
  rw [← (Beside.Proof.indexingOnce passes.rooms passes.formed (Beside.roomOf (J := J) pp.key)).1.2] at game
  exact Kits.Outers.Own.ByKit.secure (Y := Beside.outers J) (Beside.joinsAlone passes.common) (Beside.onceHonest passes.formed.2.1) game (fun _ => rfl) (Holds := Beside.Valid J) (Tells := Beside.IsVerdict J) (Admits := Beside.Admits J)
    (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) (fun h name => (Beside.index_honest (Beside.formedOnce passes.formed).2 (Beside.roomOf (J := J) pp.key) h name (pp.key name).1.2.2).taken) J.keeps Beside.someSafeguards_ofAll below
/-- **The verifier.** With BLAKE2b for the oracle, given the files of the key's kit alone, steps 5 and 7 say yes just if these are long enough to be cut at their heads and OnceAccepts holds at the key's room under the indexer's seals. -/
theorem acceptsAll_eq_onceVerifier (passes : pp.Passes copies) (rule : OwnCounts.Rule copies) : let own := keyed passes (rule pp passes); let A := own.linking.argument pp.kitOf
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, ∃ first, let files := (pp.kit kit).room room; let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ places (scoreClass : Fin 42) (c c' : List Commitment) (oneTime : Bytes × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) request proof, let zero := (pp.kit kit).room 0
      let model := cut (headLength zero.protocols.model) (c.headD default, oneTime.1); let safeguard := cut (headLength zero.safeguardPart) (c'.getD (pp.guardOf kit) default, oneTime.2)
      (A.acceptsAll keys c c' ((⟨kit, room, places⟩, scoreClass), (only (K := Beside.tagged passes.beside) kit oneTime.1, only (K := Beside.tagged passes.beside) kit oneTime.2), some request,
          .inr (link, oneTime, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads zero model safeguard link ∧ Once.OnceAccepts files places made.tag ((passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit)) scoreClass model safeguard link request proof)) := by
  intro own A once
  obtain ⟨keys, a, b⟩ := Beside.ownByKit_atKey (J := passes.beside) pp.key (rule pp passes) (Beside.formedOnce passes.formed).1
  exact ⟨dif_pos passes, keys, a, fun kit room => ⟨(Final.Proof.facts ((passes.each kit).rooms.setup room)).2.1.some, fun places scoreClass c c' oneTime link request proof =>
    (b (⟨kit, room, places⟩, scoreClass) c c' oneTime link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 .rfl))⟩⟩
/-- **The program.** On the indexer's seals for the key's room, with both links or none, steps 5 and 7 say what klv pair says to a well-formed request; with bits, in its mode that opens some slots. No other kit's one-time file, link or proof is read; the indexer's check asks all kits' public files and plans. No program shows that a seal is the indexer's. -/
theorem acceptsAll_eq_program [reads : SlotsRead] (passes : pp.Passes copies) (rule : OwnCounts.Rule copies) : let A := (keyed passes (rule pp passes)).linking.argument pp.kitOf
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, let files := (pp.kit kit).room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ (c c' : List Commitment) bytes shared (links : Option (ByteArray × ByteArray)) (clients : List Client) evidence answer,
      Final.Once.Answer files tag sealed (c.headD default) (c'.getD (pp.guardOf kit) default) bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer → ∀ places ∈ files.readPlaces bytes,
      L sealed = (passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit) →
      ∀ (client : ℕ) (scoreClass : Fin 42) words reply file, clients[client]? = some (scoreClass.1 :: words, reply, file) → files.WellFormed (scoreClass :: words) reply → ∀ bits : Option ℕ, (bits.isSome → reads.all = false) →
      let link := (cutAtHeads ((pp.kit kit).room 0) default default shared links).2.2
      (A.acceptsAll keys c c' ((⟨kit, room, places⟩, scoreClass), (only (K := Beside.tagged passes.beside) kit (L shared.weights), only (K := Beside.tagged passes.beside) kit (L shared.guardWeights)), some ⟨words, reply, bits⟩,
          .inr (link, (L shared.weights, L shared.guardWeights), { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b =
        PMF.pure (decide (answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) := by
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier passes rule
  refine ⟨keys, a, fun kit room => (b kit room).imp fun first b sealed tag named c c' bytes shared links clients evidence answer k places read packed i scoreClass words reply file client fit bits some' => ?_⟩
  intro link
  refine (b places scoreClass c c' (L shared.weights, L shared.guardWeights) link ⟨words, reply, bits⟩ { proofOfFiles shared file with evidence := evidence.map L }).trans (congrArg PMF.pure (decide_eq_decide.2 ?_))
  let files := (pp.kit kit).room room
  have taken : files.sealing.Honest (endRule.on blake2b) ((files.sealing.make first).evaluate _) places := Guarded.Formed.honest (passes.formed.1 kit room).1 ..
  have own := (congrArg (List.take files.kernel.ownLength) (packed.trans (List.append_assoc ..))).trans (List.take_left' (Guarded.unseals_length taken.taken))
  let zero := (pp.kit kit).room 0
  have cuts : (cut (headLength zero.protocols.model) (c.headD default, L shared.weights), cut (headLength zero.safeguardPart) (c'.getD (pp.guardOf kit) default, L shared.guardWeights), link) =
    cutAtHeads zero (c.headD default) (c'.getD (pp.guardOf kit) default) shared links := rfl
  exact (and_iff_right_of_imp (Once.Kits.Proof.cut_ofAccepts (rooms := (passes.each kit).rooms) (room := room) (passes.formed.2.1 kit) cuts)).trans
    (Once.Kits.Proof.answered k read client fit some' cuts (Indexed.Proof.tagged taken.taken (own ▸ named)).symm packed.symm)
/-- **What its extractor finds.** The weights of the game on digests; a safeguard that a kit finds is the kit's part of the extracted ones; and if nothing is found on any master, nothing is extracted. -/
theorem extractor_readsTheDigests (passes : pp.Passes copies) (rule : Beside.Rule passes.beside) (keys : (keyed passes rule).argument.Keys) (c : List Commitment) (log : QueryLog) :
    let E := (keyed passes rule).extractor; let sets := passes.beside.sets; let found kit := (sets kit).safeguardExtractor (c.getD (pp.guardOf kit) default) log
    E.model keys.1.1 c log = Sets.extractor sets (c.headD default) log ∧ (∀ kit, ∀ own ∈ found kit, ∃ all ∈ E.safeguards keys.1.2 c log, all.1 kit = own) ∧ ((∀ kit, found kit = none) → E.safeguards keys.1.2 c log = none) :=
  ⟨rfl, fun kit => (Beside.joinsAlone passes.common).safeguard kit (Keyed.Kits.Outers.Own.masterDigest (K := Beside.tagged passes.beside) c) log, fun no => dif_neg fun ⟨_, ⟨kit, y⟩, _⟩ => Option.isSome_iff_ne_none.1 y (no kit)⟩
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator (passes : pp.Passes copies) (rule other : Beside.Rule passes.beside) : let S := (keyed passes rule).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Proof.anyBelow (Y := Beside.outers passes.beside) pp.key rule.onceProvider other.onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns

/-! ## The indexer's check, from the programs -/

/-- **Not empty.** Rules exist. Behind klv's keep with the tie, its seal and klr room on each room, and klr beside on all with each kit's links, the files are read as setups, and short of a collision among the named bytes the check passes within the printed numbers.
Left as premises, all on klr's lines or on counts: no statement fixes a part of the weights (Own.noFixedParts_ofTheTie), or all fix the same and have one ending (klr copy tests it: fixesAlike_ofCopy); up to 32 rooms; up to 16 masters, on which kits stand alone (safeguards=own) or share only with one frame (mastersByFrames).
Then weights and safeguards exist. In each room that isn't first some places take every well-formed request; each class has a right request with bits, and class 0 a wrong well-formed one without. -/
theorem passes_ofPrograms : Nonempty (OwnCounts.Rule copies) ∧ ∀ {last : ℕ} {size : Fin (last + 1) → ℕ} (given : ∀ kit, Fin (size kit + 1) → Given) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit room, (given kit room).Yes (spec kit) (parameters kit)) → ∀ {own} {links : Fin (last + 1) → ℕ}, besideSaysYes own (List.ofFn fun kit => List.ofFn fun room => (given kit room).line) (List.ofFn links) →
    ∃ setup : ∀ kit, Fin (size kit + 1) → Setup, (∀ kit room, let x := given kit room
      (setup kit room).Read x.pin x.texts (some x.statement) x.tokens ∧ (setup kit room).Beside x.certificates x.oneTimeNames x.batchNames ∧ (setup kit room).KeptAs x.build x.kept) ∧ let head kit := (given kit 0).line
    (Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ (given kit room).hashed (setup kit room)} →
    ((∀ kit, (head kit).copy.2.2.idle) ∨ ∀ kit, (head kit).copy.2 = (head 0).copy.2) → ∑ kit, (size kit + 1) ≤ 32 →
    ∀ guards ≤ 16, ∀ (guardOf : Fin (last + 1) → Fin guards) keeper, (∀ master, guardOf (keeper master) = master) → (own → guardOf.Injective) → (∀ i j, guardOf i = guardOf j → (head i).shares (head j) true) →
    ∃ (kinds : Fin (last + 1) → ℕ → Bool) (checked : ∀ kit, Fin (size kit + 1) → Scrolls), (∀ kit room, (given kit room).plans.map Klp.Rooms.wide = some (checked kit room)) ∧ (∀ kit, 2 ^ 13 ≤ (head kit).serves ∧ 1 ≤ (head kit).links) ∧
      ∀ (requests : Fin (last + 1) → ℕ) turns, (∀ kit, 1 ≤ requests kit ∧ requests kit ≤ min (head kit).serves (2 ^ 15)) → 1 ≤ turns → turns ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, guards, fun kit => ⟨size kit, kinds kit, (given kit · |>.toPinned), (setup kit · |>.toFiles), (setup kit · |>.further), checked kit, (given kit · |>.first)⟩, guardOf, keeper⟩,
          List.ofFn spec, List.ofFn fun kit => ⟨parameters kit, requests kit, links kit⟩, turns⟩
        (∃ passes : pp.Passes (∑ kit, (links kit + 1)), ∀ kit room, (passes.each kit).rooms.setup room = setup kit room) ∧ (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬(given kit 0).first) ∧ ∀ kit i, ∃ places,
          (¬(given kit i).first → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬(given kit i).first → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request) :=
  Proof.passes_ofPrograms
end Own.ByKit
end KL.Keyed
