-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnTop.lean: keys that share a commitment, for a verifier that reads the files of its own kit (set of rooms) alone. Steps: KL/KeyedGOwnSteps. Scheme: KL/KeyedGOwnScheme.
No other kit's one-time file, link or proof is read. The indexer's check still asks all kits' public files and plans; a verifier of one kit runs it on all or trusts who did.
The limits at the heads of KL/KeyedTop, KL/KeyedTopKits and KL/KeyedOnceTopKits hold, but for those on heads in commitments and on other kits' files. Further limits:
- Kits, their number, and which of them share a master of safeguards are fixed before the hash function. Up to 32 rooms and 16 masters. All kits begin together, and a link renews all.
- A commitment is a list of digests, and the game fixes no head. A verifier needs the model's digest and that of its kit's master; that another verifier holds the same digests isn't checked by anyone.
- A yes speaks of the model and of the kit's own safeguard. On a master of which no kit's reading is extracted, the extractor of the single theorem puts any safeguard; the game on digests has no such filling.
So in the single theorem a commit proof for safeguards shows only that some master is extracted, and its soundness alone doesn't say that the key's safeguard was; the game on digests does.
- The single theorem's binding speaks of opening all masters together, and the model by kit 0's commitment scheme; bindsOnDigests speaks of each kit's.
- Step 7 reads no commit proof in the notion, so each proof brings both one-time files of its kit, and step 7 checks them again. klv hold does it once. No size or time is stated.
- With links every verifier key holds the commit keys of all kits, as the notion has it; only those of given files are read.
- The game on digests reads a verdict as the program does: all files of the bit check must pass, and the first for the slot counts.
- No program shows that a seal is the indexer's. For programs soundness is soundOnDigests with pair_isInTheGame; completeness and hiding aren't tied under other seals.
- klr beside doesn't compare what the statements fix of the weights, and doesn't count rooms or masters; its reading and sorting of files is outside the statement. frames=any isn't covered; unequal numbers of links: KL/KeyedGOwnByKitTop.
- No program compares that a room's line and kept file have one pin, statement and certificates, or that a kit's rooms were kept with one spec and par. Which kits share a master, safeguards=own and first=1 are the caller's word. -/
import KL.KeyedGOwnSecure
import KL.KeyedGOwnTie
import KL.KeyedGOwnBinds
noncomputable section
namespace KL.Keyed.Own
open KL.Klv KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Keyed.Top (cutAtHeads proofOfFiles CutAtHeads)
open Keyed.Kits.Outers.Own (only)
open Quick.Run (L)
open SeveralKits (PublicParameters)
open CommitAndProve.Preprocessing (Named)
open scoped ENNReal Classical
attribute [local irreducible] blake2b
theorem Proof.anyBelow {K : Kits} {Y : K.Outers} {Key} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner count) :
    let of P := Keyed.Kits.Outers.Own.simulator Y P key index (Y.named P key index model safeguards inner count).simulator; let S := of one; let S' := of other
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
variable [Lifetime] {copies : ℕ} {pp : PublicParameters}

/-! ## The game on digests -/

/-- **The game on digests, for kits.** After the indexers the cheater names the model's digest and those of the masters of safeguards. It then brings a kit and that kit's files, with heads, tags, seals and links.
If a one-time file passes, its secret is extracted; if a proof passes, output and read verdict are right in the proof's room. The error is that of one kit. -/
theorem soundOnDigests (passes : Once.Kits.Passes copies pp) : let J := passes.beside
    OnDigests (Once.both (Beside.index J (Beside.roomOf (J := J) pp.key)) (Beside.outers J).make) (Beside.WrongOnDigests J) indexedError :=
  Proof.soundOnDigests passes
/-- **Each digest binds, for each kit alone.** After the digests are named, weights that open the model's digest under some kit's commitment scheme are that kit's reading of the extracted ones, and a safeguard that opens the digest of a kit's master is the one that the kit extracts. -/
theorem bindsOnDigests (passes : Once.Kits.Passes copies pp) : let J := passes.beside; let indexers := Once.both (Beside.index J (Beside.roomOf (J := J) pp.key)) (Beside.outers J).make
    OnDigests indexers (Beside.OpensOtherModel J) indexedError ∧ OnDigests indexers (Beside.OpensOtherSafeguard J) indexedError :=
  Beside.bindsOnDigests passes.rooms passes.formed _ passes.few.1 passes.oneFrame
/-- **What the kits extract is one.** Each kit's own extractor finds its reading of the one vector of weights, and kits on one master find one vector, or none does. -/
theorem oneExtraction (passes : Once.Kits.Passes copies pp) (log : QueryLog) (c : Commitment) (kit : pp.Kit) : let sets := passes.beside.sets
    (sets kit).extractor c log = (Sets.extractor sets c log).map (·.1 kit) ∧
    ∀ other, pp.guardOf other = pp.guardOf kit → ((sets other).safeguardExtractor c log).map (·.1) = ((sets kit).safeguardExtractor c log).map (·.1) :=
  Proof.oneExtraction passes log c kit
/-- **The program plays this game.** If its answer at a room is yes for a client, on any seals, places and links and in either mode of the bit check, then its files win the game at BLAKE2b, or request and printed bits are right. No other kit's one-time file, link or proof is read; the indexer's check asks all kits' public files and plans. -/
theorem yes_isInTheGame [SlotsRead] (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {tag sealed bytes shared links} {clients : List Client} {evidence answer}
    (answers : Final.Once.Answer ((pp.kit kit).room room) tag sealed c.1 (c.2 (pp.guardOf kit)) bytes shared links clients evidence answer) {i : ℕ} {client} (asks : clients[i]? = some client) (yes : answer.1.getD i false = true) :
    ∃ places ∈ ((pp.kit kit).room room).readPlaces bytes, ∀ log, RightOnDigests passes c log kit room client answer ∨ Beside.WrongOnDigests passes.beside (endRule.on blake2b) c log
      ⟨kit, .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, shared.files (c.2 (pp.guardOf kit)) client.2.2, links.files), evidence.map L)⟩ :=
  Proof.yes_isInTheGame passes c kit room answers asks yes
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll onSealedHeld blake Entry.noteOf Final.Once.Answer in
/-- **So does klv pair** behind keep, seal and hold on that kit's files, with split and join or without; with join, short of two bases under one note. -/
theorem pair_isInTheGame [SlotsRead] (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out file givenAtHold logAtHold oneTime links heads held}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    heads ∈ Entry.holding givenAtHold logAtHold c.1 told oneTime links build (blake false file) file → Reached build file heads (c.1, told) out held →
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch (bytes : Option ByteArray) (clients : List Client) evidence, let answer := onSealedHeld log (Entry.held given c.1 told build (blake false held) held) batch bytes clients evidence
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes c trace kit room client answer ∨
        Beside.WrongOnDigests passes.beside (endRule.on blake2b) c trace ⟨kit, .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told client.2.2, Links.files links), evidence.map L)⟩ :=
  Proof.pair_isInTheGame passes c kit room keeps seals
attribute [local irreducible] Entry.opening Entry.sealingAll onSealed blake in
/-- The same on the sealed file, without hold. -/
theorem pairOnSealed_isInTheGame [SlotsRead] (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log oneTime links batch (bytes : Option ByteArray) (clients : List Client) evidence,
      let answer := onSealed log (Entry.opening given log c.1 told oneTime links build (blake false out) out) batch bytes clients evidence
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes c trace kit room client answer ∨
        Beside.WrongOnDigests passes.beside (endRule.on blake2b) c trace ⟨kit, .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told client.2.2, Links.files links), evidence.map L)⟩ :=
  Proof.pairOnSealed_isInTheGame passes c kit room keeps seals
attribute [local irreducible] Entry.committing Entry.committingBase Entry.split Entry.sealingAll blake Entry.noteOf in
/-- **And klv commit**, behind keep and seal on a room of that kit, on the sealed file or on a base beside the room's own part (two bases must not have one digest): after its yes the secret is extracted from the digest, or its file wins the game at BLAKE2b. -/
theorem commit_isInTheGame (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (room) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else c.1
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part own d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, own) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest own digest' otherPart file) → ∀ trace, let sets := passes.beside.sets
      let once := Once.Proof.unpack ((pp.kit kit).room 0).kernel ((pp.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((sets kit).safeguardExtractor told trace).isSome else (Sets.extractor sets told trace).isSome) = true ∨ Beside.WrongOnDigests passes.beside (endRule.on blake2b) c trace ⟨kit, .inl (once, guard, L file)⟩ :=
  Proof.commit_isInTheGame passes c kit room keeps seals
/-- **The verifier.** With BLAKE2b for the oracle, given the files of the key's kit alone, steps 5 and 7 say yes just if these are long enough to be cut at their heads and OnceAccepts holds at the key's room under the indexer's seals. -/
theorem acceptsAll_eq_onceVerifier (passes : Once.Kits.Passes copies pp) (rule : SeveralKits.Rule copies) : let own := keyed passes.toPasses (rule pp passes.toPasses); let A := own.linking.argument
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, ∃ first, let files := (pp.kit kit).room room; let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ places (scoreClass : Fin 42) (c c' : List Commitment) (oneTime : Bytes × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) request proof, let zero := (pp.kit kit).room 0
      let model := cut (headLength zero.protocols.model) (c.headD default, oneTime.1); let safeguard := cut (headLength zero.safeguardPart) (c'.getD (pp.guardOf kit) default, oneTime.2)
      (A.acceptsAll keys c c' ((⟨kit, room, places⟩, scoreClass), (only (K := Beside.tagged passes.beside) kit oneTime.1, only (K := Beside.tagged passes.beside) kit oneTime.2), some request,
          .inr (link.map fun l => (only (K := Beside.tagged passes.beside) kit l.1, fun _ => l.2), oneTime, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads zero model safeguard link ∧ Once.OnceAccepts files places made.tag ((passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit)) scoreClass model safeguard link request proof)) := by
  intro own A once
  obtain ⟨keys, a, b⟩ := Beside.own_atKey (J := passes.beside) pp.key (rule pp passes.toPasses) passes.toPasses.standIn (Beside.formedOnce passes.formed).1
  exact ⟨dif_pos passes, keys, a, fun kit room => ⟨(Final.Proof.facts ((passes.each kit).rooms.setup room)).2.1.some, fun places scoreClass c c' oneTime link request proof =>
    (b (⟨kit, room, places⟩, scoreClass) c c' oneTime link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 .rfl))⟩⟩
/-- **The program.** On the indexer's seals for the key's room, with both links or none, steps 5 and 7 say what klv pair says to a well-formed request; with bits, in its mode that opens some slots. No other kit's one-time file, link or proof is read; the indexer's check asks all kits' public files and plans. No program shows that a seal is the indexer's. -/
theorem acceptsAll_eq_program [reads : SlotsRead] (passes : Once.Kits.Passes copies pp) (rule : SeveralKits.Rule copies) : let A := (keyed passes.toPasses (rule pp passes.toPasses)).linking.argument
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, let files := (pp.kit kit).room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ (c c' : List Commitment) bytes shared (links : Option (ByteArray × ByteArray)) (clients : List Client) evidence answer,
      Final.Once.Answer files tag sealed (c.headD default) (c'.getD (pp.guardOf kit) default) bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer → ∀ places ∈ files.readPlaces bytes,
      L sealed = (passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit) →
      ∀ (client : ℕ) (scoreClass : Fin 42) words reply file, clients[client]? = some (scoreClass.1 :: words, reply, file) → files.WellFormed (scoreClass :: words) reply → ∀ bits : Option ℕ, (bits.isSome → reads.all = false) →
      let link := (cutAtHeads ((pp.kit kit).room 0) default default shared links).2.2
      (A.acceptsAll keys c c' ((⟨kit, room, places⟩, scoreClass), (only (K := Beside.tagged passes.beside) kit (L shared.weights), only (K := Beside.tagged passes.beside) kit (L shared.guardWeights)), some ⟨words, reply, bits⟩,
          .inr (link.map fun l => (only (K := Beside.tagged passes.beside) kit l.1, fun _ => l.2), (L shared.weights, L shared.guardWeights), { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b =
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
theorem extractor_readsTheDigests (passes : Once.Kits.Passes copies pp) (rule : Beside.Rule passes.beside) (keys : (keyed passes.toPasses rule).argument.Keys) (c : List Commitment) (log : QueryLog) :
    let E := (keyed passes.toPasses rule).extractor; let sets := passes.beside.sets; let found kit := (sets kit).safeguardExtractor (c.getD (pp.guardOf kit) default) log
    E.model keys.1.1 c log = Sets.extractor sets (c.headD default) log ∧ (∀ kit, ∀ own ∈ found kit, ∃ all ∈ E.safeguards keys.1.2 c log, all.1 kit = own) ∧ ((∀ kit, found kit = none) → E.safeguards keys.1.2 c log = none) :=
  ⟨rfl, fun kit => (Beside.joinsAlone passes.common).safeguard kit (Keyed.Kits.Outers.Own.masterDigest (K := Beside.tagged passes.beside) c) log, fun no => dif_neg fun ⟨_, ⟨kit, y⟩, _⟩ => Option.isSome_iff_ne_none.1 y (no kit)⟩
/-- **The simulator doesn't follow the rule.** The provider is that of Keyed.Once.Kits.provider_isTheService_forKits, by the definition. -/
theorem oneSimulator (passes : pp.Passes copies) (rule other : Beside.Rule passes.beside) : let S := (keyed passes rule).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Proof.anyBelow (Y := Beside.outers passes.beside) pp.key rule.onceProvider other.onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns

/-! ## The indexer's check, from the programs -/

/-- **Not empty.** Rules exist. Behind klv's keep with the tie, its seal and klr room on each room, and klr beside on all, the files are read as setups, and short of a collision among the named bytes the check passes within the printed numbers.
Left as premises, all on klr's lines or on counts: no statement fixes a part of the weights (noFixedParts_ofTheTie), or all fix the same and have one ending (klr copy tests it: fixesAlike_ofCopy); up to 32 rooms; up to 16 masters, on which kits stand alone (safeguards=own) or share only with one frame (mastersByFrames).
Then weights and safeguards exist. In each room that isn't first some places take every well-formed request; each class has a right request with bits, and class 0 a wrong well-formed one without. -/
theorem passes_ofPrograms : Nonempty (SeveralKits.Rule copies) ∧ ∀ {last : ℕ} {size : Fin (last + 1) → ℕ} (given : ∀ kit, Fin (size kit + 1) → Given) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit room, (given kit room).Yes (spec kit) (parameters kit)) → ∀ {own links}, besideSaysYes own (List.ofFn fun kit => List.ofFn fun room => (given kit room).line) links →
    ∃ setup : ∀ kit, Fin (size kit + 1) → Setup, (∀ kit room, let x := given kit room
      (setup kit room).Read x.pin x.texts (some x.statement) x.tokens ∧ (setup kit room).Beside x.certificates x.oneTimeNames x.batchNames ∧ (setup kit room).KeptAs x.build x.kept) ∧ let head kit := (given kit 0).line
    (Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ (given kit room).hashed (setup kit room)} →
    ((∀ kit, (head kit).copy.2.2.idle) ∨ ∀ kit, (head kit).copy.2 = (head 0).copy.2) → ∑ kit, (size kit + 1) ≤ 32 →
    ∀ guards ≤ 16, ∀ (guardOf : Fin (last + 1) → Fin guards) keeper, (∀ master, guardOf (keeper master) = master) → (own → guardOf.Injective) → (∀ i j, guardOf i = guardOf j → (head i).shares (head j) true) →
    ∃ (kinds : Fin (last + 1) → ℕ → Bool) (checked : ∀ kit, Fin (size kit + 1) → Scrolls), (∀ kit room, (given kit room).plans.map Klp.Rooms.wide = some (checked kit room)) ∧ (∀ kit, 2 ^ 13 ≤ (head kit).serves ∧ 1 ≤ (head kit).links) ∧
      ∀ requests turns, 1 ≤ requests → (∀ kit, requests ≤ min (head kit).serves (2 ^ 15)) → requests ≤ turns → turns * (last + 1) ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, guards, fun kit => ⟨size kit, kinds kit, (given kit · |>.toPinned), (setup kit · |>.toFiles), (setup kit · |>.further), checked kit, (given kit · |>.first)⟩, guardOf, keeper⟩,
          List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
        (∃ passes : Once.Kits.Passes ((last + 1) * (links + 1)) pp, ∀ kit room, (passes.each kit).rooms.setup room = setup kit room) ∧ (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬(given kit 0).first) ∧ ∀ kit i, ∃ places,
          (¬(given kit i).first → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬(given kit i).first → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request) :=
  Proof.passes_ofPrograms
omit [Lifetime] in
/-- **The tie leaves no fixed part**: public values are pinned in the line-up. -/
theorem noFixedParts_ofTheTie {room : Given} {spec parameters} (yes : room.Yes spec parameters) {setup : Setup} (read : setup.Read room.pin room.texts (some room.statement) room.tokens) : room.line.copy.2.2.idle :=
  Proof.noFixedParts yes read
end KL.Keyed.Own
