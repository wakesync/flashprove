-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeTie.lean: the single theorem's verifier is the Lean verifier under all keys and the program's; it is sound under any seals; its simulator follows no rule and its provider is that of statements 4 and 5.
 -/
import KL.OnceSchemeAny
import KL.OnceSchemeSetup
import KL.OnceSchemeRooms
import KL.OnceSchemeKeys
import KL.OnceReported
import KL.PathsSchemeKeysSame
noncomputable section
namespace KL.Keyed.Once
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (CheatsAtMost)
open Keyed.Top (CutAtHeads cutAtHeads proofOfFiles)
open Quick.Run (L)
open scoped ENNReal Classical
/-- The request is well formed, the Lean verifier under all keys accepts the joined files and, with bits, the bit check of some slots reads these bits at the client's slot. The bytes pack all seals. -/
def OnceAccepts (files : PublicFiles) (places : files.Places) (tag : Tag) (sealed : Bytes) (scoreClass : ℕ) (model safeguard : Sealed × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) (request : Request) (proof : Keyed.Proof) : Prop :=
  let prompt := scoreClass :: request.words; let joined : files.KeyedProof := ((places, tag), sealed, whole model safeguard proof, linkFiles link)
  files.WellFormed prompt request.reply ∧ onceVerifier files model.1.1 prompt request.reply joined = true ∧
  ∀ bits ∈ request.bits, (files.onceBitCheckSome.read (model.1.1, safeguard.1.1) (files.onceBitCheckSome.shared joined) proof.evidence).evaluate blake2b (number ((proof.client.drop 1).take 4)) = some (places, bits)
attribute [local irreducible] blake2b
namespace Proof
open Keyed.Proof.Sound
theorem verify_eq {Mode W S} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (h c p o π) : (Y.verify c p o π).evaluate h = (Check.at (endRule.on h) (Y.check false c p o π)).isSome := (evaluate_underRule ..).trans (through_evaluate_bind ..)
theorem reads_iff {Mode W S} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (h cs) (π : Y.Proof) (evidence : List Bytes) (slot bits : ℕ) : let A := (Y.bitCheckSome false).underRule endRule
    (A.read cs (A.shared π) evidence).evaluate h slot = some (π.1.1, bits) ↔ (Check.at (endRule.on h) (Y.readSome cs (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2) evidence)).bind (·.lookup slot) = some bits :=
  (iff_of_eq (congrArg (· = _) (congrFun (Final.Once.Proof.read_at Y h cs _ evidence).2 slot))).trans (Keyed.Top.Proof.reads.trans Option.bind_eq_some_iff.symm)
theorem verifier_eq (files : PublicFiles) (c p o π) : onceVerifier files c p o π = (Check.at (endRule.on blake2b) (files.outer.check false c p o π)).isSome := by
  unfold onceVerifier; generalize blake2b = h; exact verify_eq files.outer h c p o π
theorem accepts_iff {files : PublicFiles} {places tag sealed scoreClass model safeguard link request proof} :
    Joined (modes := files.tagged) (place := id) files.outer files.safeguardPart (fun _ => files.WellFormed) (endRule.on blake2b) (places, tag) sealed scoreClass model safeguard link request proof ↔
      CutAtHeads files model safeguard link ∧ OnceAccepts files places tag sealed scoreClass model safeguard link request proof := by
  unfold Joined OnceAccepts; dsimp only; rw [verifier_eq]
  refine and_congr .rfl (and_congr .rfl (and_congr .rfl (forall₂_congr fun _ _ => Iff.symm ?_)))
  unfold PublicFiles.onceBitCheckSome; exact reads_iff files.outer blake2b _ ((places, tag), sealed, whole model safeguard proof, linkFiles link) ..
/-- On the program's files, cut at their heads, OnceAccepts is the program's answer. -/
theorem answered [reads : SlotsRead] {files : PublicFiles} {tag sealed c c' bytes shared} {links : Option (ByteArray × ByteArray)} {clients : List Client} {evidence answer}
    (k : Final.Once.Answer files tag sealed c c' bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer) {places} (read : files.readPlaces bytes = some places) {i scoreClass : ℕ} {words reply file}
    (client : clients[i]? = some (scoreClass :: words, reply, file)) (fit : files.WellFormed (scoreClass :: words) reply) {bits : Option ℕ} (some' : bits.isSome → reads.all = false) :
    let cuts := cutAtHeads files c c' shared links
    (CutAtHeads files cuts.1 cuts.2.1 cuts.2.2 ∧ OnceAccepts files places tag (L sealed) scoreClass cuts.1 cuts.2.1 cuts.2.2 ⟨words, reply, bits⟩ { proofOfFiles shared file with evidence := evidence.map L }) ↔
      answer.1.getD i false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b := by
  intro cuts; unfold Final.Once.Answer at k; rw [read] at k
  have e : whole cuts.1 cuts.2.1 { proofOfFiles shared file with evidence := evidence.map L } = shared.files c' file := by simp only [whole, cuts, cutAtHeads, cut, List.take_append_drop]; rfl
  have e' : linkFiles cuts.2.2 = Links.files (links.map (·.1), links.map (·.2)) := by cases links <;> simp [linkFiles, cuts, cutAtHeads, Links.files]
  have one : answer.1.getD i false = onceVerifier files c (scoreClass :: words) reply ((places, tag), L sealed, shared.files c' file, Links.files (links.map (·.1), links.map (·.2))) := by
    rw [k.1, List.getD_eq_getElem?_getD, List.getElem?_map, client, Option.map_some, Option.getD_some]
  let π client : files.outer.Proof := ((places, tag), L sealed, { shared.files c' file with client }, Links.files (links.map (·.1), links.map (·.2)))
  have two b (m : b ∈ bits) : answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b ↔ (Check.at (endRule.on blake2b) (files.outer.readSome (c, c') (π []) (evidence.map L))).bind (·.lookup (number (((L file).drop 1).take 4))) = some b := by
    have w := congrFun k.2 (number (((L file).drop 1).take 4))
    rw [some' (Option.isSome_of_mem m), cond_false] at w; unfold Final.Once.bitsReadOfSome PublicFiles.onceBitCheckSome at w
    exact (Keyed.Top.Proof.reads.trans Option.bind_eq_some_iff.symm).symm.trans ((iff_of_eq (congrArg (· = some (places, b)) w)).trans (reads_iff files.outer blake2b (c, c') _ (evidence.map L) _ b))
  rw [← accepts_iff, Joined]; dsimp only; rw [e, e']
  replace one := one.trans (verifier_eq ..)
  refine ⟨fun y => ⟨one.trans y.2.2.1, fun b m => (two b m).2 (y.2.2.2 b m)⟩, fun y => ⟨?_, fit, one.symm.trans y.1, fun b m => (two b m).1 (y.2 b m)⟩⟩
  obtain ⟨_, batch, -⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans (isSome_unit.1 (one.symm.trans y.1)))
  obtain ⟨a, b⟩ := cut_of_batch (modes := files.tagged) (place := id) (Y := files.outer) (part := files.safeguardPart) rfl batch
  refine ⟨a, fun _ m => ?_⟩
  obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
  exact ⟨b.1 _ rfl, b.2 _ rfl⟩
def unpack {p} [Big p] (S : Guarded p) (n : ℕ) (sealed : Bytes) (guard : Bool) : Paths.Indexed Tag := ⟨(S.stampAt n guard sealed).1, (S.stampAt n guard sealed).2, default, [], default⟩
theorem unpacks {p} [Big p] (S : Guarded p) (frames n h sealed) : let seals := unpack S n sealed
    S.keysOf seals = S.onceAtPacked n sealed ∧ (Check.at h (S.takePacked frames n sealed) = some () → Check.at h (takeBoth (S.takeOnce frames) seals) = some ()) :=
  ⟨rfl, fun yes => let ⟨_, _, k⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans yes); k⟩
theorem plain_both {P Q} {a : DeterministicOracleAlgorithm P} {b : DeterministicOracleAlgorithm Q} (u : a.underRule endRule = a) (v : b.underRule endRule = b) : (both a b).underRule endRule = both a b := by simp only [both, ruled_bind, u, v]; rfl
theorem anyProvider {M Mode Tag W G Key : Type} {modes : Modes M W G ℕ} {place : Mode × Tag → M} {Y : Outer (Indexed.paired modes place)} {part Fits} {key : Key → Mode × ℕ} {index inner count} (one other : _ → Keyed.Provider M W G _ _) :
    (let of P := (ahead Y part Fits P key index).simulator (Indexed.simulator (rule := endRule) Y.inner part Fits (serving Y part P) key index (Keyed.simulator modes part Fits (serving Y part P) _ inner count)); let S := of one; let S' := of other
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew) ∧
    let of P := (late Y part Fits P key).simulator (Late.simulator (rule := endRule) Y.inner part Fits (serving Y part P) key (Keyed.simulator modes part Fits (serving Y part P) _ inner count)); let S := of one; let S' := of other
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨⟨rfl, .rfl, .rfl, .rfl, .rfl⟩, rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem index_run {M Mode Tag W S Key : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Outer (Indexed.paired modes place)} {part Fits provider} {key : Key → Mode × ℕ} {index} (f) :
    (ahead Y part Fits provider key index).linking.argument.index.run f = .pure (some (aheadKeys Y part Fits provider key index (index.evaluate (endRule.on f), Y.make.evaluate (endRule.on f)))) := by
  rw [index_ahead]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind, both_eq]; rfl
end Proof
variable [Lifetime]
namespace OneSetup
variable {pp : Keyed.OneSetup.PublicParameters}
/-- With BLAKE2b for the oracle, steps 5 and 7 say yes just if the files are cut at their heads and OnceAccepts holds under the indexer's seals. -/
theorem acceptsAll_eq_onceVerifier (passes : Passes pp) (rules : Keyed.OneSetup.Rules) : let own := keyed (rules pp passes.toPasses); let A := own.linking.argument
    let made := (pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b); let once := pp.files.outer.make.evaluate (endRule.on blake2b)
    named rules pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (places : pp.files.Places) (scoreClass : Fin 42) (model safeguard : Sealed × Bytes) link request proof,
      (A.acceptsAll keys model.1 safeguard.1 ((places, scoreClass), (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads pp.files model safeguard link ∧ OnceAccepts pp.files places made.tag (pp.files.outer.pack places made.sealed once) scoreClass model safeguard link request proof)) := by
  intro own A made once
  have e : (Indexed.OneSetup.index passes.toPasses).evaluate (endRule.on blake2b) = fun _ => made := through_evaluate_bind ..
  refine ⟨dif_pos passes, _, Once.Proof.index_run _, fun places scoreClass model safeguard link request proof => ?_⟩
  rw [e]
  exact (run_ahead_joined (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) (part := pp.files.safeguardPart) (key := pp.key) rfl blake2b (fun _ => made) once (places, scoreClass) (Once.Proof.honestAt passes.formed.2.1 _ _ _ _ _).1
    (e ▸ (Indexed.OneSetup.Proof.honest (passes := passes.toPasses) passes.formed.1 _ (places, scoreClass)).taken :) model safeguard link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 Once.Proof.accepts_iff))
/-- **The program.** On the indexer's seals, with both links or none, steps 5 and 7 on the cut files say what klv pair says to a well-formed request; with bits, in its mode that opens some slots. -/
theorem acceptsAll_eq_program [reads : SlotsRead] (passes : Passes pp) (rules : Keyed.OneSetup.Rules) : let A := (keyed (rules pp passes.toPasses)).linking.argument
    let made := (pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b); let once := pp.files.outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ sealed tag, pp.files.OnceTags (L sealed) tag → ∀ commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) (clients : List Client) evidence answer,
      Final.Once.Answer pp.files tag sealed commitment safeguardCommitment bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer → ∀ places ∈ pp.files.readPlaces bytes, L sealed = pp.files.outer.pack places made.sealed once →
      ∀ (client : ℕ) (scoreClass : Fin 42) words reply file, clients[client]? = some (scoreClass.1 :: words, reply, file) → pp.files.WellFormed (scoreClass :: words) reply → ∀ bits : Option ℕ, (bits.isSome → reads.all = false) →
      let (model, safeguard, link) := cutAtHeads pp.files commitment safeguardCommitment shared links
      (A.acceptsAll keys model.1 safeguard.1 ((places, scoreClass), (model.2, safeguard.2), some ⟨words, reply, bits⟩, .inr (link, { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b =
        PMF.pure (decide (answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) := by
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier passes rules
  refine ⟨keys, a, fun sealed tag named c c' bytes shared links clients evidence answer k places read packed i scoreClass words reply file client fit bits some' => (b ..).trans (congrArg PMF.pure (decide_eq_decide.2 ?_))⟩
  have taken := (Indexed.OneSetup.Proof.honest (passes := passes.toPasses) passes.formed.1 (endRule.on blake2b) (places, scoreClass)).taken
  rw [Indexed.OneSetup.index, through_evaluate_bind] at taken
  have own := ((Once.Proof.honestAt passes.formed.2.1 pp.files.onceFrame pp.files.indexFrame _ _ (endRule.on blake2b)).1.own _ _ taken).1
  have e : tag = _ := Indexed.Proof.tagged taken ((congrArg (pp.files.Tags · tag) ((congrArg (List.take _) packed).trans own)).mp named)
  rw [← packed, ← show tag = ((pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b)).tag from e]; exact Once.Proof.answered k read client fit some'
variable (passes : Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses)
def underSeals := acceptsUnderSeals (modes := pp.files.tagged) (place := id) pp.files.outer pp.files.safeguardPart (fun _ => pp.files.WellFormed) (provider rule) pp.key (Indexed.OneSetup.index passes.toPasses)
/-- **The game on digests.** After the indexer the cheater names two digests, then brings all files, heads, tags and seals among them. -/
theorem soundOnDigests : AnyFiles.After (both (Indexed.OneSetup.index passes.toPasses) pp.files.outer.make) (pp.files.outer.Wrong (takeBoth (pp.files.kernel.takeOnce pp.files.onceFrame)) pp.files.safeguardPart pp.files.extractor pp.files.safeguardExtractor
    (fun _ => pp.files.ValidOutput) fun _ => pp.files.IsVerdict) indexedError :=
  Final.Once.Proof.afterOne passes.toPasses.setup passes.formed (made := [passes.toPasses.first]) (by simp) ((Once.Proof.few_both (Indexed.OneSetup.Proof.counted passes.formed.1).1 (Once.Proof.fewOnce passes.formed.2.1 _).1).mono (fun _ => id) (by norm_num))
    fun h => (Once.Proof.asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans (by simp [Compiler.asks])))
/-- **Soundness under any seals that pass**, at the error of the single theorem. The cheater sees the indexer's keys and names tag and seals last. -/
theorem soundUnderAnySeals : let own := keyed rule
    CheatsAtMost own.linking.argument (own.linking.extractor own.extractor) (fun _ => underSeals passes rule) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', pp.relation.withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) :=
  soundUnderSeals (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) rfl (Once.Proof.plain_both (Credit.Only.ruled (Q := Any) ((Final.Keyed.Proof.plainIndex passes.formed.1 _).seq fun _ _ => trivial)) (Once.Proof.fewOnce passes.formed.2.1 _).2)
    (soundOnDigests passes) (fun _ => Once.Proof.unpack pp.files.kernel pp.files.kernel.ownLength) fun h _ => Once.Proof.unpacks pp.files.kernel pp.files.onceFrame pp.files.kernel.ownLength h
/-- **The program.** On any seals, with both links or none, these steps on the cut files say what klv pair says to a well-formed request behind klv seal; with bits, in its mode that opens some slots. -/
theorem underSeals_eq_program [reads : SlotsRead] {tag sealed commitment safeguardCommitment bytes shared} {links : Option (ByteArray × ByteArray)} {clients : List Client} {evidence answer}
    (k : Final.Once.Answer pp.files tag sealed commitment safeguardCommitment bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer) {places} (read : pp.files.readPlaces bytes = some places)
    {client : ℕ} {scoreClass : Fin 42} {words reply file} (at' : clients[client]? = some (scoreClass.1 :: words, reply, file)) (fit : pp.files.WellFormed (scoreClass :: words) reply) {bits : Option ℕ} (some' : bits.isSome → reads.all = false) :
    let (model, safeguard, link) := cutAtHeads pp.files commitment safeguardCommitment shared links
    (underSeals passes rule model.1 safeguard.1 ((tag, L sealed), (places, scoreClass), (model.2, safeguard.2), some ⟨words, reply, bits⟩, .inr (link, { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b =
      PMF.pure (decide (answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) :=
  (run_underSeals (modes := pp.files.tagged) (place := id) (key := pp.key) rfl blake2b tag _ (places, scoreClass) ..).trans (congrArg PMF.pure (decide_eq_decide.2 (Once.Proof.accepts_iff.trans (Once.Proof.answered k read at' fit some'))))
omit passes rule
variable {passes : pp.Passes}
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator (rule other : Keyed.OneSetup.Rule passes) : let S := (keyed rule).simulator; let S' := (keyed other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  (Once.Proof.anyProvider (modes := pp.files.tagged) (place := id) (provider rule) (provider other)).1
/-- **The provider is that of statements 4 and 5**: their service makes the one-time indexes, is then its service within the budget, adds the openings and scores the requests. Each routine is some rule's at its own secrets. -/
theorem provider_isTheService (other : Final.Provider passes.setup) (same : other.plans = pp.plans) (weights safeguard) :
    (∀ (rule : Keyed.OneSetup.Rule passes) budget, other.onceServiceWithLinks (same ▸ rule.routine weights safeguard) budget = let step := passes.setup.stamping
      (((Service.after (I := turnsAt (pp.files.Places × Tag)) step.run fun made => ((provider rule made).service weights safeguard).within budget).recast (Setup.addingBehindLinked step fun _ => id)).grading (pp.files.kernel.scores other.firstClass weights)).underRule endRule) ∧
    ∀ routine : Final.Routine passes.setup pp.plans safeguard weights, ∃ rule : Keyed.OneSetup.Rule passes, rule.routine weights safeguard = routine := by
  refine ⟨fun rule budget => ?_, Keyed.OneSetup.routine_isSomeRule passes⟩
  obtain ⟨⟨pinned, files, plans⟩, spec, par⟩ := pp
  cases other; cases same
  have e made : files.names (files.stamped files.own made) = stamped files.kernel files.kernel.ownNames made := (files.names_stamped ..).trans (congrArg (Names.stamped · _) files.names_own)
  refine congrArg (fun s : Stamps → Service (turnsAt (files.Places × Tag)) => (((Service.after passes.setup.stamping.run s).recast (Setup.addingBehindLinked passes.setup.stamping fun _ => id)).grading _).underRule endRule) (funext fun made => ?_)
  dsimp only [Final.Provider.taggedUnder, Final.Provider.renewingUnder, PublicFiles.stamping]
  erw [e made]; exact congrArg (LinkingService.within · budget) (Spun.anyFirst ..)
end OneSetup
namespace Rooms
open Indexed.Rooms (modes place index)
variable {pp : Keyed.Rooms.PublicParameters} (passes : Passes pp) (rule : passes.toPasses.Rule)
theorem Proof.joined_iff (room : pp.Room) (tag sealed) (places : (pp.room room).Places) (scoreClass : ℕ) (model safeguard : Sealed × Bytes) (link request proof) :
    Joined (modes := modes passes.rooms) (place := place _) passes.rooms.outer (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) (endRule.on blake2b) (⟨room, places⟩, tag) sealed scoreClass model safeguard link request proof ↔
      CutAtHeads (pp.room room) model safeguard link ∧ OnceAccepts (pp.room room) places tag sealed scoreClass model safeguard link request proof := by
  refine .trans (and_congr (iff_of_eq (congrFun₃ (Indexed.Rooms.heads ⟨passes.toPasses, passes.formed.1⟩ room) model safeguard link)) ?_) (Once.Proof.accepts_iff (files := pp.room room))
  exact and_congr .rfl (and_congr (iff_of_eq (congrArg (fun x => (Check.at _ (x >>= _)).isSome = true) (Final.Rooms.Once.Proof.batch_eq passes.rooms passes.formed ..)))
    (forall₂_congr fun _ _ => iff_of_eq (congrArg (fun x => (Check.at _ (x >>= _)).bind _ = _) (Final.Rooms.Once.Proof.batch_eq passes.rooms passes.formed ..))))
omit rule in
/-- The same at the key's room, with that room's seal. -/
theorem acceptsAll_eq_onceVerifier (rule : Keyed.Rooms.Rule) : let own := keyed passes.toPasses (rule pp passes.toPasses); let A := own.linking.argument; let once := passes.rooms.outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ room : pp.Room, ∃ first, let made := ((pp.room room).sealing.make first).evaluate (endRule.on blake2b)
      ∀ (places : (pp.room room).Places) (scoreClass : Fin 42) (model safeguard : Sealed × Bytes) link request proof,
      (A.acceptsAll keys model.1 safeguard.1 ((⟨room, places⟩, scoreClass), (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads (pp.room room) model safeguard link ∧ OnceAccepts (pp.room room) places made.tag (passes.rooms.outer.pack ⟨room, places⟩ made.sealed once) scoreClass model safeguard link request proof)) := by
  intro own A once; let rooms := passes.rooms; let I := index rooms fun name : pp.Key => name.1.1
  refine ⟨dif_pos passes, _, Once.Proof.index_run _, fun room => ⟨(Final.Proof.facts (rooms.setup room)).2.1.some, fun places scoreClass model safeguard link request proof => ?_⟩⟩
  refine (run_ahead_joined (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := (pp.room 0).safeguardPart) (key := pp.key) rfl blake2b (I.evaluate (endRule.on blake2b)) once (⟨room, places⟩, scoreClass) (Proof.honest passes.formed _).1
    (Indexed.Rooms.Proof.honest passes.formed.1 (fun name : pp.Key => name.1.1) _ (⟨room, places⟩, scoreClass) places).taken model safeguard link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 ?_))
  rw [show I.evaluate _ _ = _ from Indexed.Rooms.Proof.at_index ..]
  exact Proof.joined_iff passes ..
def underSeals := acceptsUnderSeals (modes := modes passes.rooms) (place := place _) passes.rooms.outer (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) (serving passes.toPasses rule) pp.key (index passes.rooms fun name : pp.Key => name.1.1)
omit rule in
/-- **The game on digests**, for rooms. -/
theorem soundOnDigests : let rooms := passes.rooms; let first := rooms.setup 0; AnyFiles.After (both (index rooms fun name : pp.Key => name.1.1) rooms.outer.make) (rooms.outer.Wrong (takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart
    rooms.extractor rooms.safeguardExtractor (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1)) fun m w s => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) indexedError := Proof.after passes.formed _
/-- **Soundness under any seals that pass**, for rooms. -/
theorem soundUnderAnySeals : let own := keyed passes.toPasses rule
    CheatsAtMost own.linking.argument (own.linking.extractor own.extractor) (fun _ => underSeals passes rule) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', pp.relation.withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) := by
  let first := passes.rooms.setup 0
  refine soundUnderSeals (modes := modes passes.rooms) (place := place _) (Y := passes.rooms.outer) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (model := passes.rooms.extractor) (safeguard := passes.rooms.safeguardExtractor) rfl
    (Once.Proof.plain_both (Credit.Only.ruled (Q := Any) ((Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (passes.formed.1 i).1 _).seq fun _ _ => trivial)) (Once.Proof.fewOnce (passes.formed.2 0).1.2.1 _).2) ?_ (fun m => Once.Proof.unpack first.kernel (passes.rooms.setup m.1).kernel.ownLength)
    fun h m => Once.Proof.unpacks first.kernel first.onceFrame (passes.rooms.setup m.1).kernel.ownLength h
  unfold Keyed.Rooms.PublicParameters.Valid Keyed.Rooms.PublicParameters.IsVerdict
  simp only [exists_prop_of_true passes.toAreRooms]
  exact soundOnDigests passes
omit passes rule
variable (passes : pp.Passes)
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator (rule other : passes.Rule) : let S := (keyed passes rule).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  (Once.Proof.anyProvider (modes := modes passes.rooms) (place := place _) (serving passes rule) (serving passes other)).1
/-- **The provider is that of the rooms under keys**: at the one-time indexes and within its budget, their service ahead of the openings, the scores and the pick of the room. Each routine is some rule's at its own secrets. -/
theorem provider_isTheService (some : Nonempty pp.Weights) (weights safeguard) : let rooms := passes.rooms
    (∀ (rule : passes.Rule) made budget, ((serving passes rule made).service weights safeguard).within budget = ((rule some).routine weights safeguard).bareUnder (rooms.stamping.bytes made) budget) ∧
    (∀ (provider : rooms.Provider) (routine : Final.Rooms.Routine provider.toStaff safeguard weights) budget, provider.onceRenewing routine budget = routed (I := keyedTurns rooms.Places) (provider.route safeguard weights)
      (((Service.after rooms.stamping.run fun made => routine.bareUnder (rooms.stamping.bytes made) budget).recast (Final.Rooms.addingBehindLinked rooms.stamping fun _ => id)).grading (Cards.Rooms.scores provider.troupe provider.firstClass weights))) ∧
    ∀ routine : Final.Rooms.Routine (passes.staff some) safeguard weights, ∃ rule : passes.Rule, (rule some).routine weights safeguard = routine := by
  intro rooms
  refine ⟨fun rule made budget => ?_, fun _ _ _ => rfl, fun routine => let ⟨k, e⟩ := Keyed.Rooms.routine_isSomeRule routine; ⟨fun _ => k, e⟩⟩
  have one (files : PublicFiles) (a b c d) : (files.kernel.under (files.names { files.own with frame := a, safeguardFrame := b, oneTime := c, safeguardOneTime := d }) files.schedules.describe.length).describe = files.taggedKernel.describe := by
    obtain ⟨_, _, _ | _⟩ := files <;> rfl
  have own (files : PublicFiles) : let S := files.kernel; let T := files.schedules; S.bound = T.model.bound ∧ S.guard.bound = T.guard.bound ∧ S.frame = T.model.frame ∧ S.guardFrame = T.guard.frame := by obtain ⟨_, _, _ | _⟩ := files <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have e : rooms.namesAt made = rooms.namesTagged (rooms.stamping.bytes made) := by
    obtain ⟨a, b, c, d⟩ := own (rooms.setup 0)
    refine Eq.trans ?_ (congrArg (Names.mk _ _ _ _) (funext fun m => congrFun (one (rooms.setup m.1) ..).symm m.2))
    simp only [Final.Rooms.namesAt, Final.Rooms.stampedNames, Names.stamped, Spun.ownNames, a, b, c, d]; rfl
  rw [show serving passes rule made = provider (rule some) made from dif_pos some, Final.Rooms.Routine.bareUnder, ← e]; rfl
end Rooms
namespace Any
open Late.Any (modes place)
variable {pp : Keyed.Any.PublicParameters}
/-- **The game on digests**, for any keys: after the indexer the cheater names two digests, then brings all files, tags and seals, also those of the one-time programs. -/
theorem soundOnDigests (passes : Passes pp) : let keys := passes.keys; let first := keys.setup keys.base; AnyFiles.After keys.outer.make (keys.outer.Wrong (takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart
    keys.extractor keys.safeguardExtractor (fun m w => (keys.setup m.1).ValidOutput (w.at m.1)) fun m w s => (keys.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) indexedError := Proof.after passes.formed passes.apart
variable (passes : pp.Passes)
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator (rule other : passes.Rule) : let S := (keyed passes rule).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  (Once.Proof.anyProvider (modes := modes passes.keys) (place := place _) (index := .done fun _ => ⟨someTag, [], default, [], default⟩) (serving passes rule) (serving passes other)).2
/-- **The provider is that of the keys under seals** (Keys.Once.routinesServe). Each routine is some rule's at its own secrets. -/
theorem provider_isTheService (some : Nonempty pp.Weights) (weights safeguard) :
    (∀ (rule : passes.Rule) budget, ((rule some).routine weights safeguard).onceService budget = (Service.grading (I := passes.keys.askedTurns)
      ((Service.after (I := turnsAt (Late.Any.Tagged passes.keys)) passes.keys.outer.make.asExperimentStep fun made => ((serving passes rule made).service weights safeguard).within budget).recast passes.keys.pastingOnce)
        (Cards.Rooms.scores (passes.staff some).tagged (passes.staff some).firstClass weights)).underRule endRule) ∧
    ∀ routine : Keys.Routine (passes.staff some) safeguard weights, ∃ rule : passes.Rule, (rule some).routine weights safeguard = routine :=
  ⟨fun rule budget => by rw [show serving passes rule = provider (rule some) from funext fun _ => dif_pos some]; rfl, fun routine => let ⟨k, e⟩ := Late.Any.Proof.routine_isSomeRule routine; ⟨fun _ => k, e⟩⟩
end Any
end KL.Keyed.Once
