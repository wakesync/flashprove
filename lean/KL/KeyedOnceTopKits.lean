-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceTopKits.lean: the single theorem for kits with a key for each commitment. The steps are KL/KeyedOnceKitsIndexed, the scheme is KL/KeyedOnceKitsSealed.
The limits at the heads of KL/KeyedTop and KL/KeyedTopKits hold, but for those on keys, indexer and errors. Further limits:
- Up to 32 rooms over all kits. AllFormedOnce: batch and one-time programs have the form that keys ask; on each side all kits have a one-time index or none has, so kits of which only some have one get no keys;
the rooms of a kit share the frames of these indexes, one frame names one code and set of rows, and none is a batch's. klr beside compares which sides have an index; no program checks the rest across kits, and no run shows such kits passing.
- The indexer commits to each room's index, and to those of each kit's commit proofs where a side has one; else step 5 reads that file in full. Steps 5 and 7 open them under the seals in the keys; links open none.
- A commit key holds tags and seals, first bytes, and the rounds of proof and link as functions of the public files, but no word or tree of an index; with links it stands in each verifier key.
That these rounds read no index isn't stated, nor the size of a key or the time of a verifier.
- All four properties speak of the indexer's seals, which steps 5 and 7 don't check again. Under other seals only soundness is stated. Their check computes each kit's index at a sample from the public files,
and the heads, which are named first, already hash the one-time tags.
- The provider makes the one-time indexes again by itself, to serve and to paste. That this step and pasting are those of the service isn't stated.
- notEmpty asks, beside Kept, that the bytes that name the indexes and the files that one-time indexes read don't collide under BLAKE2b.
- Binding and soundness have indexedError. The privacy error has a further term in the square of Lifetime.turns, and one in the square of the copies. -/
import KL.KeyedOnceKitsSealed
import KL.KeyedOnceKitsTie
noncomputable section
namespace KL.Keyed.Once.Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (CheatsAtMost)
open Keyed.Top (atKit linkAt cutAtHeads proofOfFiles)
open Quick.Run (L)
open SeveralKits (PublicParameters)
open Keyed.Proof.Sound
open scoped ENNReal Classical
attribute [local irreducible] blake2b
variable [Lifetime] {copies : ℕ}
theorem Proof.atKey {J : Final.Beside} (formed : J.FormedOnce) {Key : Type} (key : Key → (Beside.seals J).Place × ℕ) (rule : Beside.Rule J) (standIn : J.StandIn) :
    let A := (Beside.once key rule standIn).linking.argument; let h := endRule.on blake2b; let once kit := ((J.sets kit).setup 0).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name (model safeguard : (Fin (J.last + 1) → Sealed) × (Fin (J.last + 1) → Bytes)) link request proof,
      let kit := (key name).1.1; let setup := (J.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      (A.acceptsAll keys model.1 safeguard.1 (name, (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide ((∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (J.keeper (J.guardOf other))).1) ∧
            PassUnder ((J.sets other).setup 0) (once other) (atKit other model) (atKit other safeguard) (linkAt other link)) ∧
          OnceAccepts setup (key name).1.2.2 made.tag ((J.sets kit).outer.pack (key name).1.2 made.sealed (once kit)) (key name).2 (atKit kit model) (atKit kit safeguard) (linkAt kit link) request proof)) := by
  intro A h once
  dsimp only [A, Beside.once, Keyed.Kits.Outers.named, CommitKeys.named]
  let Y := Beside.outers J; let I := Beside.index J (Beside.roomOf key); let P := rule.onceProvider
  refine ⟨Keyed.Kits.Outers.Proof.allKeys Y P key I (I.evaluate h, once), Keyed.Kits.Outers.Proof.allKeys_run (Y := Y) (provider := P) (key := key) (index := I) blake2b, fun name model safeguard link request proof => ?_⟩
  have k := Proof.atRoom formed (made := once) (scoreClass := (key name).2) (model := model) (safeguard := safeguard) (link := link) (request := request) (proof := proof)
    (Beside.index_honest (fun kit => (formed kit).1) (Beside.roomOf key) h name (key name).1.2.2).taken (Beside.onceHonest formed h (key name).1.1).2
  rw [← show I.evaluate h name = _ from Beside.at_index (Beside.roomOf key) h name]
  exact Keyed.Kits.Outers.Proof.run_all (Y := Y) (provider := P) (key := key) (index := I) (made := once) (model := model) (safeguard := safeguard) blake2b (I.evaluate h) name _ _ k
/-- **Not empty**: what passes the check of KL/KeyedKits (Top.notEmpty_forKits) passes this one if klv sealed all indexes of each room, on each side all kits have a one-time index or none has,
there are up to 32 rooms, and no two of the bytes that name the indexes or of the files that one-time indexes read collide under BLAKE2b. -/
theorem notEmpty_forKits {pp : PublicParameters} (passes : pp.Passes copies) (sealed : ∀ kit room, ∃ build, ((passes.each kit).rooms.setup room).SealedAllAs build)
    (alike : ∀ kit guard, ((pp.kit kit).room 0).kernel.hasIndex guard = ((pp.kit 0).room 0).kernel.hasIndex guard)
    (noCollision : Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((passes.each kit).rooms.setup room).onceDigested}) (few : ∑ kit, ((pp.kit kit).last + 1) ≤ 32) : Passes copies pp :=
  ⟨passes, passes.kept.formedOnce alike noCollision sealed, few⟩
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator_forKits {pp : PublicParameters} (passes : pp.Passes copies) (rule other : Beside.Rule passes.beside) : let S := (keyed passes rule).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Beside.anyOnce (Y := Beside.outers passes.beside) pp.key rule.onceProvider other.onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns
omit [Lifetime] in
set_option maxHeartbeats 800000 in
/-- **The provider before pasting is that of the kits under all keys** (Beside.onceRoutinesServe): at each value of the one-time indexes, with its budgets, it is their provers, and it starts as the two commitments do.
Their service runs the same indexer, and is onceKeying over these provers. -/
theorem provider_isTheService_forKits {J : Final.Beside} (rule : Beside.Rule J) (weights safeguards) : let routines := rule.routines weights safeguards
    (∀ made, (rule.onceProvider made).whole (J.site · |>.budget) J.masters (rule.onceOutset made) weights safeguards = routines.besideTagged (Final.Beside.stamped J.own made) ∧
      Keyed.Kits.Starts (rule.onceProvider made) (J.site · |>.budget) J.masters (rule.onceOutset made)) ∧
    (Beside.outers J).make = J.making ∧ ∀ (x : J.Secrets) (any : Final.Beside.Routines x), any.onceService = (Final.Beside.onceKeying x any.besideTagged).underRule endRule :=
  ⟨fun made => ⟨rule.onceWhole_isBeside made weights safeguards, Beside.onceStarts rule made⟩, (Beside.outers_seals J).2, fun _ _ => rfl⟩
variable {pp : PublicParameters}
/-- The digests agree, and each kit's one-time files and link pass alone under the keys of these indexes. -/
def AllPass (once : pp.Kit → Stamps) (model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)) (link : Option ((pp.Kit → Bytes × Bytes) × (pp.Kit → Bytes × Bytes))) : Prop :=
  ∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (pp.keeper (pp.guardOf other))).1) ∧ PassUnder ((pp.kit other).room 0) (once other) (atKit other model) (atKit other safeguard) (linkAt other link)
/-- **The verifier.** With BLAKE2b for the oracle each room has one seal with its tag and each kit its one-time seals, and steps 5 and 7 say yes just if AllPass holds, and OnceAccepts at the key's room under the packed seals. -/
theorem acceptsAll_eq_onceVerifier (passes : Passes copies pp) (rule : SeveralKits.Rule copies) : let own := keyed passes.toPasses (rule pp passes.toPasses); let A := own.linking.argument
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, ∃ first, let files := (pp.kit kit).room room; let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ places (scoreClass : Fin 42) (model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)) link request proof,
      (A.acceptsAll keys model.1 safeguard.1 ((⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide (AllPass once model safeguard link ∧ OnceAccepts files places made.tag ((passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit)) scoreClass
          (atKit kit model) (atKit kit safeguard) (linkAt kit link) request proof)) := by
  intro own A once
  obtain ⟨keys, a, b⟩ := Proof.atKey (J := passes.beside) (Beside.formedOnce passes.formed).1 pp.key (rule pp passes.toPasses) passes.toPasses.standIn
  exact ⟨dif_pos passes, keys, a, fun kit room => ⟨(Final.Proof.facts ((passes.each kit).rooms.setup room)).2.1.some, fun places scoreClass model safeguard link request proof =>
    (b (⟨kit, room, places⟩, scoreClass) model safeguard link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 .rfl))⟩⟩
omit [Lifetime] in
/-- If a kit's files are cut at their heads and the verifier under all keys accepts some proof on them in some room, then all seals in the proof's bytes are taken, and the files pass alone under them. -/
theorem passUnder_ofOnceAccepts {kinds} (rooms : Final.Rooms kinds) (formed : rooms.FormedOnce) {room places tag sealed scoreClass model safeguard link request proof} (cuts : Top.CutAtHeads (rooms.setup 0) model safeguard link)
    (yes : OnceAccepts (rooms.setup room) places tag sealed scoreClass model safeguard link request proof) :
    let first := rooms.setup 0; let n := (rooms.setup room).kernel.ownLength; let once := Once.Proof.unpack first.kernel n sealed; let h := endRule.on blake2b
    (sealed.length = n + first.kernel.stampLength false + first.kernel.stampLength true ∧ Check.at h ((rooms.setup room).sealing.take (places, tag) (sealed.take n)) = some () ∧
      Check.at h (Paths.takeBoth (first.kernel.takeOnce first.onceFrame) once) = some ()) ∧ PassUnder first once model safeguard link := Proof.passes_ofAccepts formed cuts yes
/-- **The program.** On the indexer's seals for the key's room, with both links or none, steps 5 and 7 say what klv pair says to a well-formed request; with bits, in its mode that opens some slots.
It reads one kit's files; AllPass is a premise, which no program checks. -/
theorem acceptsAll_eq_program [reads : SlotsRead] (passes : Passes copies pp) (rule : SeveralKits.Rule copies) : let A := (keyed passes.toPasses (rule pp passes.toPasses)).linking.argument
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, let files := (pp.kit kit).room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) (clients : List Client) evidence answer,
      Final.Once.Answer files tag sealed commitment safeguardCommitment bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer → ∀ places ∈ files.readPlaces bytes,
      L sealed = (passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit) →
      ∀ (client : ℕ) (scoreClass : Fin 42) words reply file, clients[client]? = some (scoreClass.1 :: words, reply, file) → files.WellFormed (scoreClass :: words) reply → ∀ bits : Option ℕ, (bits.isSome → reads.all = false) →
      ∀ (model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)) link, (atKit kit model, atKit kit safeguard, linkAt kit link) = cutAtHeads ((pp.kit kit).room 0) commitment safeguardCommitment shared links → AllPass once model safeguard link →
      (A.acceptsAll keys model.1 safeguard.1 ((⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some ⟨words, reply, bits⟩, .inr (link, { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b =
        PMF.pure (decide (answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) := by
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier passes rule
  refine ⟨keys, a, fun kit room => (b kit room).imp fun first b sealed tag named c c' bytes shared links clients evidence answer k places read packed i scoreClass words reply file client fit bits some' model safeguard link cuts all =>
    (b ..).trans (congrArg PMF.pure (decide_eq_decide.2 ((and_iff_right all).trans (Proof.answered k read client fit some' cuts ?_ packed.symm))))⟩
  let files := (pp.kit kit).room room
  have taken : files.sealing.Honest (endRule.on blake2b) ((files.sealing.make first).evaluate _) places := Guarded.Formed.honest (passes.formed.1 kit room).1 ..
  have own := (congrArg (List.take files.kernel.ownLength) (packed.trans (List.append_assoc ..))).trans (List.take_left' (Guarded.unseals_length taken.taken))
  exact (Indexed.Proof.tagged taken.taken (own ▸ named)).symm

/-! ## Under any seals -/

variable (passes : Passes copies pp) (rule : Beside.Rule passes.beside)
/-- Steps 5 and 7 under seals that the provider brings, for the batch and for the commit proofs of all kits. All are checked first. -/
def underSeals := (Beside.outers passes.beside).acceptsUnderSeals rule.onceProvider pp.key (Beside.index passes.beside (Beside.roomOf pp.key)) (Beside.onceTakes passes.beside)
/-- **Soundness for kits under any seals that pass**, at the error of the single theorem. The cheater sees the indexer's keys and names tags and seals last. -/
theorem soundUnderAnySeals : let own := keyed passes.toPasses rule
    CheatsAtMost own.linking.argument (own.linking.extractor own.extractor) (fun _ => underSeals passes rule) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', pp.relation.withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) := by
  rw [SeveralKits.Proof.relation_eq passes.toAreKits]
  exact (Beside.onceSound passes.rooms passes.formed pp.key rule.onceProvider passes.few.1 passes.oneFrame passes.kept).2.2
/-- **The program**, on any bytes for the seals of the key's kit. They have their length and these steps say yes just if klv pair does. It reads one kit's files;
that the digests agree, and that the other kits' seals are taken and their files pass alone, is a premise, which no program checks. -/
theorem underSeals_eq_program [reads : SlotsRead] (kit : pp.Kit) (room) {tag sealed commitment safeguardCommitment bytes shared} {links : Option (ByteArray × ByteArray)} {clients : List Client} {evidence answer}
    (k : Final.Once.Answer ((pp.kit kit).room room) tag sealed commitment safeguardCommitment bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer) {places} (read : ((pp.kit kit).room room).readPlaces bytes = some places)
    {client : ℕ} {scoreClass : Fin 42} {words reply file} (at' : clients[client]? = some (scoreClass.1 :: words, reply, file)) (fit : ((pp.kit kit).room room).WellFormed (scoreClass :: words) reply) {bits : Option ℕ} (some' : bits.isSome → reads.all = false)
    {model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)} {link} (cuts : (atKit kit model, atKit kit safeguard, linkAt kit link) = cutAtHeads ((pp.kit kit).room 0) commitment safeguardCommitment shared links) {once : pp.Kit → Stamps} :
    let first other := (pp.kit other).room 0; let n := ((pp.kit kit).room room).kernel.ownLength
    once kit = Once.Proof.unpack (first kit).kernel n (L sealed) →
    (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (pp.keeper (pp.guardOf other))).1) ∧ (other ≠ kit →
      Check.at (endRule.on blake2b) (Paths.takeBoth ((first other).kernel.takeOnce (first other).onceFrame) (once other)) = some () ∧ PassUnder (first other) (once other) (atKit other model) (atKit other safeguard) (linkAt other link))) →
    ((L sealed).length = n + (first kit).kernel.stampLength false + (first kit).kernel.stampLength true ∧
      (underSeals passes rule model.1 safeguard.1 (((tag, (L sealed).take n), once), (⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some ⟨words, reply, bits⟩, .inr (link, { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b = PMF.pure true ↔
      answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b) := by
  intro first n own others
  have formed := (Beside.formedOnce passes.formed).1
  have steps := Proof.atBytes (J := passes.beside) formed (made := once) (kit := kit) (room := room) (places := places) (tag := tag) (scoreClass := scoreClass) (model := model) (safeguard := safeguard) (link := link)
    (request := ⟨words, reply, bits⟩) (proof := { proofOfFiles shared file with evidence := evidence.map L }) own
  refine .trans ⟨fun u => ?_, fun yes => ?_⟩ (Proof.answered k read at' fit some' cuts rfl rfl)
  · obtain ⟨taken, rest⟩ := of_decide_eq_true (Once.Proof.pure_inj ((Keyed.Kits.Outers.run_underSeals ..).symm.trans u.2))
    exact ((steps u.1 taken.1 (taken.2 kit)).1 rest).2
  obtain ⟨⟨long, taken, took⟩, pass⟩ := Proof.passes_ofAccepts (formed kit) (Proof.cut_ofAccepts (formed kit) cuts yes) yes
  have each other : Check.at (endRule.on blake2b) (Paths.takeBoth ((first other).kernel.takeOnce (first other).onceFrame) (once other)) = some () ∧ PassUnder (first other) (once other) (atKit other model) (atKit other safeguard) (linkAt other link) := by
    by_cases e : other = kit
    · subst e; rw [own]; exact ⟨took, pass⟩
    · exact (others other).2 e
  exact ⟨long, (Keyed.Kits.Outers.run_underSeals ..).trans (congrArg PMF.pure (decide_eq_true ⟨⟨taken, fun other => (each other).1⟩, (steps long taken (each kit).1).2 ⟨fun other => ⟨(others other).1, (each other).2⟩, yes⟩⟩))⟩
end KL.Keyed.Once.Kits
