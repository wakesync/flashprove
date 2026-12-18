-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootTies.lean: step 7 under a pinned root, with BLAKE2b, is klo's check of the twin and klv pair's answer. After KL/KeyedOnceRootTies and KL/KeyedGOwnTie. -/
import KL.KeyedGRootScheme
import KL.KeyedGRootSteps
import KL.KeyedGOwnTie
noncomputable section
namespace KL.Keyed.Kits.Root.Steps
open FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Proof.Sound
open Outers.Own (only)
open scoped Classical
variable {K : Kits} {Y : K.Outers} {compare : Twinned Y} {R : K.Root} {P : R.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)}
variable (compare P key index) in
def allKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (pins compare P key index).linking.argument.Keys :=
  CommitAndProve.Preprocessing.Argument.Keys.withCommitKeys (A := (pins compare P key index).argument) ((pins compare P key index).keys ((ahead compare P key index).keys (Proof.keys Y.seals _ key index endRule made.1) (commitKeys Y made.2)))
theorem index_eq : (pins compare P key index).linking.argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys compare P key index made)) := by
  simp only [CommitAndProve.Preprocessing.Linking.argument, Pins.argument, CommitKeys.argument, sealedBy, ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem index_run (f) : (pins compare P key index).linking.argument.index.run f = .pure (some (allKeys compare P key index (index.evaluate (endRule.on f), fun kit => (Y.outer kit).make.evaluate (endRule.on f)))) := by
  rw [index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind, Once.Proof.both_eq, Outers.Proof.make_eq]; rfl
/-- At honest seals, steps 5 and 7 on one kit's files are step 7 under the packed seals. -/
theorem atKeys (hash : Hash) (made once) (name : Key) : let h := endRule.on hash; let kit := (key name).1.1; let mode := (key name).1.2; let A := (pins compare P key index).linking.argument; let keys := allKeys compare P key index (made, once)
    (Y.outer kit).Honest h (once kit) → Check.at h ((Y.outer kit).inner.take (mode, (made name).tag) (made name).sealed) = some () → ∀ root masters (part : KitFiles) file (link : Option (Kits.Proof.Links K)) request proof,
    let π : A.Proof := .inr (link.map (·, ()), (part, file), proof)
    let said := (decides (checkUnderSeals compare (key name) (((made name).tag, (Y.outer kit).pack mode (made name).sealed (once kit)), (once kit false).tag, (once kit false).sealed) root masters (part, file) (Keyed.Top.linkAt kit link) request proof)).run hash
    (A.verify (keys.2 name).2 root masters (some request) π).run hash = said ∧ (A.acceptsAll keys root masters (name, (only kit part, only kit { part with file }), some request, π)).run hash = said := by
  intro h kit mode A keys honest taken root masters part file link request proof π said
  let vk : OwnKey Y := (⟨(key name, (made name).tag, (made name).sealed), (Y.outer kit).keys (once kit)⟩, (once kit false).tag, (once kit false).sealed)
  have e : (link.map (·, ())).map (·.1) = link := by cases link <;> rfl
  have last : (A.verify (keys.2 name).2 root masters (some request) π).run hash = PMF.pure (Check.at h (checkOwn compare vk root masters (part, file) (Keyed.Top.linkAt kit link) request proof)).isSome := by
    have := run_verify (compare := compare) (P := P) (key := key) (index := index) hash keys.1 vk root masters request (link.map (·, ())) ((part, file), proof)
    rw [e] at this; exact this
  have same := own_iff_underSeals (compare := compare) (vk := vk) (root := root) (masters := masters) (x := (part, file)) (link := Keyed.Top.linkAt kit link) (request := request) (proof := proof) taken (honest.own (_, _) _ taken)
  refine ⟨last.trans (.trans (congrArg PMF.pure (Bool.eq_iff_iff.2 (isSome_unit.trans (same.trans isSome_unit.symm)))) (run_decides ..).symm),
    (run_acceptsAll (A := A) hash (run_decides ..) (run_decides ..) last).trans (.trans (congrArg PMF.pure (Bool.eq_iff_iff.2 ?_)) (run_decides ..).symm)⟩
  simp only [Bool.and_eq_true, isSome_unit]
  refine .trans (and_iff_right_of_imp fun yes => ?_) same
  obtain ⟨a, ⟨b, c⟩, -⟩ := own_iff.1 yes
  exact ⟨Outers.Own.Proof.only_iff.2 (part_iff.2 ⟨a, b⟩), Outers.Own.Proof.only_iff.2 c⟩
theorem atNamed (hash : Hash) (rows safeguards inner count) : let A := (namedPinned compare P key index rows safeguards inner count).linking.argument; let h := endRule.on hash; let once kit := (Y.outer kit).make.evaluate h
    ∃ keys, A.index.run hash = .pure (some keys) ∧ ∀ name, let kit := (key name).1.1; let mode := (key name).1.2; let made := index.evaluate h name
    (Y.outer kit).Honest h (once kit) → Check.at h ((Y.outer kit).inner.take (mode, made.tag) made.sealed) = some () → ∀ (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option (Kits.Proof.Links K)) request proof,
    let π : A.Proof := .inr (link.map (·, ()), (part, file), proof)
    let said := (decides (checkUnderSeals compare (key name) ((made.tag, (Y.outer kit).pack mode made.sealed (once kit)), (once kit false).tag, (once kit false).sealed) root masters (part, file) (Keyed.Top.linkAt kit link) request proof)).run hash
    (A.verify (keys.2 name).2 root masters (some request) π).run hash = said ∧ (A.acceptsAll keys root masters (name, (only kit part, only kit { part with file }), some request, π)).run hash = said :=
  ⟨_, index_run hash, atKeys (compare := compare) (P := P) (key := key) (index := index) hash (index.evaluate (endRule.on hash)) fun kit => (Y.outer kit).make.evaluate (endRule.on hash)⟩
end KL.Keyed.Kits.Root.Steps
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Kits.Outers.Own (only)
open Kits.Root (KitFiles)
attribute [local irreducible] blake2b in
theorem atPinned [Lifetime] {T : Tree} (formed : T.beside.FormedOnce) {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (rule : T.Rule) (standIn) : let A := (pinned key rule standIn).linking.argument; let h := endRule.on blake2b
    let once kit := (T.sets kit).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name, let kit := (key name).1.1; let setup := (T.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      ∀ (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option ((Fin (T.last + 1) → Bytes × Bytes) × (Fin (T.last + 1) → Bytes × Bytes))) request proof,
      let π : A.Proof := .inr (link.map (·, ()), (part, file), proof)
      let said := (decides (Kits.Root.checkUnderSeals (Y := Beside.outers T.beside) T.under.twinOnce (key name) ((made.tag, (T.sets kit).outer.pack (key name).1.2 made.sealed (once kit)), stampsOf (once kit) false) root masters (part, file) (Top.linkAt kit link) request proof)).run blake2b
      (A.verify (keys.2 name).2 root masters (some request) π).run blake2b = said ∧
      (A.acceptsAll keys root masters (name, (only (K := Beside.tagged T.beside) kit part, only (K := Beside.tagged T.beside) kit { part with file }), some request, π)).run blake2b = said := by
  unfold pinned; intro A h once
  let Y := Beside.outers T.beside; let I := Beside.index T.beside (Beside.roomOf key)
  obtain ⟨keys, run, k⟩ := Kits.Root.Steps.atNamed (compare := T.under.twinOnce) (Y := Y) (R := T.rooted) (P := rule.providers) (key := key) (index := I) blake2b T.extractor (Beside.someSafeguards T.beside) (Ring.onceInner standIn) Lifetime.turns
  refine ⟨keys, run, fun name => ?_⟩
  intro kit setup made root masters part file link request proof
  replace k := k name (Beside.onceHonest formed h kit).1 (Beside.index_honest (fun i => (formed i).1) (Beside.roomOf key) h name (key name).1.2.2).taken root masters part file link request proof
  rw [← show I.evaluate h name = made from Beside.at_index ..]
  exact k
end KL.Keyed.Tree
namespace KL.Keyed.UnderRoot.Pinned.Proof
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme CheatsAtMost)
open Keyed.Top (cutAtHeads proofOfFiles)
open Keyed.Kits.Outers.Own (only modelDigest masterDigest)
open Keyed.Kits.Root (KitFiles)
open OneSetup (Pinned)
open SeveralKits (Par)
open Quick.Run (L)
open scoped ENNReal Classical
open Keyed.Proof.Sound
attribute [local irreducible] blake2b
variable [Lifetime] {copies : ℕ} {pp : PublicParameters} (passes : Once.Passes copies pp)
theorem twin_iff {kit root own bond stamp} : (passes.toPasses.tree.under.twinOnce kit root own (bond, stamp)).evaluate (endRule.on blake2b) = true ↔ TwinPasses passes kit root own bond stamp := by
  rw [TwinPasses, Sets.UnderRoot.twinOnce_eq]
theorem underSeals_eq_program [reads : SlotsRead] (kit : pp.kits.Kit) (room) {root masters : List Commitment} {tag sealed own bytes shared} {links : Option (ByteArray × ByteArray)} {clients : List Client} {evidence answer}
    (k : Final.Once.Answer ((pp.kits.kit kit).room room) tag sealed own (masterDigest (K := Beside.tagged passes.toPasses.tree.beside) masters (pp.guardOf kit)) bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer)
    {places} (read : ((pp.kits.kit kit).room room).readPlaces bytes = some places) {client : ℕ} {scoreClass : Fin 42} {words reply file} (at' : clients[client]? = some (scoreClass.1 :: words, reply, file))
    (fit : ((pp.kits.kit kit).room room).WellFormed (scoreClass :: words) reply) {bits : Option ℕ} (some' : bits.isSome → reads.all = false) (bond stamp) :
    (underSeals passes root masters (((tag, L sealed), stamp), (⟨kit, room, places⟩, scoreClass), (⟨own, L shared.weights, bond⟩, L shared.guardWeights), (cutAtHeads ((pp.kits.kit kit).room 0) own own shared links).2.2,
        ⟨words, reply, bits⟩, { proofOfFiles shared file with evidence := evidence.map L })).run blake2b =
      PMF.pure (decide (TwinPasses passes kit (modelDigest root) own bond stamp ∧ answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) := by
  let T := passes.toPasses.tree; have formed := passes.formedOnce.2.1 kit
  let d := masterDigest (K := Beside.tagged T.beside) masters (pp.guardOf kit)
  refine (run_decides ..).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 (isSome_unit.trans (.trans ?_ decide_eq_true_iff.symm))))
  refine (Kits.Root.Steps.underSeals_iff (K := Beside.tagged T.beside) (Y := Beside.outers T.beside) (fun _ => rfl)).trans (and_congr (twin_iff passes) ?_)
  have cuts : (Kits.Outers.Own.modelOf (K := Beside.tagged T.beside) kit [own] (L shared.weights), Kits.Outers.Own.safeguardOf (K := Beside.tagged T.beside) kit masters (L shared.guardWeights), (cutAtHeads ((pp.kits.kit kit).room 0) own own shared links).2.2) =
    cutAtHeads ((T.beside.sets kit).setup 0) own d shared links := rfl
  refine (Keyed.Once.Kits.Proof.joined_iff formed).trans (.trans (and_iff_right_of_imp (Keyed.Once.Kits.Proof.cut_ofAccepts formed cuts)) ?_)
  exact Keyed.Once.Kits.Proof.answered k read at' fit some' cuts rfl rfl
theorem yes_isInTheGame [SlotsRead] (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp tag sealed bytes shared links} {clients : List Client} {evidence answer}
    (tied : TwinPasses passes kit c.1 own bond stamp) (answers : Final.Once.Answer ((pp.kits.kit kit).room room) tag sealed own (c.2 (pp.guardOf kit)) bytes shared links clients evidence answer)
    {i : ℕ} {client} (asks : clients[i]? = some client) (yes : answer.1.getD i false = true) :
    ∃ places ∈ ((pp.kits.kit kit).room room).readPlaces bytes, ∀ log, RightOnDigests passes c log kit room client answer ∨ passes.toPasses.tree.WrongOnDigests (endRule.on blake2b) c log
      ⟨kit, (own, bond, stamp), .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, shared.files (c.2 (pp.guardOf kit)) client.2.2, links.files), evidence.map L)⟩ := by
  obtain ⟨places, read, checked, bits⟩ := Own.Proof.atRoom (rooms := passes.toPasses.tree.beside.sets kit) (passes.formedOnce.2.1 kit) (room := room) answers asks yes
  exact ⟨places, read, fun log => (em _).imp_right fun wrong => ⟨(twin_iff passes).2 tied, ⟨rfl, checked⟩, fun ⟨r, m, g, m', valid, verdict⟩ =>
    wrong ⟨r, m, g, m', fun w of => ⟨valid w of, fun v shown => verdict v (bits _ v shown) w of⟩⟩⟩⟩
omit [Lifetime] passes in
/-- Behind the checks of the texts, a twin's check reads the weights' side of the plan alone. -/
theorem anyRoom {R : Bond.Root} {T T' : Papers} {Y Y' U proof} (same : T.model = T'.model) (a : (R.ahead T Y false ()).isSome) (b : (R.ahead T' Y' false ()).isSome) : R.checkOnce T Y false U proof = R.checkOnce T' Y' false U proof := by
  unfold Bond.Root.checkOnce Bond.Root.bitCheckOnce; rw [a, b]
  cases T; cases T'; cases same; rfl
attribute [local irreducible] readKept writeKept Entry.noteOf Hash.blake in
open KL.Main KL.Bond KL.Cards KL.Paths in
theorem twinPasses_iff_program (kit : pp.kits.Kit) (room) {pin pin' texts texts' statement tokens head stamp} (read : ((pp.kits.kit kit).room room).Read pin texts statement tokens) :
    let R := pp.twins.root (pp.twinOf kit); (∀ B, Main.papers texts' = .ok (B, true) → Bond.rootOf B (Main.laidOf texts').1 R.proofs = R) →
    ∀ kept ∈ Bond.keepTold statement tokens R.proofs pin pin' texts texts' head, ∀ out ∈ Bond.sealing (Hash.blake false kept) kept stamp,
      ∃ tag : Tag, (((pp.kits.kit kit).room room).kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧ ∀ log root own (files : Cards.Rooted.Files),
        Bond.exit (Bond.onKept false log root own files (Hash.blake false out) out) ((Entry.noteOf out).endsWith ". ") ≠ 1 ↔ TwinPasses passes kit root own (files.given false root own) (tag, (L stamp).drop 64) := by
  intro R is kept m out seals
  let T := passes.toPasses.tree; let first := (T.sets kit).setup (T.under.room kit); let setup := (T.sets kit).setup room
  replace read : setup.Read pin texts statement tokens := read
  have alike : setup.schedules.model = first.schedules.model := ((T.sets kit).alike room).programs.1
  have indexed : first.kernel.hasIndex false = setup.kernel.hasIndex false := congrArg (·.part.near.isSome) alike.symm
  have each log root own (files : Cards.Rooted.Files) : ∃ tag : Tag, (setup.kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧
      Bond.onKept false log root own files (Hash.blake false out) out = (T.under.twinOnce kit root own (files.given false root own, tag, (L stamp).drop 64)).evaluate (endRule.on blake2b) := by
    obtain ⟨keeps, -⟩ := Bond.keepTold_eq _ _ _ _ _ _ _ m
    unfold Bond.keep at keeps
    obtain e | ⟨-, -, T', B, b, d, -, -, -, e⟩ := Bond.onTexts_eq false statement tokens R.proofs pin pin' texts texts' none _ <;> rw [e] at keeps; · cases keeps
    cases read.read.1.symm.trans b; rw [read.read.2, is B d] at keeps
    simp only [keepOn, Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at keeps
    obtain ⟨K, ahead, r, rfl⟩ := keeps
    obtain ⟨tag, tagged, same⟩ := Bond.onSealed_eq ahead r seals first.kernel.bareKinds id log root own files
    rw [anyRoom alike (Option.isSome_of_mem ahead) (T.under.taken kit)] at same
    exact ⟨tag, tagged, same.trans (T.under.twinOnce_eq kit root own (files.given false root own, tag, (L stamp).drop 64) blake2b)⟩
  obtain ⟨tag, tagged, -⟩ := each false default default ⟨by constructor <;> exact .empty, (none, none), default, []⟩
  refine ⟨tag, tagged, fun log root own files => ?_⟩
  obtain ⟨tag', tagged', same⟩ := each log root own files
  have e : T.under.twinOnce kit root own (files.given false root own, tag', (L stamp).drop 64) = T.under.twinOnce kit root own (files.given false root own, tag, (L stamp).drop 64) := by
    by_cases has : setup.kernel.hasIndex false
    · rw [show tag' = tag from Subtype.ext ((tagged' has).trans (tagged has).symm)]
    exact Tree.twinOnce_bare (indexed ▸ has) ..
  rw [same, e, ← twin_iff]
  generalize DeterministicOracleAlgorithm.evaluate _ _ = said
  have exits : ∀ a b, Bond.exit a b ≠ 1 ↔ a = true := by decide
  exact exits ..
section
open KL.Main KL.Hash
attribute [local irreducible] Entry.keep Entry.opening Entry.holding Entry.held Entry.sealingAll onSealed onSealedHeld blake Entry.noteOf Final.Once.Answer in
theorem pair_isInTheGame [SlotsRead] (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp} (tied : TwinPasses passes kit c.1 own bond stamp) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    let InTheGame (tag : Tag) (oneTime : Shared) (links batch) (bytes : Option ByteArray) (clients : List Client) (evidence : List ByteArray) (answer : Entry.Said) : Prop :=
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kits.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes c trace kit room client answer ∨
        passes.toPasses.tree.WrongOnDigests (endRule.on blake2b) c trace ⟨kit, (own, bond, stamp), .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told client.2.2, Links.files links), evidence.map L)⟩
    (∃ tag, ((pp.kits.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log oneTime links batch bytes clients evidence,
      InTheGame tag oneTime links batch bytes clients evidence (onSealed log (Entry.opening given log own told oneTime links build (blake false out) out) batch bytes clients evidence)) ∧
    ∀ {file givenAtHold logAtHold oneTime links heads held}, heads ∈ Entry.holding givenAtHold logAtHold own told oneTime links build (blake false file) file → Reached build file heads (own, told) out held →
      ∃ tag, ((pp.kits.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch bytes clients evidence,
        InTheGame tag oneTime links batch bytes clients evidence (onSealedHeld log (Entry.held given own told build (blake false held) held) batch bytes clients evidence) := by
  intro told InTheGame
  have no {tag oneTime links batch bytes clients evidence} : InTheGame tag oneTime links batch bytes clients evidence (Entry.no clients) := fun i client _ yes => by simp [Entry.no, List.getD_eq_getElem?_getD] at yes
  refine ⟨?_, fun holds road => ?_⟩
  · obtain ⟨_, _, _, _, r, k⟩ := keeps
    obtain ⟨_, r', e, -, tag, named, y⟩ := Final.Once.sealedAndHeld_eq_verifier k seals; obtain rfl := Final.Proof.sameSetup r r' e
    refine ⟨tag, named, fun given log oneTime links batch bytes clients evidence => ?_⟩
    have k := (y log own told oneTime links).1 given batch bytes clients evidence
    split at k; · exact fun i client asks yes => yes_isInTheGame passes c kit room tied k asks yes
    dsimp only at k; rw [k]; exact no
  obtain ⟨-, tag, named, k⟩ := Final.Once.joined_playsTheGames (commitments := (own, told)) holds _ keeps sealed out seals _ road
  refine ⟨tag, named, fun given log batch bytes clients evidence => ?_⟩
  have k := k given log batch bytes evidence clients
  split at k; · exact fun i client asks yes => yes_isInTheGame passes c kit room tied k asks yes
  dsimp only at k; rw [k]; exact no
attribute [local irreducible] Entry.committing Entry.committingBase Entry.split Entry.sealingAll blake Entry.noteOf in
theorem commit_isInTheGame (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else own
    (guard = false → TwinPasses passes kit c.1 own bond stamp) →
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part mine d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, mine) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest mine digest' otherPart file) → ∀ trace, let T := passes.toPasses.tree
      let once := Keyed.Once.Proof.unpack ((pp.kits.kit kit).room 0).kernel ((pp.kits.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((T.beside.sets kit).safeguardExtractor told trace).isSome else (T.extractor c.1 trace).isSome) = true ∨ T.WrongOnDigests (endRule.on blake2b) c trace ⟨kit, (own, bond, stamp), .inl (once, guard, L file)⟩ := by
  intro told tied yes trace
  have k := Own.Proof.committed (rooms := passes.toPasses.tree.beside.sets kit) (room := room) (passes.formedOnce.2.1 kit) fun places => yes.elim (fun ⟨_, yes⟩ => Final.Once.commit_atTheProgram keeps seals yes places)
    fun ⟨_, _, _, _, _, _, _, _, _, a, b, apart, yes⟩ => (Final.Once.commitOnABase_atTheProgram keeps seals a b apart yes places).2
  refine (em _).imp_right fun no => ?_
  cases guard
  · exact ⟨(twin_iff passes).2 (tied rfl), k, Option.not_isSome_iff_eq_none.1 no⟩
  · exact ⟨k, Option.not_isSome_iff_eq_none.1 no⟩
end
theorem acceptsAll_eq_underSeals (rule : Rule copies) : let own := keyed passes.toPasses (rule pp passes.toPasses); let A := own.linking.argument
    let rooms kit := (passes.each kit).rooms; let once kit := (rooms kit).outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.kits.Kit) room, ∃ first, let made := (((pp.kits.kit kit).room room).sealing.make first).evaluate (endRule.on blake2b)
      ∀ places (scoreClass : Fin 42) (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option ((pp.kits.Kit → Bytes × Bytes) × (pp.kits.Kit → Bytes × Bytes))) request proof,
      let name : pp.kits.Key := (⟨kit, room, places⟩, scoreClass); let π : A.Proof := .inr (link.map (·, ()), (part, file), proof)
      let said := (underSeals passes root masters (((made.tag, (rooms kit).outer.pack ⟨room, places⟩ made.sealed (once kit)), stampsOf (once kit) false), name, (part, file), Top.linkAt kit link, request, proof)).run blake2b
      (A.verify (keys.2 name).2 root masters (some request) π).run blake2b = said ∧
      (A.acceptsAll keys root masters (name, (only (K := Beside.tagged passes.toPasses.tree.beside) kit part, only (K := Beside.tagged passes.toPasses.tree.beside) kit { part with file }), some request, π)).run blake2b = said := by
  intro own A rooms once
  obtain ⟨keys, a, b⟩ := Tree.atPinned (T := passes.toPasses.tree) passes.formedOnce.2.1 pp.kits.key (rule pp passes.toPasses) passes.toPasses.standIn
  exact ⟨dif_pos passes, keys, a, fun kit room => ⟨(Final.Proof.facts ((rooms kit).setup room)).2.1.some, fun places scoreClass => b (⟨kit, room, places⟩, scoreClass)⟩⟩
end KL.Keyed.UnderRoot.Pinned.Proof
