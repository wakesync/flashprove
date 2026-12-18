-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootTop.lean: the single theorem for kits under one root, with a key for each commitment. The steps are KL/KeyedOnceRootSystem and KeyedOnceRootGrove, the check is KL/KeyedOnceRootPlanned, the scheme is KL/KeyedOnceRoot.
The limits at the head of KL/KeyedRootTop hold, but for the counts below. Further limits:
- The indexer also commits to the index of each kit's one-time programs. Step 5 opens it under the seal in the key, links open none, and each twin reads its kit's file under the same tag and seal. The commit keys hold no word or tree of an index; the provider makes the indexes again to open them.
- The root's program and the twins' batches have no index: the verifier of a twin still holds their circuits. The check refuses a root with an index.
- All rooms have the form that keys ask, also of the one-time programs (AllFormedOnce); on each side all kits have an index or none.
- Twice the kits and the masters of safeguards are at most 35 together (11 kits with safeguards of their own), one less than under the batches' keys alone. The errors are the same.
- All four properties speak of the indexer's seals; there is no form under other seals. -/
import KL.KeyedOnceRoot
import KL.KeyedOnceRootTies
import KL.KeyedRootTop
noncomputable section
namespace KL.Keyed.UnderRoot.Once
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Keyed.Top (atKit cutAtHeads proofOfFiles)
open Keyed.Kits.Root (ofKits)
open Keyed.Once (OnceAccepts)
open Keyed.Once.Kits (PassUnder)
open OneSetup (Pinned)
open Quick.Run (L)
open scoped ENNReal Classical
variable [Lifetime] {copies : ℕ}
open Klp.Rooms in
/-- **Not empty, if a group passes.** As UnderRoot.notEmpty_underRoot, behind klv's seal of all indexes. Further premises: on each side all kits have an index or none, the files that name the indexes don't collide, and the root has no index (klo seal takes no other). -/
theorem notEmpty_underRoot : Nonempty (Rule copies) ∧ ∀ {G : Group} (yes : G.Checked), yes.rooted.Level → G.Apart → ∀ (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count),
    (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ (∀ e, G.twins.rootOf e = root) → (∀ kit, ListsAll ((G.sets kit).setup 0) (G.twins.root (twinOf kit))) →
    (let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, Bridge.hexDigest (bytes kit) = Bridge.hexDigest (bytes 0) → bytes kit = bytes 0) →
    (∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame) →
    (Sets.Kept G.sets ∧ ∀ under : Sets.UnderRoot G.sets, (∀ kit, under.room kit = 0 ∧ under.root kit = G.twins.root (twinOf kit)) → under.Kept) → (∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAllAs build) →
    (∀ kit guard, ((G.sets kit).setup 0).kernel.hasIndex guard = ((G.sets 0).setup 0).kernel.hasIndex guard) → Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((G.sets kit).setup room).onceDigested} →
    (∀ kit, (G.twins.root (twinOf kit)).papers.guard.part.near = none) →
    ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 35 → ∀ (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String),
    (∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i)) →
    ∀ {requests links turns : ℕ}, (∀ kit, G.budget kit = ⟨links, requests⟩) → 1 ≤ requests ∧ requests ≤ turns ∧ turns * (G.last + 1) ≤ Lifetime.turns →
    let pp := ofGroup G guards root twinOf pinned spec parameters requests links turns
    Passes ((G.last + 1) * (links + 1)) pp ∧ ((Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ rows safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) rows safeguards request ∧ (¬G.first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) rows safeguards request := by
  refine ⟨rulesExist, fun yes level apart guards root twinOf twins all noCollision frame kept sealed alike apart' bare few pinned spec parameters read _ _ _ budget counts => ?_⟩
  exact ((UnderRoot.notEmpty_underRoot (copies := 0)).2 yes level apart guards root twinOf twins all noCollision frame kept (fun kit room => (sealed kit room).imp fun _ => .inl) ⟨few.1, few.2.trans (by norm_num)⟩ pinned spec parameters read budget counts).imp_left
    fun passes => passes_ofSealed passes sealed alike apart' bare few.2
variable {pp : PublicParameters} (passes : Passes copies pp)
/-- **The verifier.** With BLAKE2b for the oracle each room and each one-time program has one seal with its tag, and steps 5 and 7 say yes just if the safeguards' digests agree, the one-time files and links of all kits pass alone under their keys, all twins pass, and OnceAccepts holds at the key's room. -/
theorem acceptsAll_eq_onceVerifier_underRoot (rule : Rule copies) : let own := keyed passes.toPasses (rule pp passes.toPasses); let A := own.linking.argument
    let rooms kit := (passes.each kit).rooms; let once kit := (rooms kit).outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.kits.Kit) room, ∃ first, let files := (pp.kits.kit kit).room room; let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ places (scoreClass : Fin 42) model safeguard link request proof,
      (A.acceptsAll keys model.1 safeguard.1 ((⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide ((∀ other, (safeguard.1.2 other).1 = (safeguard.1.2 (pp.keeper (pp.guardOf other))).1 ∧
            PassUnder ((pp.kits.kit other).room 0) (once other) (atKit other (ofKits model)) (atKit other (ofKits safeguard)) (Top.linkAt other link) ∧ passes.toPasses.tree.TwinPassesOnce (stampsOf (once other) false) model other) ∧
          OnceAccepts files places made.tag ((rooms kit).outer.pack ⟨room, places⟩ made.sealed (once kit)) scoreClass (atKit kit (ofKits model)) (atKit kit (ofKits safeguard)) (Top.linkAt kit link) request proof)) := by
  intro own A rooms once
  obtain ⟨keys, a, b⟩ := Tree.atKeyOnce (T := passes.toPasses.tree) passes.formedOnce.2.1 pp.kits.key (rule pp passes.toPasses) passes.toPasses.standIn
  exact ⟨dif_pos passes, keys, a, fun kit room => ⟨(Final.Proof.facts ((rooms kit).setup room)).2.1.some, fun places scoreClass => b (⟨kit, room, places⟩, scoreClass)⟩⟩
/-- **The program klo.** Behind its keep on the texts of room 0 and of the root, and its seal on the stamp of the weights' index, an exit code other than 1 on first copies gives step 5's check of that twin. The converse isn't stated here. -/
theorem twinPasses_ofProgram {model kit shared receipt report} (holds : Tree.Holds model kit shared receipt report) {pin pin' texts texts' statement tokens log head stamp} (read : ((pp.kits.kit kit).room 0).Read pin texts statement tokens)
    {tag : Tag} {sealed : Bytes} (stamped : ((pp.kits.kit kit).room 0).kernel.hasIndex false → L stamp = tag.1 ++ sealed) :
    let root := pp.twins.root (pp.twinOf kit); (∀ B, Main.papers texts' = .ok (B, true) → Bond.rootOf B (Main.laidOf texts').1 root.proofs = root) →
    ∀ kept ∈ Bond.keepTold statement tokens root.proofs pin pin' texts texts' head, ∀ out ∈ Bond.sealing (Hash.blake false kept) kept stamp,
      Bond.exit (Bond.onKept false log model.1.1.1 (model.1.2 kit).1 (Tree.kloFiles Bond.zeroRequest shared receipt report) (Hash.blake false out) out) ((Entry.noteOf out).endsWith ". ") ≠ 1 →
      passes.toPasses.tree.TwinPassesOnce (tag, sealed) model kit := fun is kept a out b yes =>
  Tree.twinPassesOnce_ofKlo (T := passes.toPasses.tree) holds stamped is (((Final.Once.twinExits ((passes.each kit).rooms.setup 0) pin' texts' _ _ _ _ stamp read log head).1 kept a out b).1 yes)
/-- **The program klv pair**, behind klv seal on the indexer's seals, with the twins among the premises. -/
theorem acceptsAll_eq_program_underRoot [reads : SlotsRead] (rule : Rule copies) : let A := (keyed passes.toPasses (rule pp passes.toPasses)).linking.argument
    let rooms kit := (passes.each kit).rooms; let once kit := (rooms kit).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.kits.Kit) room, let files := (pp.kits.kit kit).room room; ∃ first, ∀ sealed tag, files.OnceTags (L sealed) tag →
      ∀ commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) (clients : List Client) evidence answer,
      Final.Once.Answer files tag sealed commitment safeguardCommitment bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer → ∀ places ∈ files.readPlaces bytes,
      L sealed = (rooms kit).outer.pack ⟨room, places⟩ ((files.sealing.make first).evaluate (endRule.on blake2b)).sealed (once kit) →
      ∀ (client : ℕ) (scoreClass : Fin 42) words reply file, clients[client]? = some (scoreClass.1 :: words, reply, file) → files.WellFormed (scoreClass :: words) reply → ∀ bits : Option ℕ, (bits.isSome → reads.all = false) →
      ∀ model safeguard link, (atKit kit (ofKits model), atKit kit (ofKits safeguard), Top.linkAt kit link) = cutAtHeads ((pp.kits.kit kit).room 0) commitment safeguardCommitment shared links →
      (∀ other, (safeguard.1.2 other).1 = (safeguard.1.2 (pp.keeper (pp.guardOf other))).1 ∧
        PassUnder ((pp.kits.kit other).room 0) (once other) (atKit other (ofKits model)) (atKit other (ofKits safeguard)) (Top.linkAt other link) ∧ passes.toPasses.tree.TwinPassesOnce (stampsOf (once other) false) model other) →
      (A.acceptsAll keys model.1 safeguard.1 ((⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some ⟨words, reply, bits⟩, .inr (link, { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b =
        PMF.pure (decide (answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) := by
  intro A rooms once
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier_underRoot passes rule
  refine ⟨keys, a, fun kit room => (b kit room).imp fun first b sealed tag named c c' bytes shared links clients evidence answer k places read honest i scoreClass words reply file client fit bits some' model safeguard link cuts all =>
    (b ..).trans (congrArg PMF.pure (decide_eq_decide.2 ((and_iff_right all).trans ?_)))⟩
  let files := (pp.kits.kit kit).room room
  have taken : files.sealing.Honest (endRule.on blake2b) ((files.sealing.make first).evaluate _) places := Guarded.Formed.honest (passes.formed kit room).1 ..
  have own : (L sealed).take files.kernel.ownLength = ((files.sealing.make first).evaluate (endRule.on blake2b)).sealed :=
    (congrArg (List.take _) (honest.trans (List.append_assoc ..))).trans (List.take_left' (Guarded.unseals_length taken.taken))
  exact Keyed.Once.Kits.Proof.answered k read client fit some' cuts (Indexed.Proof.tagged taken.taken (own ▸ named)).symm honest.symm
omit passes
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator_underRoot (passes : pp.Passes copies) (rule other : passes.tree.Rule) : let S := (keyed passes rule).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Tree.anyProviders (Y := Beside.outers passes.tree.beside) pp.kits.key rule.providers other.providers ..
omit [Lifetime] in
/-- **The provider is the service of the ring under all keys** (Ring.Rules.onceService) after its first step, without the steps that add openings, pick rooms and score requests, and it starts as the two commitments do. Its weights have the tensors of the rows.
Any rule of the kits, with any weights that are paired with the rows, is part of a rule. -/
theorem provider_isTheService_underRoot {T : Tree} : (∀ (rule : T.Rule) made rows safeguards, let rules := rule.rules rows safeguards; let t := Final.Ring.tagsOf made
      ((rule.providers.at made).whole (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.moreAt made) rows safeguards = Final.Ring.taggedBesides (rule.secrets rows safeguards) (rules.proversAt t) (rules.filesAt t) ∧
      Keyed.Kits.Root.Starts (rule.providers.at made) (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.moreAt made)) ∧ T.Of rows (rule.weights rows)) ∧
    ∀ (kits : Beside.Rule T.beside) (weights : T.Model → T.beside.Weights), (∀ rows, Bond.Equal T.papers.pairs ((weights rows).1 0).1 rows.1.1) → ∃ rule : T.Rule, rule.kits = kits ∧ rule.weights = weights :=
  ⟨fun rule made rows safeguards => ⟨⟨rule.wholeAt_isRing made rows safeguards, Tree.startsAt rule made⟩, rule.of rows⟩, Tree.rules⟩
end KL.Keyed.UnderRoot.Once
