-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootTop.lean: the single theorem for kits under one root, for clients who pin the root's digest and their safeguard's, and read one kit and its twin. The steps are KL/KeyedGPins and KeyedGRootSystem, the scheme is KL/KeyedGRootScheme; inputs, planner, rules, relation and the indexer's check are those of KL/KeyedOnceRootTop.
The limits at the heads of KL/KeyedRootTop and KeyedOnceRootTop hold, but for those on what is named at once, on who reads all kits, on other seals and on the errors of binding and soundness. Further limits:
- The model's commitment is the root's digest alone, and that of the safeguards a digest for each master. The cheater names these first. A kit's digest of the weights, all heads, one-time files, twins, links, tags and seals come later, with a commit proof or a proof.
A client who takes the safeguards' digest from the proof isn't covered; it relies on 1 under a root.
- Each game has one answer: nothing here says that two proofs bring the same digest for a kit. Each is right for the root's rows, at this error each.
- The single theorem speaks of the indexer's seals; step 7 and the game on digests hold under any that pass. No program shows that a seal is the indexer's.
- Step 5 takes the files of some kit, and all given files must pass. Step 7 reads the key's kit alone: twin, link, both one-time files and the request. No other kit's file, twin, link or proof is read; the indexer's check still asks all kits' public files and plans.
A link isn't checked apart, so completeness says nothing of a link by itself, only of requests on it. No size is stated; klv hold checks one-time files once, and step 7 with each proof.
- The safeguards are extracted where some kit finds its own. On a master where none is found they are any, so the single theorem alone doesn't say that the key's safeguard was extracted; the game on digests does. Its binding speaks of opening all masters together; for one master see oneSafeguardBinds. The safeguards have no root.
- A cheater's twin is any that klo's check passes, with any request, on first or later copies, under any seal that passes. The honest provider shows the twins of its start alone: completeness and hiding cover sites and twins begun together under a secret root, under the indexer's seals, and no first program.
A root that was made earlier or by another party, and a site that is linked later, have soundness and binding here only if all keys were fixed ahead and pass the one check together (one frame, all tensors listed, the prover's plans), which no client runs; the root's maker counts as the cheater. They have neither completeness nor hiding. Sites checked apart aren't shown to share rows.
- klo's yes counts behind its keep beside any room of the kit, on texts that are those of the kit's root. A root of rows alone names no function.
- Binding and soundness have rootError: twice indexedError at one more query, and two more terms for collisions; about 2^-118.4, plus q / 2^127 and the collisions. The privacy error is that of KL/KeyedOnceRootTop. -/
import KL.KeyedGRootSound
import KL.KeyedGRootTies
import KL.KeyedGRootMet
import KL.KeyedGOwnBinds
noncomputable section
namespace KL.Keyed.UnderRoot.Pinned
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme CheatsAtMost)
open Keyed.Top (cutAtHeads proofOfFiles)
open Keyed.Kits.Outers.Own (only modelDigest masterDigest)
open Keyed.Kits.Root (KitFiles)
open OneSetup (Pinned)
open SeveralKits (Par)
open Quick.Run (L)
open scoped ENNReal Classical
/-- **The error in numbers**: q / 2^127, 3 / 2^120 (2^-118.4), and six times the term for collisions. -/
theorem rootError_le (queries : ℕ) : rootError queries ≤ queries / 2 ^ 127 + 3 / 2 ^ 120 + 6 * collisionError (queries + 1 + 2 ^ 55) := by
  have near : collisionError (queries + 2 ^ 55) ≤ collisionError (queries + 1 + 2 ^ 55) := by unfold collisionError; gcongr <;> omega
  have small : (2 * (1 / 2 ^ 128 + 47 / 2 ^ 125 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125) : ℝ≥0∞) ≤ 3 / 2 ^ 120 := by
    refine le_of_eq_of_le (b := up (2 * (1 / 2 ^ 128 + 47 / 2 ^ 125 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125))) (by simp [up, div_eq_mul_inv]) ((up_mono ?_).trans_eq (c := 3 / 2 ^ 120) (b := up (3 / 2 ^ 120)) (by simp [up, div_eq_mul_inv]))
    rw [← NNRat.cast_le (K := ℚ)]; norm_num
  have half : (2 * (queries / 2 ^ 128) : ℝ≥0∞) = queries / 2 ^ 127 := by
    rw [pow_succ' 2 127, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
  rw [rootError, indexedError, setupError, Nat.cast_add, Nat.cast_one, ENNReal.add_div, ← half]
  generalize collisionError (queries + 1 + 2 ^ 55) = c at near
  refine (add_le_add le_rfl (mul_le_mul_right near 2)).trans (le_of_eq_of_le (b := 2 * (queries / 2 ^ 128) + 2 * (1 / 2 ^ 128 + 47 / 2 ^ 125 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125) + 6 * c) (by ring) (by gcongr))
variable [Lifetime] {copies : ℕ}
theorem Proof.game {pp : PublicParameters} (passes : Once.Passes copies pp) : let T := passes.toPasses.tree
    OnDigests (Keyed.Once.both (Beside.index T.beside (Beside.roomOf pp.kits.key)) (Beside.outers T.beside).make) T.WrongOnDigests rootError :=
  Tree.onDigests (T := passes.toPasses.tree) passes.rooms passes.formedOnce passes.oneFrame passes.twinsKept passes.shaped passes.kept passes.fewer _
theorem Proof.secure {pp : PublicParameters} (passes : Once.Passes copies pp) (rule : passes.toPasses.tree.Rule) : (keyed passes.toPasses rule).Secure pp.relation pp.par.requests pp.par.links pp.par.turns 0
    (fun a b => rootError (a + b)) (fun a b => rootError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 := by
  have below := Once.secure passes rule
  rw [passes.toPasses.relation_eq] at below ⊢
  refine Tree.pinnedSecure (T := passes.toPasses.tree) passes.rooms passes.formedOnce passes.common pp.kits.key rule _ (Proof.game passes) passes.turns.1 below fun a b => le_add_right ?_
  generalize a + b = q; unfold indexedError collisionError; gcongr <;> omega
/-- The indexer gives keys just if its check passes. -/
theorem givesKeys_iff (planner) (rule : Rule copies) (pp) : ((scheme planner rule).argument pp).GivesKeys ↔ Once.Passes copies pp :=
  Named.ifPasses_givesKeys fun passes => Tree.pinnedGivesKeys (T := passes.toPasses.tree) (key := pp.kits.key) (rule := rule pp passes.toPasses) (standIn := passes.toPasses.standIn)
variable {pp : PublicParameters} (passes : Once.Passes copies pp)
/-- **The game on digests.** After the indexers the cheater names the root's digest and those of the safeguards. It then names a kit and brings its digest of the weights, twin, files, links, tags and seals. -/
theorem soundOnDigests : let T := passes.toPasses.tree
    OnDigests (Keyed.Once.both (Beside.index T.beside (Beside.roomOf pp.kits.key)) (Beside.outers T.beside).make) T.WrongOnDigests rootError := Proof.game passes
/-- **One safeguard's digest binds** by itself: it opens, under the commitment of any kit on that master, to what the kit extracts alone. -/
theorem oneSafeguardBinds : let J := passes.toPasses.tree.beside
    OnDigests (Keyed.Once.both (Beside.index J (Beside.roomOf pp.kits.key)) (Beside.outers J).make) (Beside.OpensOtherSafeguard J) indexedError :=
  (Beside.bindsOnDigests (J := passes.toPasses.tree.beside) passes.rooms passes.formedOnce _ (by have := Tree.Proof.masters (T := passes.toPasses.tree); have := passes.fewer; change pp.guards ≤ pp.last + 1 at *; show pp.guards ≤ 16; omega) passes.oneFrame).2
/-- **Step 7 alone is sound, under any seals that pass**, for the extractor of the single theorem. No commit proof is read beside what the proof brings. -/
theorem soundUnderAnySeals (rule : passes.toPasses.tree.Rule) : let own := keyed passes.toPasses rule
    CheatsAtMost own.argument own.extractor (fun _ => underSeals passes) (fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, pp.relation.holds x.2.1 r s x.2.2.2.2.1) fun a b => rootError (a + b) := by
  rw [passes.toPasses.relation_eq]
  exact Tree.pinnedUnderSeals (T := passes.toPasses.tree) passes.rooms passes.formedOnce passes.common pp.kits.key rule _ (Proof.game passes)
/-- **The program klv pair**, on any bytes for the seals, at any digest of the weights and the pinned digest of the kit's safeguard. Step 7 says yes just if the twin passes and klv pair says yes; with bits, in its mode that opens some slots. Nothing is asked of other kits. -/
theorem underSeals_eq_program [reads : SlotsRead] (kit : pp.kits.Kit) (room) {root masters : List Commitment} {tag sealed own bytes shared} {links : Option (ByteArray × ByteArray)} {clients : List Client} {evidence answer}
    (k : Final.Once.Answer ((pp.kits.kit kit).room room) tag sealed own (masterDigest (K := Beside.tagged passes.toPasses.tree.beside) masters (pp.guardOf kit)) bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer)
    {places} (read : ((pp.kits.kit kit).room room).readPlaces bytes = some places) {client : ℕ} {scoreClass : Fin 42} {words reply file} (at' : clients[client]? = some (scoreClass.1 :: words, reply, file))
    (fit : ((pp.kits.kit kit).room room).WellFormed (scoreClass :: words) reply) {bits : Option ℕ} (some' : bits.isSome → reads.all = false) (bond stamp) :
    (underSeals passes root masters (((tag, L sealed), stamp), (⟨kit, room, places⟩, scoreClass), (⟨own, L shared.weights, bond⟩, L shared.guardWeights), (cutAtHeads ((pp.kits.kit kit).room 0) own own shared links).2.2,
        ⟨words, reply, bits⟩, { proofOfFiles shared file with evidence := evidence.map L })).run blake2b =
      PMF.pure (decide (TwinPasses passes kit (modelDigest root) own bond stamp ∧ answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) :=
  Proof.underSeals_eq_program passes kit room k read at' fit some' bond stamp
/-- **The program klo**, behind its keep on the texts of any room of the kit and of the kit's root, and its seal on any stamp. On any files klo kept exits 0 or 2 just if the twin passes under that stamp, where it answers at all; 2 is a root of rows alone. Not on the small file for twins, nor beside klv visit. -/
theorem twinPasses_iff_program (kit : pp.kits.Kit) (room) {pin pin' texts texts' statement tokens head stamp} (read : ((pp.kits.kit kit).room room).Read pin texts statement tokens) :
    let R := pp.twins.root (pp.twinOf kit); (∀ B, Main.papers texts' = .ok (B, true) → Bond.rootOf B (Main.laidOf texts').1 R.proofs = R) →
    ∀ kept ∈ Bond.keepTold statement tokens R.proofs pin pin' texts texts' head, ∀ out ∈ Bond.sealing (Hash.blake false kept) kept stamp,
      ∃ tag : Tag, (((pp.kits.kit kit).room room).kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧ ∀ log root own (files : Cards.Rooted.Files),
        Bond.exit (Bond.onKept false log root own files (Hash.blake false out) out) ((Entry.noteOf out).endsWith ". ") ≠ 1 ↔ TwinPasses passes kit root own (files.given false root own) (tag, (L stamp).drop 64) :=
  Proof.twinPasses_iff_program passes kit room read
/-- **Both programs play the game on digests.** If the twin passes and klv's answer at a room is yes for a client, on any digest of the weights, seals, places and links and in either mode of the bit check, then these files win the game at BLAKE2b, or request and printed bits are right for the root's rows. -/
theorem yes_isInTheGame [SlotsRead] (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp tag sealed bytes shared links} {clients : List Client} {evidence answer}
    (tied : TwinPasses passes kit c.1 own bond stamp) (answers : Final.Once.Answer ((pp.kits.kit kit).room room) tag sealed own (c.2 (pp.guardOf kit)) bytes shared links clients evidence answer)
    {i : ℕ} {client} (asks : clients[i]? = some client) (yes : answer.1.getD i false = true) :
    ∃ places ∈ ((pp.kits.kit kit).room room).readPlaces bytes, ∀ log, RightOnDigests passes c log kit room client answer ∨ passes.toPasses.tree.WrongOnDigests (endRule.on blake2b) c log
      ⟨kit, (own, bond, stamp), .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, shared.files (c.2 (pp.guardOf kit)) client.2.2, links.files), evidence.map L)⟩ :=
  Proof.yes_isInTheGame passes c kit room tied answers asks yes
section
open KL.Main KL.Hash
attribute [local irreducible] Entry.keep Entry.opening Entry.holding Entry.held Entry.sealingAll onSealed onSealedHeld blake Entry.noteOf Final.Once.Answer in
/-- **So does klv pair** beside a twin that passes, behind keep and seal on the kit's files: on the sealed file, and behind hold, with split and join or without (with join, short of two bases under one note). -/
theorem pair_isInTheGame [SlotsRead] (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp} (tied : TwinPasses passes kit c.1 own bond stamp) {build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : let told := c.2 (pp.guardOf kit)
    let InTheGame (tag : Tag) (oneTime : Shared) (links batch) (bytes : Option ByteArray) (clients : List Client) (evidence : List ByteArray) (answer : Entry.Said) : Prop :=
      ∀ (i : ℕ), ∀ client ∈ clients[i]?, answer.1.getD i false = true → ∃ places ∈ ((pp.kits.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace, RightOnDigests passes c trace kit room client answer ∨
        passes.toPasses.tree.WrongOnDigests (endRule.on blake2b) c trace ⟨kit, (own, bond, stamp), .inr (client.1, client.2.1, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told client.2.2, Links.files links), evidence.map L)⟩
    (∃ tag, ((pp.kits.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log oneTime links batch bytes clients evidence,
      InTheGame tag oneTime links batch bytes clients evidence (onSealed log (Entry.opening given log own told oneTime links build (blake false out) out) batch bytes clients evidence)) ∧
    ∀ {file givenAtHold logAtHold oneTime links heads held}, heads ∈ Entry.holding givenAtHold logAtHold own told oneTime links build (blake false file) file → Reached build file heads (own, told) out held →
      ∃ tag, ((pp.kits.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch bytes clients evidence,
        InTheGame tag oneTime links batch bytes clients evidence (onSealedHeld log (Entry.held given own told build (blake false held) held) batch bytes clients evidence) :=
  Proof.pair_isInTheGame passes c kit room tied keeps seals
attribute [local irreducible] Entry.committing Entry.committingBase Entry.split Entry.sealingAll blake Entry.noteOf in
/-- **And klv commit**, on the sealed file or on a base beside the room's own part (two bases must not have one note). After its yes on the weights, beside a twin that passes, the root gives rows; after its yes on the safeguard that is extracted; or the files win the game at BLAKE2b. -/
theorem commit_isInTheGame (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else own
    (guard = false → TwinPasses passes kit c.1 own bond stamp) →
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part mine d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, mine) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest mine digest' otherPart file) → ∀ trace, let T := passes.toPasses.tree
      let once := Keyed.Once.Proof.unpack ((pp.kits.kit kit).room 0).kernel ((pp.kits.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((T.beside.sets kit).safeguardExtractor told trace).isSome else (T.extractor c.1 trace).isSome) = true ∨ T.WrongOnDigests (endRule.on blake2b) c trace ⟨kit, (own, bond, stamp), .inl (once, guard, L file)⟩ :=
  Proof.commit_isInTheGame passes c kit room keeps seals
end
/-- **The verifier of the single theorem.** With BLAKE2b each room and each one-time program has one seal with its tag. On one kit's files alone, steps 5 and 7 say what step 7 says, and that is step 7 under these seals, packed. -/
theorem acceptsAll_eq_underSeals (rule : Rule copies) : let own := keyed passes.toPasses (rule pp passes.toPasses); let A := own.linking.argument
    let rooms kit := (passes.each kit).rooms; let once kit := (rooms kit).outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.kits.Kit) room, ∃ first, let made := (((pp.kits.kit kit).room room).sealing.make first).evaluate (endRule.on blake2b)
      ∀ places (scoreClass : Fin 42) (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option ((pp.kits.Kit → Bytes × Bytes) × (pp.kits.Kit → Bytes × Bytes))) request proof,
      let name : pp.kits.Key := (⟨kit, room, places⟩, scoreClass); let π : A.Proof := .inr (link.map (·, ()), (part, file), proof)
      let said := (underSeals passes root masters (((made.tag, (rooms kit).outer.pack ⟨room, places⟩ made.sealed (once kit)), stampsOf (once kit) false), name, (part, file), Top.linkAt kit link, request, proof)).run blake2b
      (A.verify (keys.2 name).2 root masters (some request) π).run blake2b = said ∧
      (A.acceptsAll keys root masters (name, (only (K := Beside.tagged passes.toPasses.tree.beside) kit part, only (K := Beside.tagged passes.toPasses.tree.beside) kit { part with file }), some request, π)).run blake2b = said :=
  Proof.acceptsAll_eq_underSeals passes rule
omit passes
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator (passes : pp.Passes copies) (rule other : passes.tree.Rule) : let S := (keyed passes rule).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := Proof.oneSimulator passes rule other
open Klp.Rooms in
/-- **Not empty, behind the programs.** As UnderRoot.Once.notEmpty_underRoot, with klo keep and klo seal on each kit's twin in place of the premises on what klo read, on the root's list and on its index. Here klo keeps beside room 0.
Left as premises: that the texts are the root's, that a root of rows alone lists all tensors, one frame, one budget, an index on each side in all kits or none, the counts, and no collision. -/
theorem notEmpty : Nonempty (Rule copies) ∧ ∀ {G : Group} (yes : G.Checked), yes.rooted.Level → G.Apart → ∀ (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count),
    (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ (∀ e, G.twins.rootOf e = root) →
    (let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, Bridge.hexDigest (bytes kit) = Bridge.hexDigest (bytes 0) → bytes kit = bytes 0) →
    (∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame) → (∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAllAs build) →
    (∀ kit guard, ((G.sets kit).setup 0).kernel.hasIndex guard = ((G.sets 0).setup 0).kernel.hasIndex guard) → Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((G.sets kit).setup room).onceDigested} →
    ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 35 → ∀ (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String),
    (∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i)) →
    ∀ klo : Fin (G.last + 1) → Given, (∀ kit, (klo kit).Yes (pinned kit 0) ((G.sets kit).setup 0) (G.twins.root (twinOf kit))) →
    Set.InjOn Bridge.hexDigest {x | ∃ kit, (∃ i, x ∈ Bridge.Tie.digested (pinned kit i).texts ((G.sets kit).files i).schedules ((G.sets kit).files i).layout) ∨
      x ∈ [1, 2].flatMap (Compiler.asks blake2b <| Bridge.Tie.firstDigest (klo kit).texts ((G.twins.root (twinOf kit)).on ((G.sets kit).setup 0).schedules false) ·)} →
    ∀ {requests links turns : ℕ}, (∀ kit, G.budget kit = ⟨links, requests⟩) → 1 ≤ requests ∧ requests ≤ turns ∧ turns * (G.last + 1) ≤ Lifetime.turns →
    let pp := ofGroup G guards root twinOf pinned spec parameters requests links turns
    Once.Passes ((G.last + 1) * (links + 1)) pp ∧ ((Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ rows safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) rows safeguards request ∧ (¬G.first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) rows safeguards request :=
  Proof.notEmpty
end KL.Keyed.UnderRoot.Pinned
