-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGCountTop.lean: N over all keys. The single theorems with a provider that counts and declines (KL/KeyedGCount), and the single theorem for kits with their own N and links (KL/KeyedGByKey, KL/KeyedGKits).
Limits. Those at the heads of KL/FinalTop, KL/KeyedTop, KL/KeyedTopKits and KL/KeyedOnceTopKits, but for those on who counts, and those of KL/KeyedGCount and KL/KeyedGByKey. Further:
- The count is the defined provider's, and no program is tied to it. One request is one batch; failed tries, restored states and a service that is told to go on past its share aren't covered.
- isCountingArgument_forKits‡ and _underRoot keep all limits on the kits' counts, and no service counts as their provider does. For own counts the lines on N, turns, equal links and links of all kits fall away.
- One count of turns spans all kits; the real service counts by shares, site by site. Long bf16 as served isn't covered, nor are kits beside it: all kits begin together, and no first room is tried.
- Step 5 still checks the one-time files of all kits, which no program does. Each kit's N is at most 2^15, and the copies are at most 2^16. No run shows kits with different links passing. -/
import KL.KeyedGKitsSecure
import KL.KeyedGCountService
import KL.KeyedOnceRootTop
noncomputable section
namespace KL.Keyed.Counting
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open CommitAndProve.Preprocessing (CheatsAtMost renewing byGroup)
open Keyed.Top (atKit cutAtHeads proofOfFiles)
open Keyed.Once.Kits (PassUnder)
open OneSetup (Pinned)
open Quick.Run (L)
open scoped ENNReal Classical
attribute [local irreducible] blake2b

/-- The budgets decide as LinkBudget.Allows, the test of LinkingService.within, on the served moves, and also end at the turns. That service books refusals as turns; this provider doesn't. -/
theorem declines_asTheService {Key Kit : Type} (turns : ℕ) (served : List (Key × Option Request)) (x : Key × Option Request) : let moves := List.map fun y : Key × Option Request => if y.2.isSome then Served.batch else .link
    (∀ budget : LinkBudget, renewing budget.links budget.batches turns served x ↔ served.length < turns ∧ budget.Allows (moves served) x.2) ∧
    ∀ (kit : Key → Kit) (budget : Kit → LinkBudget), byGroup kit turns (fun k => renewing (budget k).links (budget k).batches turns) served x ↔
      served.length < turns ∧ (budget (kit x.1)).Allows (moves (served.filter (kit ·.1 = kit x.1))) x.2 := Proof.declines turns served x
variable [Lifetime] {copies : ℕ}

/-! ## Kits with their own counts -/

open OwnCounts
open Klp.Rooms in
/-- **Not empty.** Rules exist. Given klv's keep with the tie and its seal on each room, klr's yeses on each kit, and klr beside with each kit's links, the check passes for all N within the printed numbers and all turns up to Lifetime.turns.
The further premises are those of Top.notEmpty_forKits and Once.Kits.notEmpty_forKits. -/
theorem notEmpty : Nonempty (OwnCounts.Rule copies) ∧ ∀ {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) →
    ∀ {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}, (∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i)) →
    (∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) → ∀ {links : Fin (last + 1) → ℕ}, beside (List.ofFn fun kit => (lines kit 0, links kit)) →
    (∀ kit branch, ((sets kit).setup 0).Unfixed branch) → Sets.Kept sets → ∀ masters : Final.Beside.Masters sets (lines · 0), masters.count ≤ 16 →
    (∀ kit room, ∃ build, ((sets kit).setup room).SealedAllAs build) → (∀ kit guard, ((sets kit).setup 0).kernel.hasIndex guard = ((sets 0).setup 0).kernel.hasIndex guard) →
    Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((sets kit).setup room).onceDigested} → ∑ kit, ((sets kit).last + 1) ≤ 32 →
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ (∀ kit, 2 ^ 13 ≤ (lines kit 0).serves ∧ 1 ≤ (lines kit 0).links) ∧
      ∀ (requests : Fin (last + 1) → ℕ) turns, (∀ kit, 1 ≤ requests kit ∧ requests kit ≤ min (lines kit 0).serves (2 ^ 15)) → 1 ≤ turns → turns ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, masters.count, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩, masters.of, masters.keeper⟩,
          List.ofFn spec, List.ofFn fun kit => ⟨parameters kit, requests kit, links kit⟩, turns⟩
        pp.Passes (∑ kit, (links kit + 1)) ∧ (Nonempty pp.Safeguards ∧ ∀ kit, ¬first kit 0) ∧ ∀ kit i, ∃ places,
          (¬first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request :=
  ⟨OwnCounts.Proof.rulesExist, @OwnCounts.Proof.checkers_givePasses _⟩
variable {pp : PublicParameters} (passes : pp.Passes copies)
/-- **The relation in the terms of each kit's spec**, as Top.overTheSpec_forKits; texts and counts are the inputs' entries for the kit. -/
theorem overTheSpec (kit : pp.Kit) : (pp.spec[kit.1]? = some (pp.kit kit).spec ∧ pp.par.kits[kit.1]? = some (pp.kit kit).par) ∧ type_of% (Top.overTheSpec_forRooms (passes.each kit)) ∧
    (∀ mode scoreClass request, (pp.relation.takes (⟨kit, mode⟩, scoreClass) request ↔ (pp.kit kit).relation.takes (mode, scoreClass) request) ∧
      ∀ weights safeguards, pp.relation.holds (⟨kit, mode⟩, scoreClass) weights safeguards request ↔ (pp.kit kit).relation.holds (mode, scoreClass) (weights.1 kit) (safeguards.1 kit) request) ∧
    ∀ (weights : pp.Model) room other room', let sets := passes.beside.sets
      (Final.Rooms.Weights.at (rooms := sets kit) (weights.1 kit) room).tensors = (Final.Rooms.Weights.at (rooms := sets other) (weights.1 other) room').tensors :=
  have at' {α : Type} {d : α} {l : List α} (e : l.length = pp.last + 1) : l[kit.1]? = some (l.getD kit d) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (kit.2.trans_eq e.symm)]; rfl
  ⟨⟨at' passes.count.1, at' passes.count.2⟩, Top.overTheSpec_forRooms (passes.each kit), fun _ _ _ => ⟨.rfl, fun _ _ => .rfl⟩, fun weights room => ((Sets.kitsShare passes.oneFrame kit).2 weights room).1⟩
/-- **The simulator doesn't follow the rule.** -/
theorem oneSimulator (rule other : Beside.Rule passes.beside) : let S := (passes.keyed rule).simulator; let S' := (passes.keyed other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  OwnCounts.Proof.anyProvider (Y := Beside.outers passes.beside) pp.key rule.onceProvider other.onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns
/-- **The seven steps are those of the theorem for kits**, at these kits and budgets, so the provider is their service's (Once.Kits.provider_isTheService_forKits).
Links aren't compared here; that a kit's link is its service's is read from Kits.byKit. -/
theorem steps_areTheKits (rule : Beside.Rule passes.beside) : let own := passes.keyed rule; let other := Beside.once (J := passes.beside) pp.key rule passes.standIn
    own.argument = other.argument ∧ own.extractor ≍ other.extractor ∧ own.simulator.toSimulator ≍ other.simulator.toSimulator :=
  OwnCounts.Proof.sameSteps (Y := Beside.outers passes.beside) pp.key rule.onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns
/-- The digests agree, each kit's one-time files pass alone under the keys of these indexes, and so does the link at its kit. -/
def AllPass (once : pp.Kit → Stamps) (model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)) (kit : pp.Kit) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) : Prop :=
  ∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (pp.keeper (pp.guardOf other))).1) ∧
    PassUnder ((pp.kit other).room 0) (once other) (atKit other model) (atKit other safeguard) (if other = kit then link else none)
/-- **The verifier.** With BLAKE2b for the oracle, steps 5 and 7 say yes just if AllPass holds, and OnceAccepts at the key's room under the packed seals. No other kit's link is read. -/
theorem acceptsAll_eq_onceVerifier (rule : OwnCounts.Rule copies) : let own := passes.keyed (rule pp passes); let A := own.linking.argument pp.kitOf
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    named rule pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, ∃ first, let files := (pp.kit kit).room room; let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ places (scoreClass : Fin 42) (model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)) link request proof,
      (A.acceptsAll keys model.1 safeguard.1 ((⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide (AllPass once model safeguard kit link ∧ Once.OnceAccepts files places made.tag ((passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit)) scoreClass
          (atKit kit model) (atKit kit safeguard) link request proof)) := by
  intro own A once
  obtain ⟨keys, a, b⟩ := OwnCounts.Proof.atKey (J := passes.beside) (Beside.formedOnce passes.formed).1 pp.key (rule pp passes)
  exact ⟨dif_pos passes, keys, a, fun kit room => ⟨(Final.Proof.facts ((passes.each kit).rooms.setup room)).2.1.some, fun places scoreClass model safeguard link request proof =>
    (b (⟨kit, room, places⟩, scoreClass) model safeguard link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 .rfl))⟩⟩
/-- **The program.** On the indexer's seals for the key's room, with both links or none, steps 5 and 7 say what klv pair says to a well-formed request; with bits, in its mode that opens some slots.
It reads one kit's files; AllPass is a premise, which no program checks. -/
theorem acceptsAll_eq_program [reads : SlotsRead] (rule : OwnCounts.Rule copies) : let A := (passes.keyed (rule pp passes)).linking.argument pp.kitOf
    let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (kit : pp.Kit) room, let files := (pp.kit kit).room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ commitment safeguardCommitment bytes shared (links : Option (ByteArray × ByteArray)) (clients : List Client) evidence answer,
      Final.Once.Answer files tag sealed commitment safeguardCommitment bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer → ∀ places ∈ files.readPlaces bytes,
      L sealed = (passes.each kit).rooms.outer.pack ⟨room, places⟩ made.sealed (once kit) →
      ∀ (client : ℕ) (scoreClass : Fin 42) words reply file, clients[client]? = some (scoreClass.1 :: words, reply, file) → files.WellFormed (scoreClass :: words) reply → ∀ bits : Option ℕ, (bits.isSome → reads.all = false) →
      ∀ (model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)) link, (atKit kit model, atKit kit safeguard, link) = cutAtHeads ((pp.kit kit).room 0) commitment safeguardCommitment shared links → AllPass once model safeguard kit link →
      (A.acceptsAll keys model.1 safeguard.1 ((⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some ⟨words, reply, bits⟩, .inr (link, { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b =
        PMF.pure (decide (answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b)) := by
  obtain ⟨-, keys, a, b⟩ := acceptsAll_eq_onceVerifier passes rule
  refine ⟨keys, a, fun kit room => (b kit room).imp fun first b sealed tag named c c' bytes shared links clients evidence answer k places read packed i scoreClass words reply file client fit bits some' model safeguard link cuts all =>
    (b ..).trans (congrArg PMF.pure (decide_eq_decide.2 ((and_iff_right all).trans (Once.Kits.Proof.answered k read client fit some' cuts ?_ packed.symm))))⟩
  let files := (pp.kit kit).room room
  have taken : files.sealing.Honest (endRule.on blake2b) ((files.sealing.make first).evaluate _) places := Guarded.Formed.honest (passes.formed.1 kit room).1 ..
  have own := (congrArg (List.take files.kernel.ownLength) (packed.trans (List.append_assoc ..))).trans (List.take_left' (Guarded.unseals_length taken.taken))
  exact (Indexed.Proof.tagged taken.taken (own ▸ named)).symm

/-! ## Under any seals -/

variable (rule : Beside.Rule passes.beside)
/-- Steps 5 and 7 under seals that the provider brings, for the batch and for the commit proofs of all kits. All are checked first. -/
def underSeals := Keyed.Kits.Outers.ByKit.acceptsUnderSeals (Beside.outers passes.beside) rule.onceProvider pp.key (Beside.index passes.beside (Beside.roomOf pp.key)) (Beside.onceTakes passes.beside)
/-- **Soundness under any seals that pass**, at the error of the single theorem. The cheater sees the indexer's keys and names tags and seals last. -/
theorem soundUnderAnySeals : let own := passes.keyed rule
    CheatsAtMost (own.linking.argument pp.kitOf) (own.linking.extractor pp.kitOf own.extractor) (fun _ => underSeals passes rule)
      (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', pp.relation.withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) := by
  rw [OwnCounts.Proof.relation_eq passes.toAreKits]
  exact Beside.onceSoundByKit_underSeals passes.rooms passes.formed pp.key rule.onceProvider passes.few.1 passes.oneFrame passes.kept
/-- **The program**, on any bytes for the seals of the key's kit. They have their length and these steps say yes just if klv pair does. It reads one kit's files;
that the digests agree, and that the other kits' seals are taken and their one-time files pass alone, is a premise, which no program checks. -/
theorem underSeals_eq_program [reads : SlotsRead] (kit : pp.Kit) (room) {tag sealed commitment safeguardCommitment bytes shared} {links : Option (ByteArray × ByteArray)} {clients : List Client} {evidence answer}
    (k : Final.Once.Answer ((pp.kit kit).room room) tag sealed commitment safeguardCommitment bytes shared (links.map (·.1), links.map (·.2)) clients evidence answer) {places} (read : ((pp.kit kit).room room).readPlaces bytes = some places)
    {client : ℕ} {scoreClass : Fin 42} {words reply file} (at' : clients[client]? = some (scoreClass.1 :: words, reply, file)) (fit : ((pp.kit kit).room room).WellFormed (scoreClass :: words) reply) {bits : Option ℕ} (some' : bits.isSome → reads.all = false)
    {model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)} {link} (cuts : (atKit kit model, atKit kit safeguard, link) = cutAtHeads ((pp.kit kit).room 0) commitment safeguardCommitment shared links) {once : pp.Kit → Stamps} :
    let first other := (pp.kit other).room 0; let n := ((pp.kit kit).room room).kernel.ownLength
    once kit = Once.Proof.unpack (first kit).kernel n (L sealed) →
    (∀ other, ((model.1 other).1 = (model.1 0).1 ∧ (safeguard.1 other).1 = (safeguard.1 (pp.keeper (pp.guardOf other))).1) ∧ (other ≠ kit →
      Check.at (endRule.on blake2b) (Paths.takeBoth ((first other).kernel.takeOnce (first other).onceFrame) (once other)) = some () ∧ PassUnder (first other) (once other) (atKit other model) (atKit other safeguard) none)) →
    ((L sealed).length = n + (first kit).kernel.stampLength false + (first kit).kernel.stampLength true ∧
      (underSeals passes rule model.1 safeguard.1 (((tag, (L sealed).take n), once), (⟨kit, room, places⟩, scoreClass), (model.2, safeguard.2), some ⟨words, reply, bits⟩, .inr (link, { proofOfFiles shared file with evidence := evidence.map L }))).run blake2b = PMF.pure true ↔
      answer.1.getD client false = true ∧ ∀ b ∈ bits, answer.2.bind (·.lookup (number (((L file).drop 1).take 4))) = some b) := by
  intro first n own others
  have formed := (Beside.formedOnce passes.formed).1
  have steps := OwnCounts.Proof.atBytes (J := passes.beside) formed (made := once) (kit := kit) (room := room) (places := places) (tag := tag) (scoreClass := scoreClass) (model := model) (safeguard := safeguard) (link := link)
    (request := ⟨words, reply, bits⟩) (proof := { proofOfFiles shared file with evidence := evidence.map L }) own
  refine .trans ⟨fun u => ?_, fun yes => ?_⟩ (Once.Kits.Proof.answered k read at' fit some' cuts rfl rfl)
  · obtain ⟨taken, rest⟩ := of_decide_eq_true (Once.Proof.pure_inj ((Keyed.Kits.Outers.ByKit.run_underSeals ..).symm.trans u.2))
    exact ((steps u.1 taken.1 (taken.2 kit)).1 rest).2
  obtain ⟨⟨long, taken, took⟩, pass⟩ := Once.Kits.Proof.passes_ofAccepts (formed kit) (Once.Kits.Proof.cut_ofAccepts (formed kit) cuts yes) yes
  have each other : Check.at (endRule.on blake2b) (Paths.takeBoth ((first other).kernel.takeOnce (first other).onceFrame) (once other)) = some () ∧
      PassUnder (first other) (once other) (atKit other model) (atKit other safeguard) (if other = kit then link else none) := by
    split
    · subst other; rw [own]; exact ⟨took, pass⟩
    · exact (others other).2 ‹_›
  exact ⟨long, (Keyed.Kits.Outers.ByKit.run_underSeals ..).trans (congrArg PMF.pure (decide_eq_true ⟨⟨taken, fun other => (each other).1⟩, (steps long taken (each kit).1).2 ⟨fun other => ⟨(others other).1, (each other).2⟩, yes⟩⟩))⟩
end KL.Keyed.Counting
