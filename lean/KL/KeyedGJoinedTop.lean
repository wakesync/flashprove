-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGJoinedTop.lean: the single theorem for keys that share a commitment, in one statement. Kits share it, a verifier reads the files of its own kit alone, each kit has its own N and links, and first programs are tried in the service's order. Scheme: InOrder.OwnByKit (KL/KeyedInOrderOwn); steps over any provider: KL/KeyedGJoined.
For listed keys that aren't linked. Completeness and hiding speak of a provider's own commitment under secret keys; for commitments under a published PRF key only the games on digests and their ties hold.
The limits at the heads of KL/KeyedGOwnByKitTop (with KL/KeyedGOwnTop, KeyedGByKey, KeyedGCountTop) hold, but for those on first rooms, and all of KL/KeyedInOrderTop. The main ones:
- Zero knowledge is weaker by one bit a request: whether the try was kept. It may follow weights, safeguards and request, the asker can steer it, and it may tell of the weights that all kits share. It follows neither coins, nor the hash function, nor earlier requests.
- The service's test is this one only under FirstEven, shown of no program. No program checks the try, or that a dropped one releases nothing. The provider that counts doesn't count a dropped try, and no program counts as it does. One count of turns spans all kits; the service counts by shares.
- All kits begin together. Up to 32 rooms and 16 masters. Here a proof holds one request, with tables by a fixed rule; drawn tables, fillers and a drawn slot: KL/KeyedGJoinedRun. All coins are fresh. No root: not covered here.
- The indexer's check asks all kits' public files and plans; a verifier of one kit runs it on all or trusts who did. No program shows that a seal is the indexer's: for programs soundness is the game on digests with the ties to it.
- No program reads the order or the bit: the caller runs klv pair on the files of the room that ran, and no program checks that the order names this room. notEmpty has the order by equal terms; that the service's pairing by name is this order is a reading. Without it a yes gives the claim of the room that ran. In a served batch the bit follows all its texts, and lost batches go to the total program too; neither is covered. No run was made for this file.
- Where no kit finds a master's safeguard the extractor puts any; that the key's own was extracted, and binding kit by kit, are the games on digests.
- The claims are the files' over each kit's spec (Counting.overTheSpec); the prover picks kit, spec and safeguard. In stages: InOrder.OwnByKit.isStaged.
Verifier, extractor and ties are stated for any provider below (Below) and any try, so they hold of each such scheme. -/
import KL.KeyedGJoined
noncomputable section
namespace KL.Keyed.Joined
open KL.Klv KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (NamedByKey Try Relation ranAt)
open Keyed.OwnCounts (Planner PublicParameters)
open InOrder (itsFirst Rostered)
open InOrder.OwnCounts (Order Bit ownTables)
open InOrder.OwnByKit (keyed named)
open Keyed.Top (cutAtHeads proofOfFiles CutAtHeads)
open Keyed.Kits.Outers.Own (only modelOf safeguardOf)
open Keyed.Own.ByKit (RightOnDigests besideSaysYes)
open Quick.Run (L)
open scoped ENNReal Classical
attribute [local irreducible] blake2b
theorem Proof.atKey [Lifetime] {J : Final.Beside} {Key : Type} (key : Key → (Beside.seals J).Place × ℕ) (P : (Beside.outers J).Made → (Beside.tagged J).Provider) (formed : J.FormedOnce) :
    let A := Keyed.Kits.Outers.Own.ByKit.linked (Beside.outers J) P key (Beside.index J (Beside.roomOf key)); let h := endRule.on blake2b; let once kit := ((J.sets kit).setup 0).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name c c' (files : Bytes × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) request proof,
      let kit := (key name).1.1; let setup := (J.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      let model := modelOf (K := Beside.tagged J) kit c files.1; let safeguard := safeguardOf (K := Beside.tagged J) kit c' files.2
      (A.acceptsAll keys c c' (name, (only (K := Beside.tagged J) kit files.1, only (K := Beside.tagged J) kit files.2), some request, .inr (link, files, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads ((J.sets kit).setup 0) model safeguard link ∧ Once.OnceAccepts setup (key name).1.2.2 made.tag ((J.sets kit).outer.pack (key name).1.2 made.sealed (once kit)) (key name).2 model safeguard link request proof)) := by
  intro A h once
  let Y := Beside.outers J; let I := Beside.index J (Beside.roomOf key)
  have runs := Keyed.Kits.Outers.Own.ByKit.index_run (Y := Y) (provider := P) (key := key) (index := I) blake2b
  rw [Once.Proof.both_eq, Keyed.Kits.Outers.Proof.make_eq] at runs
  refine ⟨Keyed.Kits.Outers.Own.ByKit.allKeys Y P key I (I.evaluate h, once), runs, fun name c c' files link request proof => ?_⟩
  have taken := (Beside.index_honest (fun kit => (formed kit).1) (Beside.roomOf key) h name (key name).1.2.2).taken
  intro kit setup made model safeguard
  rw [← show I.evaluate h name = made from Beside.at_index (Beside.roomOf key) h name]
  exact Keyed.Kits.Outers.Own.ByKit.run_only (Y := Y) (provider := P) (key := key) (index := I) (fun _ => rfl) blake2b (I.evaluate h) once name c c' request link files proof _ taken
    (Beside.oncePacks h _ (_, _) _ _ taken (Beside.onceHonest formed h _).2) (Once.Kits.Proof.joined_iff (formed _))
variable [Lifetime] {copies : ℕ} {order : Order} {kept : Bit} {pp : PublicParameters}

/-! ## The single theorem -/

section
variable (provider : InOrder.OwnByKit.Provider copies order kept)
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : InOrder.OwnByKit.Provider copies order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := InOrder.OwnByKit.oneSimulator provider passes other
include provider in
/-- At a key that tries no first room the bit is never set, so its proofs show nothing more. -/
theorem noBitWithoutFirst (passes : pp.Passes copies) {key weights safeguards request} (right : pp.relation.holds key weights safeguards request) (taken : pp.relation.takes key request)
    (total : ¬(pp.kit key.1.1).first (order pp key.1.1 key.1.2).1) : kept pp key weights safeguards request = false := Bool.eq_false_iff.2 fun k => total (provider.fits pp passes _ _ _ _ right taken k).1
/-- Where the check passes, the scheme's steps are those of the statements below; without tries they are those of KL/KeyedGOwnByKit. -/
theorem named_eq (passes : InOrder.OwnCounts.Passes copies order pp) : let below := Below.ofRule passes.once (provider.rule pp passes.once)
    named provider pp = below.keyed order (provider.attempt pp passes.once) ∧ below.own = Keyed.Own.ByKit.keyed passes.once (provider.rule pp passes.once) := ⟨dif_pos passes, rfl⟩
end

/-! ## Verifier and extractor, for any provider below and any try -/

section
variable {passes : pp.Passes copies} (below : Below passes) {R : Relation pp.Key pp.Model pp.Safeguards Request Bool} (attempt : Try R below.own.argument)
/-- **The verifier.** With BLAKE2b for the oracle, given the files of the key's kit alone, steps 5 and 7 say yes just if these are long enough to be cut at their heads and OnceAccepts holds at the room that the bit names, under the indexer's seals. -/
theorem acceptsAll_eq_onceVerifier : let A := (below.keyed order attempt).linking.argument pp.kitOf; let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∃ first : ∀ kit room, ((pp.kit kit).room room).Places, ∀ kit (asked : (pp.kit kit).Mode) (bit : Bool),
      let ran := if bit then order pp kit asked else asked; let files := (pp.kit kit).room ran.1; let made := (files.sealing.make (first kit ran.1)).evaluate (endRule.on blake2b)
      ∀ (scoreClass : Fin 42) (c c' : List Commitment) (oneTime : Bytes × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) request proof, let zero := (pp.kit kit).room 0
      let model := cut (headLength zero.protocols.model) (c.headD default, oneTime.1); let safeguard := cut (headLength zero.safeguardPart) (c'.getD (pp.guardOf kit) default, oneTime.2)
      (A.acceptsAll keys c c' ((⟨kit, asked⟩, scoreClass), (only (K := Beside.tagged passes.beside) kit oneTime.1, only (K := Beside.tagged passes.beside) kit oneTime.2), some request,
          .inr (link, bit, oneTime, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads zero model safeguard link ∧ Once.OnceAccepts files ran.2 made.tag ((passes.each kit).rooms.outer.pack ran made.sealed (once kit)) scoreClass model safeguard link request proof)) := by
  intro A once
  obtain ⟨under, u, v⟩ := Proof.atKey (J := passes.beside) pp.key below.provider (Beside.formedOnce passes.formed).1
  obtain ⟨keys, a, k⟩ := NamedByKey.inOrder_reads (X := below.own) (group := pp.kitOf) attempt order.key (fun _ => rfl) u
  refine ⟨keys, a, fun kit room => (Final.Proof.facts ((passes.each kit).rooms.setup room)).2.1.some, fun kit asked bit => ?_⟩
  intro ran files made scoreClass c c' oneTime link request proof
  obtain ⟨-, e⟩ := k (⟨kit, asked⟩, scoreClass) bit (⟨kit, ran⟩, scoreClass) (by cases bit <;> rfl)
  exact (congrArg (CommitAndProve.OracleAlgorithm.run blake2b) (e ..)).trans ((v (⟨kit, ran⟩, scoreClass) c c' oneTime link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 .rfl)))
/-- **What its extractor finds.** The weights of the game on digests; a safeguard that a kit finds is the kit's part of the extracted ones; and if nothing is found on any master, nothing is extracted. -/
theorem extractor_readsTheDigests (keys : (below.keyed order attempt).argument.Keys) (c : List Commitment) (log : QueryLog) :
    let E := (below.keyed order attempt).extractor; let sets := passes.beside.sets; let found kit := (sets kit).safeguardExtractor (c.getD (pp.guardOf kit) default) log
    E.model keys.1.1 c log = Sets.extractor sets (c.headD default) log ∧ (∀ kit, ∀ own ∈ found kit, ∃ all ∈ E.safeguards keys.1.2 c log, all.1 kit = own) ∧ ((∀ kit, found kit = none) → E.safeguards keys.1.2 c log = none) :=
  ⟨rfl, fun kit => (Beside.joinsAlone passes.common).safeguard kit (Keyed.Kits.Outers.Own.masterDigest (K := Beside.tagged passes.beside) c) log, fun no => dif_neg fun ⟨_, ⟨kit, y⟩, _⟩ => Option.isSome_iff_ne_none.1 y (no kit)⟩
end

/-! ## The games on digests -/

section
variable (passes : InOrder.OwnCounts.Passes copies order pp)
/-- **The games on digests**, as in KL/KeyedGOwnByKitTop: the cheater names the digests, and then brings one kit's files at any room, first or total, under any seals. -/
theorem soundOnDigests : let J := passes.once.beside; let indexers := Once.both (index passes.once) (Beside.outers J).make
    OnDigests indexers (Beside.WrongOnDigests J) indexedError ∧ OnDigests indexers (Beside.OpensOtherModel J) indexedError ∧ OnDigests indexers (Beside.OpensOtherSafeguard J) indexedError := Keyed.Own.ByKit.soundOnDigests passes.once
/-- **What is right in the room that ran is right in the room asked.** -/
theorem rightWhereAsked {c log kit} (asked : (pp.kit kit).Mode) (bit : Bool) {client answer} : let ran := if bit then order pp kit asked else asked
    RightOnDigests passes.once.beside c log kit ran.1 client answer → RightOnDigests passes.once.beside c log kit asked.1 client answer := by
  cases bit; · exact id
  intro ran ⟨w, u, g, v, valid, verdict⟩
  have k := Final.Rooms.sameTerms_sameClaims (rooms := passes.once.beside.sets kit) (i := ran.1) (j := asked.1) ((passes.ordered kit).terms asked)
  exact ⟨w, u, g, v, (k ..).1 valid, fun b m => (k ..).2 _ _ (verdict b m)⟩
variable (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (asked : (pp.kit kit).Mode) (bit : Bool)
attribute [local irreducible] Entry.committing Entry.committingBase Entry.split Entry.sealingAll blake Entry.noteOf Beside.WrongOnDigests in
/-- **And klv commit**, behind keep and seal on any room of that kit, on the sealed file or on a base beside the room's own part (two bases must not have one digest): after its yes the secret is extracted from the digest, or its file wins the game at BLAKE2b. -/
theorem commit_isInTheGame (room) {build keptFile sealed out}
    (keeps : ((passes.once.each kit).rooms.setup room).KeptAs build keptFile) (seals : Entry.sealingAll build (blake false keptFile) keptFile sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else c.1
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part own d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, own) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest own digest' otherPart file) → ∀ trace, let sets := passes.once.beside.sets
      let once := Once.Proof.unpack ((pp.kit kit).room 0).kernel ((pp.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((sets kit).safeguardExtractor told trace).isSome else (Sets.extractor sets told trace).isSome) = true ∨ Beside.WrongOnDigests passes.once.beside (endRule.on blake2b) c trace ⟨kit, .inl (once, guard, L file)⟩ :=
  Keyed.Own.ByKit.commit_isInTheGame passes.once c kit room keeps seals
end

/-! ## Not empty -/

/-- **Not empty, behind the programs.** As Own.ByKit.passes_ofPrograms: klv's keep with the tie, its seal and klr room on each room, klr beside on all with each kit's links, and no collision among the named bytes, with the premises on klr's lines and on counts named there.
Then the check passes with the order by equal terms, klr's yes stands for each kit (Rostered), and weights and safeguards exist. In each room that isn't first some places take every well-formed request, and in each room class 0 has a wrong well-formed one.
For some rule and quiet weights and all safeguards, the service's provider keeps a try in each first room, at each class. -/
theorem notEmpty {last : ℕ} {size : Fin (last + 1) → ℕ} (given : ∀ kit, Fin (size kit + 1) → Own.Given) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String)
    (yes : ∀ kit room, (given kit room).Yes (spec kit) (parameters kit)) {own} {links : Fin (last + 1) → ℕ} (beside : besideSaysYes own (List.ofFn fun kit => List.ofFn fun room => (given kit room).line) (List.ofFn links)) :
    ∃ setup : ∀ kit, Fin (size kit + 1) → Setup, (∀ kit room, let x := given kit room
      (setup kit room).Read x.pin x.texts (some x.statement) x.tokens ∧ (setup kit room).Beside x.certificates x.oneTimeNames x.batchNames ∧ (setup kit room).KeptAs x.build x.kept) ∧ let head kit := (given kit 0).line
    (Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ (given kit room).hashed (setup kit room)} →
    ((∀ kit, (head kit).copy.2.2.idle) ∨ ∀ kit, (head kit).copy.2 = (head 0).copy.2) → ∑ kit, (size kit + 1) ≤ 32 →
    ∀ guards ≤ 16, ∀ (guardOf : Fin (last + 1) → Fin guards) keeper, (∀ master, guardOf (keeper master) = master) → (own → guardOf.Injective) → (∀ i j, guardOf i = guardOf j → (head i).shares (head j) true) →
    ∃ (kinds : Fin (last + 1) → ℕ → Bool) (checked : ∀ kit, Fin (size kit + 1) → Scrolls), (∀ kit room, (given kit room).plans.map Klp.Rooms.wide = some (checked kit room)) ∧ (∀ kit, 2 ^ 13 ≤ (head kit).serves ∧ 1 ≤ (head kit).links) ∧
      ∀ (requests : Fin (last + 1) → ℕ) turns, (∀ kit, 1 ≤ requests kit ∧ requests kit ≤ min (head kit).serves (2 ^ 15)) → 1 ≤ turns → turns ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, guards, fun kit => ⟨size kit, kinds kit, (given kit · |>.toPinned), (setup kit · |>.toFiles), (setup kit · |>.further), checked kit, (given kit · |>.first)⟩, guardOf, keeper⟩,
          List.ofFn spec, List.ofFn fun kit => ⟨parameters kit, requests kit, links kit⟩, turns⟩
        let order : Order := fun pp kit => itsFirst (pp.kit kit); let copies := ∑ kit, (links kit + 1)
        (∃ passes : InOrder.OwnCounts.Passes copies order pp, ∀ kit, Rostered (passes.once.each kit).toAreRooms ∧ ∀ room, (passes.once.each kit).rooms.setup room = setup kit room) ∧ (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬(given kit 0).first) ∧
        (∀ kit i, ∃ places, (¬(given kit i).first → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬(given kit i).first → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request) ∧
        ∃ (rule : Keyed.OwnCounts.Rule copies) (weights : _), ∀ safeguards kit room, (given kit room).first → ∀ scoreClass : Fin 42, ∃ asked request, let key : pp.Key := (⟨kit, asked⟩, scoreClass)
          ((order pp kit asked).1 = room ∧ request.bits.isSome ∧ pp.relation.holds key weights safeguards request ∧ pp.relation.takes key request) ∧ ownTables order rule pp key weights safeguards request) := by
  obtain ⟨setup, read, k⟩ := (Keyed.Own.ByKit.passes_ofPrograms (copies := 0)).2 given spec parameters yes beside
  refine ⟨setup, read, fun no fixes rooms guards few guardOf keeper keeps alone shares => ?_⟩
  obtain ⟨kinds, checked, planned, sizes, k⟩ := k no fixes rooms guards few guardOf keeper keeps alone shares
  refine ⟨kinds, checked, planned, sizes, fun requests turns a b c => ?_⟩
  obtain ⟨⟨passes, same⟩, some', each⟩ := k requests turns a b c
  have fit := (Keyed.Own.ByKit.Proof.said beside).1
  have klr kit : Rostered (passes.each kit).toAreRooms := ⟨fun room => (given kit room).plans, fun room => (given kit room).line, fun room => same kit room ▸ ⟨_, _, _, _, (read kit room).1, by
    obtain ⟨x, y, z⟩ := (read kit room).2.1; rw [x, y, z]; exact (yes kit room).lined⟩, fit kit⟩
  obtain ⟨ordered, tries⟩ := InOrder.OwnCounts.notEmpty passes klr
  exact ⟨⟨ordered, fun kit => ⟨klr kit, same kit⟩⟩, some', each, tries⟩
end KL.Keyed.Joined
