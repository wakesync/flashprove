-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderTop.lean: the single theorem with first programs, in the service's order: try the first program, fall back to the total one.
The limits at the heads of KL/KeyedTop and KL/KeyedOnceTopKits hold, but for those on first rooms. Further limits:
- Zero knowledge is weaker by one bit a request, which the simulator is told: whether the try was kept. It may follow weights, safeguards and request, and the asker can steer it. With kits it may tell of the weights that all kits share.
- The bit follows neither coins, nor the hash function, nor earlier requests. The service's test is the defined one only where it doesn't follow the string (FirstEven), which isn't shown of any program; KL/KeyedInOrderEven gives it from a test on the texts that no program runs.
- A dropped try releases nothing, leaves the state as it was and spends no turn; no program checks that. A service may count it all the same, since the asker keeps the count. No time is stated, and faults aren't covered.
- A proof holds one request; in a served batch the bit follows all its texts (4 and 5 for rooms). First programs are shown to keep a try only at quiet weights. -/
import KL.KeyedInOrderKits
noncomputable section
namespace KL.Keyed.InOrder
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open Keyed.Top (CutAtHeads atKit linkAt)
open KL.Keyed.Once (OnceAccepts)
open scoped ENNReal Classical
attribute [local irreducible] blake2b
namespace Proof
theorem anyTry {M Mode Tag W G Key : Type} {modes : Modes M W G ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part Fits} {key : Key → Mode × ℕ} {index inner count tried R R'} (one other : _ → Keyed.Provider M W G _ _) :
    let of P := (Once.ahead Y part Fits P key index).simulator (Indexed.simulator (rule := endRule) Y.inner part Fits (Once.serving Y part P) key index (Keyed.simulator modes part Fits (Once.serving Y part P) _ inner count))
    ∀ (T : Try R _) (T' : Try R' _), let S := T.simulator tried (of one); let S' := T'.simulator tried (of other)
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := fun _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem anyTryOfKits {K : Keyed.Kits} {Y : K.Outers} {Key : Type} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner count) {tried R R'} (T : Try R _) (T' : Try R' _) :
    let S := ((Y.named one key index model safeguards inner count).inOrder T tried).simulator; let S' := ((Y.named other key index model safeguards inner count).inOrder T' tried).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem kitKeys [Lifetime] {J : Final.Beside} {Key : Type} (key : Key → (Beside.seals J).Place × ℕ) (rule : Beside.Rule J) (standIn : J.StandIn) {keys} (made : (Beside.once key rule standIn).linking.argument.index.run blake2b = .pure (some keys)) (name) :
    let setup := (J.sets (key name).1.1).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate (endRule.on blake2b); (keys.2 name).2.2 = (key name, made.tag, made.sealed) := by
  dsimp only [Beside.once, Keyed.Kits.Outers.named, CommitKeys.named] at keys made ⊢
  cases Option.some.inj (Once.Proof.pure_inj (made.symm.trans (Keyed.Kits.Outers.Proof.allKeys_run (Y := Beside.outers J) (provider := rule.onceProvider) (key := key) (index := Beside.index J (Beside.roomOf key)) blake2b)))
  exact congrArg (fun x : Paths.Indexed Tag => (key name, x.tag, x.sealed)) (Beside.at_index (Beside.roomOf key) _ name)
end Proof
variable [Lifetime]
namespace Rooms
open Keyed.Rooms (Planner PublicParameters)
open Indexed.Rooms (modes place index)
variable {order : Order} {kept : Bit} (provider : Provider order kept)
/-- **The single theorem for rooms with first programs**, up to one bit a request, at the errors without them. Total keys are asked; a proof from either room gives the claim of the key asked. -/
theorem isPreprocessingArgument (planner : Planner) :
    (scheme provider planner).IsSecure (fun spec par => Passes order (planner.derive spec par)) (fun pp => (named provider pp).extractor) (fun pp => (named provider pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.scheme_isSecure (C := claims kept) (fun _ _ => Named.ifPasses_secure fun passes => Proof.secure provider passes) fun _ _ passes =>
    ⟨(Named.ifPasses_givesKeys fun p => Named.inOrder_givesKeys _ _ (Once.Rooms.Proof.givesKeys p.once.toPasses _)).2 passes, ⟨(passes.once.toPasses.first, 0)⟩, passes.once.requests.1⟩
variable {pp : PublicParameters}
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes) {kept'} (other : Provider order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Proof.anyTry (modes := modes passes.rooms) (place := place _) (Once.Rooms.serving passes (provider.rule pp passes)) (Once.Rooms.serving passes (other.rule pp passes)) (provider.attempt pp passes) (other.attempt pp passes)
omit provider in
/-- **Not empty**: what passes the check without tries (Once.Rooms.notEmpty) passes with the service's order, behind klr. With weights, the service's provider keeps a try in each first room, at each class, for some rule and weights and all safeguards. -/
theorem notEmpty (passes : Once.Rooms.Passes pp) (klr : Rostered passes.toAreRooms) : Passes itsFirst pp ∧ (Nonempty pp.Weights → ∃ rule weights, ∀ safeguard room, pp.first room → ∀ scoreClass : Fin 42, ∃ asked request,
    ((itsFirst pp asked).1 = room ∧ request.bits.isSome ∧ pp.relation.holds (asked, scoreClass) weights safeguard request ∧ pp.relation.takes (asked, scoreClass) request) ∧ ownTables itsFirst rule pp (asked, scoreClass) weights safeguard request) := by
  obtain ⟨a, b⟩ := klr.ordered passes.toPasses; obtain ⟨rule⟩ := Keyed.Rooms.rulesExist
  refine ⟨⟨passes, a⟩, fun some => ?_⟩
  obtain ⟨w, quiet⟩ := Final.Rooms.Proof.quiet (passes.toPasses.staff some)
  refine ⟨fun q y z => ⟨(rule q y z).model, fun w s => ((rule q y z).routine w s).able, (rule q y z).weightsAlone⟩, w, fun s i first c => (b w s i first c).imp fun _ => .imp fun _ k => ⟨k.1, decide_eq_true ⟨passes.toPasses, ?_⟩⟩⟩
  cases k.1.1; exact Final.Rooms.Routine.able_meets first (quiet _ first) k.2
variable (passes : Passes order pp)
/-- **Keys and verifier.** With BLAKE2b a verifier key holds places, class, tag and seal of both rooms, and steps 5 and 7 are the verifier under all keys at the room that the bit names. -/
theorem acceptsAll_eq_onceVerifier : let own := keyed provider passes.once.toPasses; let A := own.linking.argument; let h := endRule.on blake2b; let once := passes.once.rooms.outer.make.evaluate h
    named provider pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∃ first : ∀ room, (pp.room room).Places, ∀ (asked : pp.Mode) (scoreClass : Fin 42) (bit : Bool),
      let ran := if bit then order pp asked else asked; let files := pp.room ran.1; let made := (files.sealing.make (first ran.1)).evaluate h
      Function.eval bit (keys.2 (asked, scoreClass)).2.2 = ((ran, scoreClass.1), made.tag, made.sealed) ∧ ∀ (model safeguard : Sealed × Bytes) link request proof,
      (A.acceptsAll keys model.1 safeguard.1 ((asked, scoreClass), (model.2, safeguard.2), some request, .inr (link, bit, proof))).run blake2b =
        PMF.pure (decide (CutAtHeads files model safeguard link ∧ OnceAccepts files ran.2 made.tag (passes.once.rooms.outer.pack ran made.sealed once) scoreClass model safeguard link request proof)) := by
  intro own A h once; let rooms := passes.once.rooms; let I := index rooms fun name : pp.Key => name.1.1
  obtain ⟨keys, a, k⟩ := Named.inOrder_reads (provider.attempt pp passes.once.toPasses) (Prod.map (order pp) id) (Once.Proof.index_run blake2b)
  refine ⟨dif_pos passes, keys, a, fun room => (Final.Proof.facts (rooms.setup room)).2.1.some, fun asked scoreClass bit => ?_⟩
  intro ran; obtain ⟨b, c⟩ := k (asked, scoreClass) bit (ran, scoreClass) (by cases bit <;> rfl); clear_value ran
  have made : I.evaluate h (ran, scoreClass) = _ := Indexed.Rooms.Proof.at_index ..
  refine ⟨b.trans (congrArg (fun x : Paths.Indexed Tag => ((ran, scoreClass.1), x.tag, x.sealed)) made), fun model safeguard link request proof => (congrArg (CommitAndProve.OracleAlgorithm.run blake2b) (c ..)).trans ?_⟩
  refine (Once.run_ahead_joined (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := (pp.room 0).safeguardPart) (key := pp.key) rfl blake2b (I.evaluate h) once (ran, scoreClass) (Once.Rooms.Proof.honest passes.once.formed _).1
    (Indexed.Rooms.Proof.honest passes.once.formed.1 (fun name : pp.Key => name.1.1) _ (ran, scoreClass) ran.2).taken model safeguard link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 ?_))
  rw [made]; exact Once.Rooms.Proof.joined_iff passes.once ..
/-- **Soundness under any seals that pass.** The judge is Once.Rooms.underSeals, which is klv pair's (underSeals_eq_program), at the key that ran. -/
theorem soundUnderAnySeals : let own := keyed provider passes.once.toPasses; let rule := provider.rule pp passes.once.toPasses
    CheatsAtMost own.linking.argument (own.linking.extractor own.extractor) (fun _ model safeguard (x : (Tag × Bytes) × _) => Once.Rooms.underSeals passes.once rule model safeguard (x.1, atRan (Prod.map (order pp) id) x.2))
      (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', pp.relation.withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) :=
  Named.inOrder_underSeals (provider.attempt pp passes.once.toPasses) _ (fun key _ _ _ => (congrFun₃ (passes.ordered.claims key.1 key.2) ..).mp) (Once.Rooms.soundUnderAnySeals passes.once _)
omit provider in
/-- **The game on digests**: what passes in a room is right at all places that ask for it or try it. -/
theorem soundOnDigests : let rooms := passes.once.rooms; let first := rooms.setup 0; let For (ran asked : pp.Mode) := ran = asked ∨ ran = order pp asked
    AnyFiles.After (Once.both (index rooms fun name : pp.Key => name.1.1) rooms.outer.make) (rooms.outer.Wrong (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart rooms.extractor rooms.safeguardExtractor
      (fun ran w p o => ∀ asked, For ran asked → (rooms.setup asked.1).ValidOutput (w.at asked.1) p o) fun ran w s p o v => ∀ asked, For ran asked → (rooms.setup asked.1).IsVerdict (w.at asked.1) (s.at asked.1) p o v) indexedError := by
  intro rooms first For
  have k (ran asked) (y : For ran asked) := Final.Rooms.sameTerms_sameClaims (rooms := rooms) (i := ran.1) (j := asked.1) (by obtain rfl | rfl := y; exacts [rfl, passes.ordered.terms _])
  exact (congrArg₂ (fun a b => AnyFiles.After _ (rooms.outer.Wrong _ first.safeguardPart rooms.extractor rooms.safeguardExtractor a b) indexedError) (funext₂ fun _ _ => funext₂ fun _ _ => propext ⟨(· _ (.inl rfl)), fun v _ y => (k _ _ y ..).1 v⟩)
    (funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext ⟨(· _ (.inl rfl)), fun v _ y => (k _ _ y ..).2 _ _ v⟩)).mpr (Once.Rooms.soundOnDigests passes.once)
end Rooms
namespace Kits
open SeveralKits (Planner PublicParameters)
open Once.Kits (AllPass)
variable {copies : ℕ} {order : Order} {kept : Bit} (provider : Provider copies order kept)
variable {pp : PublicParameters}
include provider in
/-- At a key that tries no first room the bit is never set, so its proofs show nothing more. -/
theorem noBitWithoutFirst (passes : pp.Passes copies) {key weights safeguards request} (right : pp.relation.holds key weights safeguards request) (taken : pp.relation.takes key request)
    (total : ¬(pp.kit key.1.1).first (order pp key.1.1 key.1.2).1) : kept pp key weights safeguards request = false := Bool.eq_false_iff.2 fun k => total (provider.fits pp passes _ _ _ _ right taken k).1
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Proof.anyTryOfKits (Y := Beside.outers passes.beside) pp.key (provider.rule pp passes).onceProvider (other.rule pp passes).onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns
    (provider.attempt pp passes) (other.attempt pp passes)
omit provider in
/-- **Not empty**: what passes the check without tries (Once.Kits.notEmpty_forKits) passes with the service's order, behind klr on each kit. The service's provider keeps a try in each first room, at each class, for some rule and weights and all safeguards. -/
theorem notEmpty (passes : Once.Kits.Passes copies pp) (klr : ∀ kit, Rostered (passes.each kit).toAreRooms) : let order : Order := fun pp kit => itsFirst (pp.kit kit)
    Passes copies order pp ∧ ∃ (rule : SeveralKits.Rule copies) (weights : _), ∀ safeguards kit room, (pp.kit kit).first room → ∀ scoreClass : Fin 42, ∃ asked request, let key : pp.Key := (⟨kit, asked⟩, scoreClass)
      ((order pp kit asked).1 = room ∧ request.bits.isSome ∧ pp.relation.holds key weights safeguards request ∧ pp.relation.takes key request) ∧ ownTables order rule pp key weights safeguards request := by
  have k kit := (klr kit).ordered (passes.each kit); obtain ⟨rule⟩ := SeveralKits.rulesExist (copies := copies); obtain ⟨w, quiet⟩ := Final.Beside.someQuiet passes.oneFrame
  refine ⟨⟨passes, (k · |>.1)⟩, fun q y => ⟨(rule q y).model, fun w s kit => ((rule q y).routines w s kit).able, fun w s kit => ⟨fun _ _ _ => .inl rfl, ((rule q y).fit w s kit).2⟩, (rule q y).weightsAlone⟩, w,
    fun s kit i first c => ((k kit).2 (w.1 kit) (s.1 kit) i first c).imp fun _ => .imp fun _ k => ⟨k.1, decide_eq_true ⟨passes.toPasses, ?_⟩⟩⟩
  cases k.1.1; exact Final.Rooms.Routine.able_meets first (quiet s.1 kit _ first) k.2
variable (passes : Passes copies order pp)
/-- **Keys and verifier.** With BLAKE2b a verifier key holds places, class, tag and seal of both rooms, and steps 5 and 7 say yes just if AllPass holds, and OnceAccepts at the room that the bit names. -/
theorem acceptsAll_eq_onceVerifier : let own := keyed provider passes.once.toPasses; let A := own.linking.argument; let h := endRule.on blake2b; let once kit := ((pp.kit kit).room 0).outer.make.evaluate h
    named provider pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∃ first : ∀ kit room, ((pp.kit kit).room room).Places, ∀ kit (asked : (pp.kit kit).Mode) (scoreClass : Fin 42) (bit : Bool),
      let ran := if bit then order pp kit asked else asked; let files := (pp.kit kit).room ran.1; let made := (files.sealing.make (first kit ran.1)).evaluate h
      Function.eval bit (keys.2 (⟨kit, asked⟩, scoreClass)).2.2 = ((⟨kit, ran⟩, scoreClass.1), made.tag, made.sealed) ∧ ∀ (model safeguard : (pp.Kit → Sealed) × (pp.Kit → Bytes)) link request proof,
      (A.acceptsAll keys model.1 safeguard.1 ((⟨kit, asked⟩, scoreClass), (model.2, safeguard.2), some request, .inr (link, bit, proof))).run blake2b =
        PMF.pure (decide (AllPass once model safeguard link ∧ OnceAccepts files ran.2 made.tag ((passes.once.each kit).rooms.outer.pack ran made.sealed (once kit)) scoreClass (atKit kit model) (atKit kit safeguard) (linkAt kit link) request proof)) := by
  intro own A h once; let J := passes.once.beside; let rule := provider.rule pp passes.once.toPasses
  obtain ⟨below, u, v⟩ := Once.Kits.Proof.atKey (J := J) (Beside.formedOnce passes.once.formed).1 pp.key rule passes.once.toPasses.standIn
  obtain ⟨keys, a, k⟩ := Named.inOrder_reads (provider.attempt pp passes.once.toPasses) order.key u
  refine ⟨dif_pos passes, keys, a, fun kit room => (Final.Proof.facts ((passes.once.each kit).rooms.setup room)).2.1.some, fun kit asked scoreClass bit => ?_⟩
  intro ran; obtain ⟨b, c⟩ := k (⟨kit, asked⟩, scoreClass) bit (⟨kit, ran⟩, scoreClass) (by cases bit <;> rfl); clear_value ran
  exact ⟨b.trans (InOrder.Proof.kitKeys (J := J) pp.key rule _ u (⟨kit, ran⟩, scoreClass)),
    fun model safeguard link request proof => (congrArg (CommitAndProve.OracleAlgorithm.run blake2b) (c ..)).trans ((v (⟨kit, ran⟩, scoreClass) model safeguard link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 .rfl)))⟩
/-- **Soundness under any seals that pass.** The judge is Once.Kits.underSeals, with its tie to klv pair (underSeals_eq_program), at the key that ran. -/
theorem soundUnderAnySeals : let own := keyed provider passes.once.toPasses; let rule := provider.rule pp passes.once.toPasses
    CheatsAtMost own.linking.argument (own.linking.extractor own.extractor) (fun _ model safeguard (x : ((Tag × Bytes) × (pp.Kit → Stamps)) × _) => Once.Kits.underSeals passes.once rule model safeguard (x.1, atRan order.key x.2))
      (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', pp.relation.withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) :=
  Named.inOrder_underSeals (provider.attempt pp passes.once.toPasses) _ (fun _ _ _ _ => (passes.claims ..).mp) (Once.Kits.soundUnderAnySeals passes.once _)
end Kits
end KL.Keyed.InOrder
