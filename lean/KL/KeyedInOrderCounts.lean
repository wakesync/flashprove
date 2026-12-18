-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderCounts.lean: the single theorem with first programs, with a provider that counts, and for kits with their own N and links. After KL/KeyedGKitsSecure.
The limits at the heads of KL/KeyedGCountTop and KL/KeyedInOrderTop hold, but for those on first rooms. The provider that counts doesn't count a dropped try; a service that does is covered only where the asker keeps the count. -/
import KL.KeyedInOrderByKey
import KL.KeyedInOrderTop
import KL.KeyedInOrderRoot
import KL.KeyedGCountTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
theorem anyTryByKit {K : Keyed.Kits} {Y : K.Outers} {Key : Type} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner count) {tried R R'} (T : Try R _) (T' : Try R' _) :
    let S := ((Y.namedByKit one key index model safeguards inner count).inOrder T tried).simulator; let S' := ((Y.namedByKit other key index model safeguards inner count).inOrder T' tried).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
variable [Lifetime] {J : Final.Beside} (rule : Rule J) {Key : Type}
variable (formed : J.FormedOnce) (key : Key → (tagged J).Place × ℕ) {links N : Fin (J.last + 1) → ℕ} {turns : ℕ} (few : turns ≤ Lifetime.turns) (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches)
include formed few within
set_option maxHeartbeats 800000 in
theorem fittingServesByKit (made : J.Made) (some : ∀ kit, 1 ≤ N kit) : let kitOf name := (key name).1.1
    Completeness (fitting rule fun name => (untagged J (key name).1, (key name).2)).withLinks ((Kits.byKit ((outers J).heldBy made (rule.onceProvider made)) key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  let own w s kit := Final.Rooms.Proof.adopting (rule.routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  refine Kits.completenessByKit (K := (outers J).held made) (provider := (outers J).heldBy made (rule.onceProvider made)) (budget := (J.site · |>.budget)) (draw := J.masters) (outset := rule.onceOutset made)
    (admits := fun w s kit => (own w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (onceStarts rule made) (onceBegins rule made F) (heldOpens (onceOpens rule made)) (onceFirstSlot rule made)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun w s kit => ?_) (fun name w s request right _ => ?_) fun w s kit => onceServes rule kit (made kit) (formed kit) w s _ _
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own w s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (OneSetup.Proof.idle _))⟩
  · exact ⟨(Final.Keyed.Proof.fits (F _) ..).2 right.2, right.1.1, right.1.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1.1).unique is (right.1.2 bits e)⟩
theorem fittingHidesByKit (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32) : let P := (outers J).serving rule.onceProvider; let kitOf name := (key name).1.1
    ZeroKnowledge (fitting rule fun name => (untagged J (key name).1, (key name).2)).withLinks ((Kits.byKit P key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) ((Kits.simulatorByKit P key (onceInner standIn) Lifetime.turns).linked kitOf)
      fun queries => if queries ≤ Indexed.Proof.most then onceError J else 1 := by
  have f := Final.Beside.Proof.formedOfOnce formed
  refine Kits.zeroKnowledgeByKit (K := tagged J) (admits := fun w s kit => (Proof.staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit)) (tells := fun w s kit => (Proof.staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Kits.starts_behind (first := J.making) (onceStarts rule)) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v _ => ?_) fun w s => Proof.onceHides rule w s formed room standIn kits
  have fits : (Proof.staff rule w s _).troupe.Fits (w.1 _, s.1 _) (untagged J (key name).1).2 _ := v.2
  exact ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (key name).1.2.2.2 fits v.1.1).imp fun _ => .imp_right fun k bits asked => k bits (v.1.2 bits asked)⟩
omit formed key in
theorem fitting_byKit (key : Key → (seals J).Place × ℕ) (standIn : J.StandIn) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets) (some : ∀ kit, 1 ≤ N kit) {ζ}
    (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ) : let kitOf name := (key name).1.1; let budget := byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns
    let X := (outers J).namedByKit rule.onceProvider key (index J (roomOf key)) (Sets.extractor J.sets) (safeguardsExtractor J) (onceInner standIn) Lifetime.turns; let A := X.linking.argument kitOf
    (∀ w s, CommitAndProve.Pr (openExp A w s) (fun _ => {.some false}) ≤ 0) →
    Completeness (fitting rule key).withLinks A budget 0 ∧ ZeroKnowledge (fitting rule key).withLinks A budget (X.simulator.linked kitOf) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms
  let R := fitting rule fun name => (untagged J ((seals J).names key name).1, ((seals J).names key name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (fitting rule key).holds name ∧ R.takes (name, tag) = (fitting rule key).takes name := ⟨rfl, rfl⟩
  refine fun opens => ⟨Kits.Outers.ByKit.completeness (Y := outers J) (provider := rule.onceProvider) (key := key) (fun _ => rfl) (onceHonest formed.1) same ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
      (fun h name => index_honest formed.2 (roomOf key) h name (key name).1.2.2) opens fun x => fittingServesByKit rule formed.1 _ few within x some,
    Fitting.upTo (Kits.Outers.ByKit.zeroKnowledge (Y := outers J) (provider := rule.onceProvider) (key := key) same ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf key) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits)
      (fittingHidesByKit rule formed.1 _ few within room standIn kits)) fun q le => ?_⟩
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact onceError_le.trans le'
end KL.Keyed.Beside
namespace KL.Keyed.InOrder
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
namespace OwnCounts
open Keyed.OwnCounts (Planner PublicParameters)
/-- In each kit, for all places, those that are tried first. It is public, as the planner is. -/
abbrev Order : Type := ∀ (pp : PublicParameters) kit, (pp.kit kit).Mode → (pp.kit kit).Mode
def Order.key (order : Order) {pp : PublicParameters} (key : pp.Key) : pp.Key := (⟨key.1.1, order pp key.1.1 key.1.2⟩, key.2)
/-- **The bit**: whether the try is kept. It may follow the one model and all safeguards. -/
abbrev Bit : Type := ∀ pp : PublicParameters, pp.Key → pp.Model → pp.Safeguards → Request → Bool
variable [Lifetime] (copies : ℕ) (order : Order) (kept : Bit)
/-- **The indexer's check**: that of KL/KeyedGKits, and the order's in each kit. -/
structure Passes (pp : PublicParameters) : Prop where
  once : pp.Passes copies
  ordered : ∀ kit, Ordered (pp.kit kit) (order pp kit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: a rule, and a try that is kept only where a first program has tables. -/
structure Provider where
  rule : Keyed.OwnCounts.Rule copies
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Try (pp.relation.showing (kept pp)) (passes.keyed (rule pp passes)).argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key weights safeguards request, pp.relation.holds key weights safeguards request → pp.relation.takes key request → kept pp key weights safeguards request →
    ((rule pp passes).routines weights safeguards key.1.1).FirstFits (order pp key.1.1 key.1.2) key.2 request
variable {copies}
/-- The bit of the service: the routine's own tables meet the rules of the first program. -/
def ownTables (rule : Keyed.OwnCounts.Rule copies) : Bit := fun pp key weights safeguards request => ∃ passes : pp.Passes copies, ∀ string, ((rule pp passes).routines weights safeguards key.1.1).FirstMeets (order pp key.1.1 key.1.2) key.2 request string
variable {order kept} (provider : Provider copies order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := (passes.keyed (provider.rule pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := .ifPasses (Passes copies order pp) fun passes => keyed provider passes.once
variable {pp : PublicParameters} (passes : Passes copies order pp)
include passes in
theorem Passes.claims (key : pp.Key) (w s r) : pp.relation.holds (order.key key) w s r = pp.relation.holds key w s r := congrFun₃ ((passes.ordered key.1.1).claims key.1.2 key.2) (w.1 _) (s.1 _) r
omit passes in
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Beside.anyTryByKit (Y := Beside.outers passes.beside) pp.key (provider.rule pp passes).onceProvider (other.rule pp passes).onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns
    (provider.attempt pp passes) (other.attempt pp passes)
omit provider passes in
/-- **Not empty**: what passes the check without tries (Counting.notEmpty) passes with the service's order, behind klr on each kit. The service's provider keeps a try in each first room, at each class, for some rule and weights and all safeguards. -/
theorem notEmpty (passes : pp.Passes copies) (klr : ∀ kit, Rostered (passes.each kit).toAreRooms) : let order : Order := fun pp kit => itsFirst (pp.kit kit)
    Passes copies order pp ∧ ∃ (rule : Keyed.OwnCounts.Rule copies) (weights : _), ∀ safeguards kit room, (pp.kit kit).first room → ∀ scoreClass : Fin 42, ∃ asked request, let key : pp.Key := (⟨kit, asked⟩, scoreClass)
      ((order pp kit asked).1 = room ∧ request.bits.isSome ∧ pp.relation.holds key weights safeguards request ∧ pp.relation.takes key request) ∧ ownTables order rule pp key weights safeguards request := by
  have k kit := (klr kit).ordered (passes.each kit); obtain ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies); obtain ⟨w, quiet⟩ := Final.Beside.someQuiet passes.oneFrame
  refine ⟨⟨passes, (k · |>.1)⟩, fun q y => ⟨(rule q y).model, fun w s kit => ((rule q y).routines w s kit).able, fun w s kit => ⟨fun _ _ _ => .inl rfl, ((rule q y).fit w s kit).2⟩, (rule q y).weightsAlone⟩, w,
    fun s kit i first c => ((k kit).2 (w.1 kit) (s.1 kit) i first c).imp fun _ => .imp fun _ k => ⟨k.1, decide_eq_true ⟨passes, ?_⟩⟩⟩
  cases k.1.1; exact Final.Rooms.Routine.able_meets first (quiet s.1 kit _ first) k.2
/-- **Keys and verifier.** A verifier key holds two keys of the scheme without tries, and steps 5 and 7 are its steps at the key that the bit names; so its ties to klv pair speak of them. -/
theorem acceptsAll_eq : let P := passes.once; let own := keyed provider P; let A := own.linking.argument pp.kitOf; let B := (P.keyed (provider.rule pp P)).linking.argument pp.kitOf
    named provider pp = own ∧ ∀ hash below, B.index.run hash = .pure (some below) → ∃ keys : A.Keys, A.index.run hash = .pure (some keys) ∧ ∀ asked (bit : Bool), let ran := if bit then order.key asked else asked
      Function.eval bit (keys.2 asked).2.2 = (below.2 ran).2.2 ∧ ∀ model safeguard proofs request link proof, A.acceptsAll keys model safeguard (asked, proofs, request, .inr (link, bit, proof)) = B.acceptsAll below model safeguard (ran, proofs, request, .inr (link, proof)) :=
  ⟨dif_pos passes, fun _ _ made => (NamedByKey.inOrder_reads (provider.attempt pp passes.once) order.key (fun _ => rfl) made).imp fun _ => .imp_right fun k asked bit => k asked bit _ rfl⟩
/-- **Soundness under any seals that pass.** The judge is Counting.underSeals, with its tie to klv pair (underSeals_eq_program), at the key that ran. -/
theorem soundUnderAnySeals : let own := keyed provider passes.once; let rule := provider.rule pp passes.once
    CheatsAtMost (own.linking.argument pp.kitOf) (own.linking.extractor pp.kitOf own.extractor) (fun _ model safeguard (x : ((Tag × Bytes) × (pp.Kit → Stamps)) × _) => Counting.underSeals passes.once rule model safeguard (x.1, atRan order.key x.2))
      (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', pp.relation.withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => indexedError (a + b) :=
  NamedByKey.inOrder_underSeals (provider.attempt pp passes.once) _ (fun _ _ _ _ => (passes.claims ..).mp) (Counting.soundUnderAnySeals passes.once _)
end OwnCounts
end KL.Keyed.InOrder
