-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsTop.lean: the single theorem for kits with their own N and links (KL/KeyedGCountTop), for a prover closer to «fp prove»: drawn tables, fillers, a drawn slot. Indexer, verifiers, openings and extractor are those of KL/KeyedGKits (sameVerifier); so are its limits, but for these.
The provider draws one of a list of rules for all kits, and proves the request in a batch of its kit among other texts, at a slot that it draws afresh. A proof shows key, request, link and slot.
Limits. Those at the head of KL/KeyedGRunTop on slot, other texts and places hold here; kits are covered, with links by kit. All draws are fresh: there are no PRF keys here, which the form for a setup and for rooms has. A step to the joined theorem. The other texts may follow the one model and all safeguards.
fitting_secure also covers first rooms, at requests whose batch has tables under each rule at each draw (Run.Deals); that no draw flips this is a premise, which no program checks. No program is tied to this prover. -/
import KL.KeyedGRunKitsHides
import KL.KeyedGRunKitsBelow
import KL.KeyedGRunKitsServes
import KL.KeyedGRunKitsAny
import KL.KeyedGRunSecure
import KL.KeyedInOrderKits
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
variable [Lifetime] {J : Final.Beside} {seating} (run : Run J seating) {Key : Type} (key : Key → (seals J).Place × ℕ) (standIn : J.StandIn)
omit [Lifetime] in
/-- A request with room in a total room is dealt. -/
theorem Run.deals_ofRoom (w s place x) (room : HasRoom (Admits J) place [x]) : run.Deals w s place x := fun r le =>
  (run.dealer.fits w s place x room r le).imp_left fun y i => (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted (Proof.staff (run.rules i) w s place.1) place.2 (w.1 _, s.1 _) _ (absurd · y.1) y.2)
variable (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets) {links N : Fin (J.last + 1) → ℕ} {turns : ℕ}
  (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) {ζ}
  (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ)
include rooms room all within some few le'
/-- **Completeness and zero knowledge for all right requests that it deals**, also in first rooms; the premises of NamedByKey.inOrder_secure. -/
theorem Run.fitting_secure : let kitOf name := (key name).1.1; let budget := byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns; let X := run.named key standIn; let A := X.linking.argument kitOf
    Completeness (run.fitting key).withLinks A budget 0 ∧ ZeroKnowledge (run.fitting key).withLinks A budget (X.simulator.linked kitOf) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed.1
  let names := (seals J).names key
  let R := run.fitting fun name => (untagged J (names name).1, (names name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := ⟨rfl, rfl⟩
  have fits {i w s kit m l} (k : ((run.rules i).routines w s kit).troupe.Fits (w.1 kit, s.1 kit) m l) : (Proof.staff (run.rules i) w s kit).troupe.Fits (w.1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have hidden := Kits.zeroKnowledgeDealing (K := tagged J) (first := J.making) (p := fun i => (run.rules i).onceProvider) (key := names) (seating := seating.on (untagged J)) (company := fun w s m => run.dealer.batch w s (untagged J m))
    (R := R) (admits := fun w s kit m l => ∀ i, (Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m l) (tells := fun w s kit => (Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (fun i => onceStarts (run.rules i)) within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (Proof.staff (run.rules 0) w s _) (key name.1).1.2 name.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) fun w s => Proof.slotsHide run.rules w s formed.1 room standIn kits
  refine ⟨Kits.Outers.ByKit.completeness (Y := outers J) (provider := run.provider) (key := key) (fun _ => rfl) (onceHonest formed.1) same ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
      (fun h name => index_honest formed.2 (roomOf key) h name (key name).1.2.2) (Kits.Outers.ByKit.opening run.opens) fun x => run.servesHeld x formed.1 _ within some few,
    Fitting.upTo (Kits.Outers.ByKit.zeroKnowledge (Y := outers J) (provider := run.provider) (key := key) same ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf key) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden) fun q le => ?_⟩
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact slotError_le.trans le'
/-- All four, for requests with room in a total room. -/
theorem Run.secure (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (masters : J.guards ≤ 16) :
    (run.named key standIn).Secure (seatedRelation J key) (fun name => (key name).1.1) N links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  obtain ⟨a, b⟩ := run.fitting_secure key standIn rooms room all within some few le'
  have old := byKit_secure key (run.rules 0) standIn one kept masters rooms room all within some few le'
  have sub name w s x (v : (seatedRelation J key).holds name w s x) (t : (seatedRelation J key).takes name x) : (run.fitting key).holds name w s x ∧ (run.fitting key).takes name x :=
    ⟨⟨v, List.forall_mem_singleton.2 (run.deals_ofRoom w s _ _ t)⟩, trivial⟩
  exact .of_linked ⟨a.inside sub, Kits.Outers.ByKit.anyBinding (Y := outers J) old.linked.binding, onceSoundByKit rooms all key run.provider masters one kept, b.inside sub⟩
end KL.Keyed.Beside
namespace KL.Keyed.AsRun.Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open OwnCounts (Planner PublicParameters)
variable [Lifetime] {copies : ℕ}
theorem Proof.relation_eq {pp : PublicParameters} (are : pp.AreKits) : relation pp = Beside.seatedRelation are.beside pp.key := by
  unfold relation Beside.seatedRelation
  congr 1
  · exact funext₂ fun m _ => funext₂ fun _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(are.each m.1).toAreRooms, v⟩⟩
  · exact funext₃ fun m _ _ => funext₃ fun _ _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(are.each m.1).toAreRooms, v⟩⟩
omit [Lifetime] in
theorem Proof.anySeated {K : Keyed.Kits} {Y : K.Outers} {Key : Type} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index inner seating count) :
    let at' (P : Y.Made → K.Provider) := (Y.ahead P key index).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit (rule := endRule) (Y.serving P) key index (Keyed.Kits.seatedByKit (Y.serving P) _ inner seating count))
    let S := at' one; let S' := at' other
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
omit [Lifetime] in
/-- The claims are those of KL/KeyedGKits, and a key takes all that it takes there. -/
theorem sameRelation (pp : PublicParameters) : (relation pp).holds = pp.relation.holds ∧ ∀ key request, pp.relation.takes key request → (relation pp).takes key request :=
  ⟨rfl, fun _ _ => AsRun.Proof.hasRoom (Admits := fun place : pp.Place => (pp.kit place.1).Admitted place.2)⟩
variable {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.Place}
/-- **Indexer, verifiers, openings and extractor are those of KL/KeyedGKits**, so its ties to the programs hold here. -/
theorem sameVerifier (run : Beside.Run passes.beside seating) (rule : Beside.Rule passes.beside) : let own := keyed passes run; let other := passes.keyed rule; let A := own.linking.argument pp.kitOf; let B := other.linking.argument pp.kitOf
    A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧
      A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll :=
  Keyed.Kits.Outers.ByKit.sameVerifier (Y := Beside.outers passes.beside) run.provider rule.onceProvider
/-- **The simulator follows the law of the slot alone**: neither rules nor dealer. -/
theorem oneSimulator (run other : Beside.Run passes.beside seating) : let S := (keyed passes run).simulator; let S' := (keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Proof.anySeated (Y := Beside.outers passes.beside) pp.key run.provider other.provider ..
omit passes in
/-- **Not empty.** Under a law that reaches each slot with room, runs exist. The check passes by Counting.notEmpty. -/
theorem notEmpty : ∃ seatings : Seatings, Nonempty (Runs copies seatings) ∧
    ∀ (pp : PublicParameters) (place : pp.Place) batch slot x, (pp.kit place.1).Admitted place.2 batch → batch[slot]? = some x → ∃ r ≤ (seatings pp).bound place x, (seatings pp).slot place x r = slot := by
  obtain ⟨rule⟩ := OwnCounts.Proof.rulesExist (copies := copies)
  let All (pp : PublicParameters) (place : pp.Place) := (pp.kit place.1).Admitted place.2
  exact ⟨fun pp => AsRun.Proof.reaching (All pp) fun m => ((pp.kit m.1).room m.2.1).schedules.slots, ⟨fun pp passes => ⟨0, fun _ => rule pp passes, (AsRun.Proof.reaching_deals (Admits := All pp) ..).some⟩⟩,
    fun pp => AsRun.Proof.reaching_all (Admits := All pp) fun _ _ k => AsRun.Proof.short k.2⟩
omit passes in
/-- **Not empty in first rooms.** Under a law that reaches each slot with room, in any room, some runs deal all requests that have room, for some weights and all safeguards. -/
theorem notEmpty_firstRooms : ∃ (seatings : Seatings) (runs : Runs copies seatings), ∀ pp : PublicParameters, let All (place : pp.Place) := ((pp.kit place.1).room place.2.1).Admitted place.2.2
    (∀ place batch slot x, All place batch → batch[slot]? = some x → ∃ r ≤ (seatings pp).bound place x, (seatings pp).slot place x r = slot) ∧
    ∀ passes : pp.Passes copies, ∃ weights, ∀ safeguards place x, HasRoom All place [x] → (runs pp passes).Deals weights safeguards place x := by
  obtain ⟨rule⟩ := OwnCounts.Proof.rulesExist (copies := copies)
  let All (pp : PublicParameters) (place : pp.Place) := ((pp.kit place.1).room place.2.1).Admitted place.2.2
  let dealer (pp : PublicParameters) := (AsRun.Proof.reaching_deals (Admits := All pp) (fun m => ((pp.kit m.1).room m.2.1).schedules.slots) pp.Model pp.Safeguards).some
  refine ⟨_, fun pp passes => ⟨0, fun _ => rule pp passes, (dealer pp).batch, fun w s m x room r le => ((dealer pp).fits w s m x (fun y u => (room y u).imp fun _ => .imp_left And.right) r le).imp_left
    (⟨(room _ (.head _)).choose_spec.1.1, ·⟩)⟩, fun pp => ⟨AsRun.Proof.reaching_all fun _ _ => AsRun.Proof.short, fun passes => ?_⟩⟩
  obtain ⟨w, quiet⟩ := Final.Beside.someQuiet passes.oneFrame
  exact ⟨w, fun s place x room r le => ((dealer pp).fits w s place x room r le).imp_left fun y _ => (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mp
    (Final.Rooms.Proof.fitted (Beside.Proof.staff (rule pp passes) w s place.1) place.2 (w.1 _, s.1 _) _ (quiet s.1 place.1 _) y)⟩
end KL.Keyed.AsRun.Kits
