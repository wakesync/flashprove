-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsBeside.lean: batches for the kits of KL/FinalKits on common commitments: all properties, also in first rooms. After KL/KeyedGRunKitsBelow, KL/KeyedGRunKitsTop and KL/KeyedGOwnByKitTop. -/
import KL.ArchBatchKitsOwn
import KL.ArchBatchKitsHides
import KL.ArchBatchKitsServes
import KL.ArchBatchSpun
import KL.ArchBatchPlacesTop
import KL.KeyedGRunKitsTop
import KL.KeyedGJoined
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Beside
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open CommitAndProve (BatchOf)
open KL.Keyed.Beside
open KL.Keyed.Beside.Proof (staff onceStill)
local notation "zero" => Kits.zero
variable {J : Final.Beside} {count : ℕ} (rules : Fin (count + 1) → Keyed.Beside.Rule J) {Key : Type} (key : Key → (seals J).Place)
/-- **The provider** draws one of the rules for all kits. -/
def provider (made : J.Made) : (Keyed.Beside.tagged J).Provider := .drawn fun i => (rules i).onceProvider made
/-- **The argument**: digests, one kit's files, links by kit, batches. The simulator has tables and secrets of its own. -/
def batched [Lifetime] (standIn : J.StandIn) : BatchedByKey 256 Key J.Weights (Safeguards J) Asked Unit (Fin (J.last + 1)) :=
  Kits.batched (outers J) (provider rules) key (index J (roomOf (zero key))) (Sets.extractor J.sets) (someSafeguards J) (slotsInner standIn) Lifetime.turns
/-- **What is asked fits the tables of each rule**, also in a first room, and its marked requests are right. -/
def Asks (R : Relation Key J.Weights (Safeguards J) (BatchOf Asked) Unit) : Prop := ∀ w s name batch, R.holds name w s batch → R.takes name batch → let kit := (key name).1
  (∀ i, (staff (rules i) w s kit).troupe.Fits (w.1 kit, s.1 kit) (key name).2 (batch.requests.map Asked.client)) ∧ Right (Valid J (key name)) (IsVerdict J (key name)) w s batch
theorem fits_ofRoom (w s) {place : (seals J).Place} {l} (room : Admits J place l) (i) : (staff (rules i) w s place.1).troupe.Fits (w.1 place.1, s.1 place.1) place.2 l :=
  Final.Rooms.Proof.fitted (staff (rules i) w s place.1) place.2 (w.1 _, s.1 _) _ (absurd · room.1) room.2
theorem opened (made) : Keyed.Kits.Opens (provider rules made) := fun w s r h => onceOpens (rules r.1) made w s r.2 h
variable [Lifetime]
section
variable (w : J.Weights) (s : Safeguards J) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32)
include formed room kits
attribute [local irreducible] ZeroKnowledgeBy After.Wide in
set_option maxHeartbeats 800000 in
/-- As Beside.Proof.slotsHideAt, with an ask for each slot of each batch. -/
theorem slotsHideAt (rule : Keyed.Beside.Rule J) : let budget kit := (J.site kit).budget
    ZeroKnowledgeBy (I := (Keyed.Beside.tagged J).slotFace) (slotsInner standIn).perAsk
      (((Keyed.Kits.Provider.behind (K := Keyed.Beside.tagged J) J.making rule.onceProvider).whole budget (Keyed.Kits.drawBehind J.making J.masters) (Keyed.Kits.outsetBehind J.making rule.onceProvider budget rule.onceOutset) w s).asking () slotPart)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most (2 ^ 54)) (unruledError J) := by
  intro budget
  have := Lifetime.least; have := Lifetime.most
  have few : J.making.asExperimentStep.QueryBound (2 ^ 47) := ManyProofsKit.qb_mono (by omega) (Final.Beside.Proof.cheapOwn formed).1
  have k := After.Wide.hides few fun made => Final.Beside.Proof.acrossWide (Final.Beside.Proof.formedOfOnce formed) (others := fun kit => ⟨(J.site kit).provider, rfl, rfl⟩) (Final.Beside.stamped J.own made) room standIn
    (Final.Beside.Proof.tiedAdopting _ (rule.fit w s)) (q := Indexed.Proof.most) (n := 2 ^ 47) (by unfold Indexed.Proof.most; omega)
  have real := Keyed.Kits.real_behind (first := J.making) (provider := rule.onceProvider) (budget := budget) (draw := J.masters) (outset := rule.onceOutset) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => (rule.onceWhole_isBeside made w s).trans (Final.Beside.Proof.sameTagged _ _ (rule.fit w s)))).mp real
  have k := Mix.hides (I := (Keyed.Beside.tagged J).wholeFace) real (Mix.ideal_behind _) k
  let S (made : J.Made) := (Final.Beside.taggedFleetUnder standIn.tables (Final.Beside.stamped J.own made)).sites standIn.secrets
  have small made e m : (((S made).life e).Q m).slots ≤ 2 ^ 24 := KL.Keyed.Beside.Proof.onceSlots standIn _ e m
  let L : Limits (Keyed.Beside.tagged J).wholeFace.Mode := Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most (2 ^ 54)
  have k := OwnSlot.fewerRuns k (limits' := { L with parts := 2 ^ 54 + L.batches }) (fun _ _ => id) le_rfl le_rfl (show 2 ^ 54 + Lifetime.turns ≤ 2 ^ 64 by omega)
  have k := OwnSlot.askedKitsBehind S small (by norm_num) (some := fun made => (S made).slotsFrom) (ask := ()) (cut := slotPart) (fun _ => by computes) (limits := L)
    (Keyed.Kits.still_whole fun kit => Keyed.Kits.still_behind fun made => onceStill w s rule made kit) (fun b => OwnSlot.Paired.withLinks _ _) k
  exact k
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem slotsHide : ZeroKnowledgeBy (I := (Keyed.Beside.tagged J).slotFace) (slotsInner standIn).perAsk
      (Keyed.Kits.slotService (K := Keyed.Beside.tagged J) J.making (fun i => (rules i).onceProvider) (J.site · |>.budget) J.masters (fun i => (rules i).onceOutset) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) Lifetime.turns Indexed.Proof.most (2 ^ 54)) (unruledError J) :=
  undrawn (drawn_hides fun i => OwnSlot.fewerRuns (slotsHideAt w s formed room standIn kits (rules i)) (fun | ⟨_, none⟩, _, k => k | ⟨_, some _⟩, _, k => k i) le_rfl le_rfl le_rfl)
end
variable {rules key} {R : Relation Key J.Weights (Safeguards J) (BatchOf Asked) Unit} {links N : Fin (J.last + 1) → ℕ} {turns : ℕ}
/-- What the direct layer needs of a batch that is asked. -/
theorem Asks.told (asked : Asks rules key R) (formed : J.Formed) (w s) (name : Key × Tag) (batch) (a : R.holds name.1 w s batch) (b : R.takes name.1 batch) : let m := Kits.tagged (seals J) key name
    ((∀ i, (staff (rules i) w s m.1).tagged.Fits (w.1 _, s.1 _) m.2 (batch.requests.map Asked.client)) ∧ batch.length ≤ 2 ^ 24) ∧ Told ((staff (rules 0) w s m.1).tagged.best.tells (w.1 _, s.1 _)) m.2 batch :=
  let k := asked w s name.1 batch a b
  ⟨⟨fun i => (Final.Keyed.Proof.fits (formed _) ..).2 (k.1 i), Rooms.Proof.few _ _ (k.1 0)⟩, Rooms.Proof.told (staff (rules 0) w s _) (key name.1).2 name.2 (k.1 0) k.2⟩
set_option maxHeartbeats 800000 in
theorem servesHeld (asked : Asks rules key R) (made : J.Made) (formed : J.FormedOnce) (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) :
    Completeness (withTags Tag R).withLinks (Kits.directLinked (K := (outers J).held made) ((outers J).heldBy made (provider rules made)) (Kits.tagged ((outers J).heldSeals made) key)) (Kits.budgetOf (fun name => (Kits.tagged (seals J) key name).1) turns links N) 0 := by
  let own i w s kit := Final.Rooms.Proof.adopting ((rules i).routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  refine Kits.directServes (K := (outers J).held made) (p := fun i => (outers J).heldBy made ((rules i).onceProvider made)) (budget := (J.site · |>.budget)) (draw := J.masters) (outset := fun i => (rules i).onceOutset made)
    (admits := fun i w s kit => (own i w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => onceStarts (rules i) made) (fun i => onceBegins (rules i) made F) (fun i => heldOpens (onceOpens (rules i) made)) (fun i => onceInOrder (rules i) made)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i w s kit => ?_) (fun name w s batch a b => ?_) fun i w s kit => onceServes (rules i) kit (made kit) (formed kit) w s _ _
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i w s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (Keyed.OneSetup.Proof.idle _))⟩
  · have k := asked w s name.1 batch a b
    exact ⟨fun i => (Final.Keyed.Proof.fits (F _) ..).2 (k.1 i), fun m mem => ⟨(k.2 m mem).1, (k.2 m mem).1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ (k.2 m mem).1.1).unique is ((k.2 m mem).2 bits e)⟩⟩
variable (standIn : J.StandIn) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets)
  (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) {ζ}
  (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ)
include rooms all within some few in
theorem serves (asked : Asks rules key R) : Completeness R.withLinks ((batched rules key standIn).named.linking.argument fun name => (key name).1) (Kits.budgetOf (fun name => (key name).1) turns links N) 0 := by
  have formed := formedOnce all
  refine Kits.ownServes (Y := outers J) J.keeps (Kits.aheadServes (Y := outers J) (provider := provider rules) (key := key) (fun _ => rfl) (onceHonest formed.1) ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
    (fun h name => index_honest formed.2 (roomOf (zero key)) h name (key name).2.2) (fun w s => ?_) fun x => servesHeld asked x formed.1 within some few)
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (Keyed.Kits.Outers.ByKit.opening (Y := outers J) (key := zero key) (index := index J (roomOf (zero key))) (opened rules) w s)
  simp only [openExp, Argument.withKeys, Kits.Proof.ahead_index, Keyed.Kits.Outers.ByKit.index_eq, CommitAndProve.Preprocessing.Proof.bind_assoc]; rfl
include rooms room all within few le' in
theorem hides (asked : Asks rules key R) : let X := (batched rules key standIn).named; let kit name := (key name).1
    ZeroKnowledge R.withLinks (X.linking.argument kit) (Kits.budgetOf kit turns links N) (X.simulator.linked kit) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have := Lifetime.most
  have hidden := Kits.directHides (K := Keyed.Beside.tagged J) (first := J.making) (p := fun i => (rules i).onceProvider) (key := Kits.tagged (seals J) key) (R := withTags Tag R) (fun i => onceStarts (rules i)) (fun w s i => onceStill w s (rules i)) within
    (count := Lifetime.turns) (parts := 2 ^ 54) (each := 2 ^ 24) ⟨few, by omega⟩ (fun w s name batch a b => asked.told (Final.Beside.Proof.formedOfOnce formed.1) w s name batch a b) fun w s => (slotsHide rules w s formed.1 room standIn kits).underRule endRule_rare
  refine Kits.ownHides (Y := outers J) (Fitting.upTo (Kits.aheadHides (Y := outers J) (provider := provider rules) (key := key) ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf (zero key)) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden) fun q le => ?_)
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact slotError_le.trans le'
section
variable (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (masters : J.guards ≤ 16) (common : J.Common)
include rooms all one kept masters
theorem game : OnDigests ((Once.both (index J (roomOf (zero key))) (outers J).make).underRule endRule) (WrongOnDigests J) indexedError := by
  have game := onDigests rooms all (roomOf (J := J) (zero key)) masters one kept
  rwa [← (KL.Keyed.Beside.Proof.indexingOnce rooms all (roomOf (J := J) (zero key))).1.2] at game
include common
theorem sound {R : Relation Key J.Weights (Safeguards J) Asked Unit} {takes} (right : ∀ name w s r, (relation key (Valid J) (IsVerdict J) (Admits J)).holds name w s r → R.holds name w s r) : let X := (batched rules key standIn).named; let kit name := (key name).1
    Soundness (R.inBatches takes fun _ _ _ _ => ()).withLinks (X.linking.argument kit) (X.linking.extractor kit X.extractor) fun a b => indexedError (a + b) :=
  Kits.ownSound (Y := outers J) (joinsAlone common) (onceHonest all.2.1) (game rooms all one kept masters) (fun _ => rfl) (fun name w s r a b => right name w s r ⟨a, b⟩)
    fun h name => (index_honest (formedOnce all).2 (roomOf (zero key)) h name (key name).2.2).taken
include room within some few le' in
theorem binds : let X := (batched rules key standIn).named; let kit name := (key name).1; Binding (X.linking.argument kit) (X.linking.extractor kit X.extractor) fun a b => indexedError (a + b) := by
  have old := (Keyed.Kits.Outers.Own.ByKit.secure (Y := outers J) (joinsAlone common) (onceHonest all.2.1) (game rooms all one kept masters) (fun _ => rfl) (Holds := Valid J) (Tells := IsVerdict J) (Admits := Admits J)
    (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) (fun h name => (index_honest (formedOnce all).2 (roomOf (zero key)) h name (key name).2.2).taken) J.keeps someSafeguards_ofAll
    (byKit_secure (zero key) (rules 0) standIn one kept masters rooms room all within some few le')).linked
  exact Kits.ownBinding (Y := outers J) (Joined.Proof.anyProvider (Y := outers J) (other := provider rules) _
    ((outers J).namedByKit (provider rules) (zero key) _ (Sets.extractor J.sets) (safeguardsExtractor J) (onceInner standIn) 0).simulator ⟨old.binding, old.soundness⟩).1
end
include rooms all in
theorem places : let X := batched rules key standIn
    X.batching.SameAtEachPlace X.extractor Asked.Same (fun a b => indexedError (a + b)) ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => indexedError (a + b) :=
  have formed := (formedOnce all).1
  have a kit mode := Rooms.slotted (rooms := J.sets kit) mode; have b := Once.Proof.few_both (index_few formed (roomOf (zero key)) rooms) (make_few formed (fewKits rooms)); have c kit := Rooms.fewBatch (formed kit).1
  ⟨Kits.sameAtEachPlace (Y := outers J) a b c ⟨by norm_num, le_rfl⟩, Kits.sameOnLinks (Y := outers J) a b c ⟨by norm_num, le_rfl⟩⟩
end KL.Keyed.InBatches.Beside
