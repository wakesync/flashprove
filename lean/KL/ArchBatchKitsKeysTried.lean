-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsKeysTried.lean: the batches of KL/ArchBatchKitsTried for a prover whose draws come from PRF keys that the kits share. Keys add turns^2 / 2^195. After KL/KeyedGRunKitsKeysJoined, whose limits on keys hold. -/
import KL.ArchBatchKitsKeysHides
import KL.ArchBatchKitsTried
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Beside
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open CommitAndProve (BatchOf)
open KL.Keyed.Beside
open KL.Keyed.Beside.Proof (staff onceStill onceBegun onceAsks)
local notation "zero" => Kits.zero
variable {J : Final.Beside} {count : ℕ} (rules : Fin (count + 1) → Keyed.Beside.Rule J) (keys : KeyPlan (Keyed.Beside.tagged J).Turn) {Key : Type} (key : Key → (seals J).Place) [Lifetime]
abbrev steps : Kits.Steps (Keyed.Beside.tagged J) := .fromKeys J.making (fun i => (rules i).onceProvider) keys
/-- Beside.batched, with its draws from keys. -/
def fromKeys (standIn : J.StandIn) : BatchedByKey 256 Key J.Weights (Safeguards J) Asked Unit (Fin (J.last + 1)) :=
  (steps rules keys).batched (outers J) (provider rules) key (index J (roomOf (zero key))) (Sets.extractor J.sets) (someSafeguards J) (slotsInner standIn) Lifetime.turns
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
set_option maxHeartbeats 800000 in
theorem keysHide (w : J.Weights) (s : Safeguards J) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32) :
    ZeroKnowledgeBy (I := (Keyed.Beside.tagged J).slotFace) (slotsInner standIn).perAsk
      (Keyed.Proof.FromKeys.derived (K := Keyed.Beside.tagged J) J.making (fun i => (rules i).onceProvider) (J.site · |>.budget) J.masters (fun i => (rules i).onceOutset) keys w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) Lifetime.turns Indexed.Proof.most (2 ^ 54)) (slotError J + Lifetime.square / 2 ^ 195) := by
  have few : J.making.asExperimentStep.QueryBound (2 ^ 47) := ManyProofsKit.qb_mono (by omega) (Final.Beside.Proof.cheapOwn formed).1
  have k := Keyed.Kits.derivedHides (K := Keyed.Beside.tagged J) (p := fun i => (rules i).onceProvider) (outset := fun i => (rules i).onceOutset) keys few (fun i made => onceAsks (rules i) made (Final.Beside.Proof.formedOfOnce formed) room w s) (slotsHide rules w s formed room standIn kits)
  refine ZeroKnowledgeBy.mono' k ?_
  have price : KeyPlan.price (Indexed.Proof.most + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Indexed.Proof.most + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54 = 2 ^ 65 + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * (2 ^ 50 + 2 ^ 54) by simp only [Indexed.Proof.most]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  exact le_of_le_of_eq (add_le_add (add_le_add le_rfl price) le_rfl) (add_right_comm ..)
variable {rules key} {R : Relation Key J.Weights (Safeguards J) (BatchOf Asked) Unit} {links N : Fin (J.last + 1) → ℕ} {turns : ℕ}
  (standIn : J.StandIn) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets)
  (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) {ζ}
  (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ)
omit [Lifetime] in
theorem openedFromKeys {I} (w s) : CommitAndProve.Pr (openExp (Kits.Steps.aheadLinked (steps rules keys) (outers J) (provider rules) key I) w s) (fun _ => {Option.some false}) ≤ 0 := by
  let P (made : J.Made) : (Keyed.Beside.tagged J).Provider := .dealing (fun i => (rules i).onceProvider made) ⟨fun _ _ => 0, fun _ _ _ => 0⟩ fun _ _ _ alone _ => [alone]
  exact le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) (Kits.Steps.open_eq (Y := outers J) P w s)) (Keyed.Kits.Steps.opening (Y := outers J) (provider := P) (key := zero key) (index := I) (Keyed.Kits.withinDealing (plan := keys)) (fun w s r h => onceOpens (rules r.2.1) r.1 w s r.2.2 h) w s)
include rooms all within some few in
theorem servesFromKeys (asked : Asks rules key R) : Completeness R.withLinks ((fromKeys rules keys key standIn).named.linking.argument fun name => (key name).1) (Kits.budgetOf (fun name => (key name).1) turns links N) 0 := by
  have formed := formedOnce all
  refine Kits.Steps.ownServes (Y := outers J) J.keeps (Kits.Steps.aheadServes (Y := outers J) (provider := provider rules) Kits.withinDrawn (openedFromKeys keys) ?_)
  refine Kits.aheadServes (Y := outers J) (provider := provider rules) (key := key) (fun _ => rfl) (onceHonest formed.1) ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
    (fun h name => index_honest formed.2 (roomOf (zero key)) h name (key name).2.2) (fun w s => ?_) fun x => servesHeld asked x formed.1 within some few
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (Keyed.Kits.Outers.ByKit.opening (Y := outers J) (key := zero key) (index := index J (roomOf (zero key))) (opened rules) w s)
  simp only [openExp, Argument.withKeys, Kits.Proof.ahead_index, Keyed.Kits.Outers.ByKit.index_eq, CommitAndProve.Preprocessing.Proof.bind_assoc]; rfl
include rooms room all within few le' in
theorem hidesFromKeys (asked : Asks rules key R) : let X := (fromKeys rules keys key standIn).named; let kit name := (key name).1
    ZeroKnowledge R.withLinks (X.linking.argument kit) (Kits.budgetOf kit turns links N) (X.simulator.linked kit) fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have := Lifetime.most
  have hidden := Kits.hidesFromKeys (K := Keyed.Beside.tagged J) (first := J.making) (p := fun i => (rules i).onceProvider) (key := Kits.tagged (seals J) key) (plan := keys) (R := withTags Tag R) ((outers J).serving (provider rules))
    (fun i => onceBegun (rules i)) (fun w s i => onceStill w s (rules i)) within (count := Lifetime.turns) (parts := 2 ^ 54) (each := 2 ^ 24) ⟨few, by omega⟩
    (fun w s name batch a b => asked.told (Final.Beside.Proof.formedOfOnce formed.1) w s name batch a b) fun w s => keysHide rules keys w s formed.1 room standIn kits
  refine Kits.Steps.ownHides (Y := outers J) (Fitting.upTo (Kits.Steps.aheadHides (Y := outers J) (provider := provider rules) (key := key) ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf (zero key)) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden) fun q le => ?_)
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq_of_le (by ring) (add_le_add (slotError_le.trans le') le_rfl)
end KL.Keyed.InBatches.Beside
namespace KL.Keyed.InBatches.Joined.WithKeys
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open Keyed.OwnCounts (Planner PublicParameters)
open Keyed.InOrder.OwnCounts (Order)
variable [Lifetime] {copies : ℕ} {pp : PublicParameters} {order : Order}
/-- The steps without tries. -/
def own (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) (keys : KeyPlan (Keyed.Beside.tagged passes.beside).Turn) : BatchedByKey 256 pp.Place pp.Model pp.Safeguards Asked Unit pp.Kit :=
  Beside.fromKeys (J := passes.beside) rules keys id passes.standIn
variable (copies order) in
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: rules to draw from, a key schedule, and a try that is kept only where a first program has tables. -/
structure Provider (kept : Bit) where
  count : ℕ
  rules : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Fin (count + 1) → Keyed.Beside.Rule passes.beside
  keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), KeyPlan (Keyed.Beside.tagged passes.beside).Turn
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), (own passes (rules pp passes) (keys pp passes)).batching.Try ((relation pp).inBatches (hasRoom pp) (kept pp))
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) place w s (batch : BatchOf Asked), (∀ m ∈ batch.marked, (relation pp).holds place w s m.1) → hasRoom pp place batch.requests → kept pp place w s batch.requests →
    FirstFits passes (rules pp passes) (tried order place) w s batch.requests
variable (order) in
/-- Such providers exist, for all rules and key schedules. -/
def keeping {count} (rules : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Fin (count + 1) → Keyed.Beside.Rule passes.beside) (keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), KeyPlan (Keyed.Beside.tagged passes.beside).Turn) :
    Provider copies order (ownTables order rules) := ⟨count, rules, keys, fun pp _ => .byBit (ownTables order rules pp) fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {kept : Bit} (provider : Provider copies order kept)
def keyed (passes : pp.Passes copies) : BatchedByKey 256 pp.Place pp.Model pp.Safeguards Asked Bool pp.Kit := (own passes (provider.rules pp passes) (provider.keys pp passes)).inOrder (provider.attempt pp passes) (tried order)
/-- One pair of keys for each room. -/
def roomKeys (passes : pp.Passes copies) : RoomKeys (keyed provider passes).argument Arch.Shared.room := let P := ownRoomKeys passes (provider.rules pp passes)
  RoomKeys.triedInBatches (X := own passes (provider.rules pp passes) (provider.keys pp passes)) _ _ ⟨P.Prover, P.Verifier, P.made, P.prover, P.verifier⟩
/-- **All four**, up to one bit a batch. -/
theorem secure (passes : InOrder.OwnCounts.Passes copies order pp) : (keyed provider passes.once).named.Secure ((relation pp).inBatches (hasRoom pp) (kept pp)) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0
    (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1 :=
  have once := passes.once; let rules := provider.rules pp once; let keys := provider.keys pp once
  have sound := Kits.Steps.batchedSound (Beside.steps rules keys) (Y := Keyed.Beside.outers once.beside) (ownSound once rules)
  tried_secure passes rules (own once rules keys) (provider.attempt pp once) (Kits.Steps.steady (Y := Keyed.Beside.outers once.beside)) (provider.fits pp once)
    (Beside.servesFromKeys (J := once.beside) keys once.standIn once.rooms once.formed (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (once.each kit).requests.1) once.turns.2 (asks once rules))
    (Beside.hidesFromKeys (J := once.beside) keys once.standIn once.rooms once.room once.formed (fun _ => ⟨le_rfl, le_rfl⟩) once.turns.2 (below once) (asks once rules)) sound.1 sound.2
variable (passes : pp.Passes copies)
theorem blind : (keyed provider passes).simulator.toSimulator.ReadsOnly BatchOf.marked := BatchedByKey.inOrder_blind (Kits.Steps.blind (Y := Keyed.Beside.outers passes.beside))
theorem places : let X := keyed provider passes
    X.batching.SameAtEachPlace X.extractor Asked.Same (fun a b => indexedError (a + b)) ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => indexedError (a + b) :=
  have k := Beside.places (J := passes.beside) (rules := provider.rules pp passes) (key := id) passes.standIn passes.rooms passes.formed
  (Kits.Steps.batchedPlaces (Beside.steps (provider.rules pp passes) (provider.keys pp passes)) (Y := Keyed.Beside.outers passes.beside) k).imp BatchedByKey.inOrder_same BatchedByKey.inOrder_sameOnLinks
theorem faithful : (roomKeys provider passes).Faithful := RoomKeys.Faithful.triedInBatches (ownFaithful passes (provider.rules pp passes) :)
theorem givesKeys : (keyed provider passes).argument.GivesKeys :=
  BatchedByKey.inOrder_givesKeys (Kits.ownGivesKeys (Y := Keyed.Beside.outers passes.beside) (provider := Beside.provider (provider.rules pp passes)) (key := id) :)
end KL.Keyed.InBatches.Joined.WithKeys
