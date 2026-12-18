-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOneCountBeside.lean: batches with one count for the kits of KL/FinalKits: all four properties, and one request at each place. After KL/ArchBatchKitsBeside and KL/KeyedOnceKitsSealed. -/
import KL.ArchBatchOneCountKits
import KL.ArchBatchKitsBeside
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.OneCount
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open CommitAndProve (BatchOf)
open KL.Keyed.Beside
open KL.Keyed.Beside.Proof (staff onceStill)
variable [Lifetime] {J : Final.Beside} {count : ℕ} (rules : Fin (count + 1) → Keyed.Beside.Rule J) {Key : Type} (key : Key → (seals J).Place) (home : ∀ kit, (J.sets kit).Places) (standIn : J.StandIn)
/-- **Steps for the kits of KL/FinalKits.** The provider draws one of the rules. -/
def beside : Batched 256 Key J.Weights (Safeguards J) Asked Unit :=
  batched (outers J) (Beside.provider rules) key home (index J (roomOf (Kits.zero (wide (outers J) key home)))) (Sets.extractor J.sets) (safeguardsExtractor J) (slotsInner standIn) Lifetime.turns
theorem beside_blind : (beside rules key home standIn).byKey.simulator.toSimulator.ReadsOnly BatchOf.marked := blind (Y := outers J) (model := Sets.extractor J.sets) (safeguards := safeguardsExtractor J)
variable (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (all : Sets.AllFormedOnce J.sets)
include rooms all
theorem beside_secure (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (masters : J.guards ≤ 16) (room : J.HasRoom) {N links turns}
    (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (J.last + 1) ≤ Lifetime.turns) {ζ}
    (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ) :
    (beside rules key home standIn).named.Secure (batchRelation key (Valid J) (IsVerdict J) (Admits J)) N links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have := Lifetime.most
  let wider : Key × Option (Fin (J.last + 1)) → (seals J).Place := wide (outers J) key home; let P := Beside.provider rules; let I := index J (roomOf (Kits.zero wider))
  let R := batchRelation key (Valid J) (IsVerdict J) (Admits J)
  let R' : Relation (Key × Option (Fin (J.last + 1))) J.Weights (Safeguards J) (BatchOf Asked) Unit := AtOnce.named R
  have asked : Beside.Asks rules wider R' := by
    rintro w s ⟨name, _ | kit⟩ batch a b; · exact ⟨Beside.fits_ofRoom rules w s b.1, a⟩
    exact nomatch b.2
  refine secure (Y := outers J) (provider := P) (index := I) (R := R) few.2.1 ?_ (bound (Y := outers J) (once_secure (Kits.zero wider) (rules 0) standIn one kept masters rooms room all within few le').linked.binding)
    (sound (Y := outers J) (taggedJoins one) (fun _ => rfl) (Holds := Valid J) (Tells := IsVerdict J) (Admits := Admits J) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) (onceHonest all.2.1) (sealedGameOnce rooms all (roomOf (Kits.zero wider)) masters kept)
      fun h name => (index_honest formed.2 (roomOf (Kits.zero wider)) h (name, none) (key name).2.2).taken) ?_
  · refine Kits.aheadServes (Y := outers J) (provider := P) (key := wider) (fun _ => rfl) (onceHonest formed.1) ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
      (fun h name => index_honest formed.2 (roomOf (Kits.zero wider)) h name (wider name).2.2) (fun w s => ?_) fun x => Beside.servesHeld asked x formed.1 within (fun _ => few.1) few.2.2
    refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (Keyed.Kits.Outers.ByKit.opening (Y := outers J) (key := Kits.zero wider) (index := I) (Beside.opened rules) w s)
    simp only [openExp, Argument.withKeys, Kits.Proof.ahead_index, Keyed.Kits.Outers.ByKit.index_eq, CommitAndProve.Preprocessing.Proof.bind_assoc]; rfl
  have hidden := Kits.directHides (K := Keyed.Beside.tagged J) (first := J.making) (p := fun i => (rules i).onceProvider) (key := Kits.tagged (seals J) wider) (R := withTags Tag R') (fun i => onceStarts (rules i)) (fun w s i => onceStill w s (rules i)) (links := fun _ => links) (N := fun _ => N) within
    (count := Lifetime.turns) (parts := 2 ^ 54) (each := 2 ^ 24) ⟨few.2.2, by have := few.2.2; omega⟩ (fun w s name batch a b => asked.told (Final.Beside.Proof.formedOfOnce formed.1) w s name batch a b) fun w s => (Beside.slotsHide rules w s formed.1 room standIn kits).underRule endRule_rare
  refine Fitting.upTo (Kits.aheadHides (Y := outers J) (provider := P) (key := wider) ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf (Kits.zero wider)) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden) fun q le => ?_
  have : turns * ((Keyed.Beside.tagged J).last + 1) * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few.2.2 (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact slotError_le.trans le'
theorem beside_places : let X := (beside rules key home standIn).byKey
    X.batching.SameAtEachPlace X.extractor Asked.Same (fun a b => indexedError (a + b)) ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => indexedError (a + b) :=
  have formed := (formedOnce all).1
  places (Y := outers J) (fun kit mode => Rooms.slotted (rooms := J.sets kit) mode) (Once.Proof.few_both (index_few formed _ rooms) (make_few formed (fewKits rooms))) (fun kit => Rooms.fewBatch (formed kit).1) ⟨by norm_num, le_rfl⟩
end KL.Keyed.InBatches.OneCount
