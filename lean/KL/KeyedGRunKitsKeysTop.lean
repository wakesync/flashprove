-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeysTop.lean: the single theorem for kits with their own N and links, for the prover of KL/KeyedGRunKitsTop with all draws from keys that the kits share. Indexer, verifiers, openings, extractor and simulator are those of KL/KeyedGRunKitsTop (sameVerifier); so are its limits, but for those on keys.
One key schedule (KL/KeyPlan) gives the draw of the rule and all draws of the commitments, batches and links of all kits; a value that it keeps at one kit's turn may serve at another's.
Limits. Those at the head of KL/KeyedGRunTop on keys hold: the schedule reads its draws and, from the first turn on, secrets, kit, requests and the provider's hash answers in batches and links; the slot's draw is fresh, and so are seeds and lasting keys; that the programs' PRF keys follow such a schedule is a reading.
The kits run in one unbroken state, turn after turn: sites that hold copies of the keys and run apart aren't covered, nor the published key. No program is tied to this prover. -/
import KL.KeyedGRunKitsKeysBelow
import KL.KeyedGRunKitsTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
variable [Lifetime] {J : Final.Beside} {seating} (run : Run J seating) (keys : KeyPlan (tagged J).Turn) {Key : Type} (key : Key → (seals J).Place × ℕ) (standIn : J.StandIn)
variable (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets) {links N : Fin (J.last + 1) → ℕ} {turns : ℕ}
  (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) {ζ}
  (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ)
include rooms room all within some few le'
/-- **Completeness and zero knowledge for all right requests that it deals**, also in first rooms; the premises of NamedByKey.inOrder_secure. Keys add turns^2 / 2^195. -/
theorem Run.fromKeys_fitting : let kitOf name := (key name).1.1; let budget := byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns; let X := run.fromKeys keys key standIn; let A := X.linking.argument kitOf
    Completeness (run.fitting key).withLinks A budget 0 ∧ ZeroKnowledge (run.fitting key).withLinks A budget (X.simulator.linked kitOf) fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed.1
  let names := (seals J).names key
  let R := run.fitting fun name => (untagged J (names name).1, (names name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := ⟨rfl, rfl⟩
  have fits {i w s kit m l} (k : ((run.rules i).routines w s kit).troupe.Fits (w.1 kit, s.1 kit) m l) : (Proof.staff (run.rules i) w s kit).troupe.Fits (w.1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have hidden := Kits.zeroKnowledgeFromKeys (K := tagged J) (first := J.making) (p := fun i => (run.rules i).onceProvider) (key := names) (plan := keys) (seating := seating.on (untagged J)) (company := fun w s m => run.dealer.batch w s (untagged J m))
    (R := R) (admits := fun w s kit m l => ∀ i, (Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m l) (tells := fun w s kit => (Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    ((outers J).serving run.provider) (fun i => Proof.onceBegun (run.rules i)) (fun w s i => Proof.onceStill w s (run.rules i)) within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (Proof.staff (run.rules 0) w s _) (key name.1).1.2 name.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) fun w s => Proof.keysHide run.rules keys w s formed.1 room standIn kits
  refine ⟨Kits.Steps.completeness (Y := outers J) (provider := run.provider) (key := key) Kits.withinDealing (Kits.Outers.Proof.opens run.opens) (run.fitting_secure key standIn rooms room all within some few le').1,
    Fitting.upTo (Kits.Steps.zeroKnowledge (Y := outers J) (provider := run.provider) (key := key) same ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf key) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden (run.named key standIn).extractor) fun q le => ?_⟩
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq_of_le (by ring) (add_le_add (slotError_le.trans le') le_rfl)
/-- All four, for requests with room in a total room. -/
theorem Run.fromKeys_secure (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (masters : J.guards ≤ 16) :
    (run.fromKeys keys key standIn).Secure (seatedRelation J key) (fun name => (key name).1.1) N links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
      fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1 := by
  obtain ⟨a, b⟩ := run.fromKeys_fitting keys key standIn rooms room all within some few le'
  have old := (run.secure key standIn rooms room all within some few le' one kept masters).linked
  have sub name w s x (v : (seatedRelation J key).holds name w s x) (t : (seatedRelation J key).takes name x) : (run.fitting key).holds name w s x ∧ (run.fitting key).takes name x :=
    ⟨⟨v, List.forall_mem_singleton.2 (run.deals_ofRoom w s _ _ t)⟩, trivial⟩
  exact .of_linked ⟨a.inside sub, Kits.Steps.binding (Y := outers J) old.binding, Kits.Steps.soundness (Y := outers J) old.soundness, b.inside sub⟩
end KL.Keyed.Beside
namespace KL.Keyed.AsRun.Kits.WithKeys
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open OwnCounts (Planner PublicParameters)
variable [Lifetime] {copies : ℕ}
/-- **Indexer, verifiers, openings, extractor and simulator are those without keys**, so the ties to the programs hold here, and the simulator follows no key schedule. -/
theorem sameVerifier {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.Place} (run : Beside.Run passes.beside seating) (keys) :
    let own := keyed passes run keys; let other := AsRun.Kits.keyed passes run; let A := own.linking.argument pp.kitOf; let B := other.linking.argument pp.kitOf; let S := own.simulator; let S' := other.simulator
    (A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧
      A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll) ∧
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Keyed.Kits.Steps.same (Y := Beside.outers passes.beside) (provider := run.provider) ..
/-- **Not empty**: key schedules exist; runs by AsRun.Kits.notEmpty, and the check passes by Counting.notEmpty. -/
theorem notEmpty : Nonempty (KeyPlans copies) := ⟨fun _ _ => .sample _ (fun _ => []) fun _ => []⟩
end KL.Keyed.AsRun.Kits.WithKeys
