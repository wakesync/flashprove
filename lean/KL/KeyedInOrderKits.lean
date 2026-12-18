-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderKits.lean: the single theorem for kits, where the provider first tries a first program of the kit that is asked. Inputs, planner, keys and claims are those of KL/KeyedOnceKitsSealed. -/
import KL.KeyedInOrderRooms
import KL.KeyedOnceTopKits
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
theorem aheadHides {K : Kits} {Y : K.Outers} {provider : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)} {first each turns links N n m : ℕ}
    {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) {S : (Kits.linking (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ}
    (hidden : ZeroKnowledge R.withLinks (Kits.linking (Y.serving provider) (Y.seals.names key)).argument (renewing links N turns) S.linked ζ) : let O := Y.ahead provider key index
    ZeroKnowledge R'.withLinks O.linking.argument (renewing links N turns) (O.simulator (Y.seals.simulator _ key index S)).linked fun q => ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  intro O
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) m Any := FewAlg.bind once (fun x _ => pastes x) le_rfl
  exact CommitKeys.zeroKnowledge (fun f => ⟨_, Kits.Outers.Proof.index_run f⟩) brief (Kits.Seals.zeroKnowledge (X := Y.seals) (provider := Y.serving provider) (key := key) same short hidden)
variable [Lifetime] {J : Final.Beside} (rule : Rule J) {Key : Type}
def fitting (key : Key → (kits J).Place × ℕ) : Relation Key J.Weights (Safeguards J) Request Unit :=
  Fitting.relation key (Valid J) (IsVerdict J) fun w s m => (Final.Rooms.Proof.adopting (rule.routines w s m.1)).troupe.Fits (w.1 _, s.1 _) m.2
variable (formed : J.FormedOnce) (key : Key → (tagged J).Place × ℕ) {links N turns : ℕ} (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches)
include formed within
set_option maxHeartbeats 800000 in
theorem fittingServes (made : J.Made) (some : 1 ≤ N) (few : turns ≤ Lifetime.turns) :
    Completeness (fitting rule fun name => (untagged J (key name).1, (key name).2)).withLinks (Kits.linking ((outers J).heldBy made (rule.onceProvider made)) key).argument (renewing links N turns) 0 := by
  let own w s kit := Final.Rooms.Proof.adopting (rule.routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  refine Kits.completeness (K := (outers J).held made) (provider := (outers J).heldBy made (rule.onceProvider made)) (budget := (J.site · |>.budget)) (draw := J.masters) (outset := rule.onceOutset made)
    (admits := fun w s kit => (own w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (onceStarts rule made) (onceBegins rule made F) (heldOpens (onceOpens rule made)) (onceFirstSlot rule made)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, some.trans (within kit).2⟩) (fun w s kit => ?_) (fun name w s request right _ => ?_) fun w s kit => onceServes rule kit (made kit) (formed kit) w s _ _
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own w s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (OneSetup.Proof.idle _))⟩
  · exact ⟨(Final.Keyed.Proof.fits (F _) ..).2 right.2, right.1.1, right.1.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1.1).unique is (right.1.2 bits e)⟩
theorem fittingHides (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32) (few : turns * (J.last + 1) ≤ Lifetime.turns) : let P := (outers J).serving rule.onceProvider
    ZeroKnowledge (fitting rule fun name => (untagged J (key name).1, (key name).2)).withLinks (Kits.linking P key).argument (renewing links N turns) (Kits.simulator P key (onceInner standIn) Lifetime.turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then onceError J else 1 := by
  have f := Final.Beside.Proof.formedOfOnce formed
  refine Kits.zeroKnowledge (K := tagged J) (admits := fun w s kit => (Proof.staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit)) (tells := fun w s kit => (Proof.staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Kits.starts_behind (first := J.making) (onceStarts rule)) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v _ => ?_) fun w s => Proof.onceHides rule w s formed room standIn kits
  have fits : (Proof.staff rule w s _).troupe.Fits (w.1 _, s.1 _) (untagged J (key name).1).2 _ := v.2
  exact ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (key name).1.2.2.2 fits v.1.1).imp fun _ => .imp_right fun k bits asked => k bits (v.1.2 bits asked)⟩
omit formed key in
theorem fitting_once (key : Key → (seals J).Place × ℕ) (standIn : J.StandIn) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets) (few : 1 ≤ N ∧ turns * (J.last + 1) ≤ Lifetime.turns) {ζ}
    (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ) : let X := once key rule standIn
    Completeness (fitting rule key).withLinks X.linking.argument (renewing links N turns) 0 ∧ ZeroKnowledge (fitting rule key).withLinks X.linking.argument (renewing links N turns) X.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms
  have fewer := (Nat.le_mul_of_pos_right _ J.last.succ_pos).trans few.2
  let R := fitting rule fun name => (untagged J ((seals J).names key name).1, ((seals J).names key name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (fitting rule key).holds name ∧ R.takes (name, tag) = (fitting rule key).takes name := ⟨rfl, rfl⟩
  refine ⟨Kits.Outers.completeness (Y := outers J) (provider := rule.onceProvider) (key := key) (fun _ => rfl) (onceHonest formed.1) same ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
      (fun h name => index_honest formed.2 (roomOf key) h name (key name).1.2.2) (onceOpens rule) fun x => fittingServes rule formed.1 _ within x few.1 fewer,
    Fitting.upTo (aheadHides (Y := outers J) (provider := rule.onceProvider) (key := key) same (make_few formed.1 kits) (pastes_few formed.1 kits) ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf key) rooms).2⟩
      (fittingHides rule formed.1 _ within room standIn kits few.2)) fun q le => ?_⟩
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul fewer (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact onceError_le.trans le'
end KL.Keyed.Beside
namespace KL.Keyed.InOrder.Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open SeveralKits (Par Planner PublicParameters)
/-- In each kit, for all places, those that are tried first. It is public, as the planner is. -/
abbrev Order : Type := ∀ (pp : PublicParameters) kit, (pp.kit kit).Mode → (pp.kit kit).Mode
def Order.key (order : Order) {pp : PublicParameters} (key : pp.Key) : pp.Key := (⟨key.1.1, order pp key.1.1 key.1.2⟩, key.2)
/-- **The bit**: whether the try is kept. It may follow the one model and all safeguards. -/
abbrev Bit : Type := ∀ pp : PublicParameters, pp.Key → pp.Model → pp.Safeguards → Request → Bool
variable [Lifetime] (copies : ℕ) (order : Order) (kept : Bit)
/-- **The indexer's check**: that of KL/KeyedOnceKitsSealed, and the order's in each kit. -/
structure Passes (pp : PublicParameters) : Prop where
  once : Once.Kits.Passes copies pp
  ordered : ∀ kit, Ordered (pp.kit kit) (order pp kit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: a rule, and a try that is kept only where a first program has tables. -/
structure Provider where
  rule : SeveralKits.Rule copies
  attempt : ∀ pp (passes : pp.Passes copies), Try (pp.relation.showing (kept pp)) (Once.Kits.keyed passes (rule pp passes)).argument
  fits : ∀ pp (passes : pp.Passes copies) key weights safeguards request, pp.relation.holds key weights safeguards request → pp.relation.takes key request → kept pp key weights safeguards request →
    ((rule pp passes).routines weights safeguards key.1.1).FirstFits (order pp key.1.1 key.1.2) key.2 request
variable {copies}
/-- The bit of the service: the routine's own tables meet the rules of the first program. -/
def ownTables (rule : SeveralKits.Rule copies) : Bit := fun pp key weights safeguards request => ∃ passes : pp.Passes copies, ∀ string, ((rule pp passes).routines weights safeguards key.1.1).FirstMeets (order pp key.1.1 key.1.2) key.2 request string
variable {order kept} (provider : Provider copies order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : Named 256 pp.Key pp.Model pp.Safeguards Request Bool := (Once.Kits.keyed passes (provider.rule pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : Named 256 pp.Key pp.Model pp.Safeguards Request Bool := .ifPasses (Passes copies order pp) fun passes => keyed provider passes.once.toPasses
variable {pp : PublicParameters} (passes : Passes copies order pp)
include passes in
theorem Passes.claims (key : pp.Key) (w s r) : pp.relation.holds (order.key key) w s r = pp.relation.holds key w s r := congrFun₃ ((passes.ordered key.1.1).claims key.1.2 key.2) (w.1 _) (s.1 _) r
end KL.Keyed.InOrder.Kits
