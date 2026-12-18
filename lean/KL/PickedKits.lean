-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKits.lean: completeness and zero knowledge of the single theorems for kits and for keys that share a commitment, where inputs and secrets are picked after queries. After KL/KeyedOnceKitsHidden, KeyedGRunKitsBelow, KeyedGRunKitsKeysTop and KeyedGRunKitsKeysJoined. -/
import KL.PickedKitsWraps
import KL.PickedWide
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
variable {J : Final.Beside} {l : QueryLog} {X : Type} (standIn : J.StandIn) (first : DeterministicOracleAlgorithm X) (bytes : X → J.Seal)
abbrev sitesAt (x : X) := (Final.Beside.taggedFleetUnder standIn.tables (bytes x)).sites standIn.secrets
/-- onceInner, begun on given answers. -/
def firstFrom (l : QueryLog) : (tagged J).Inner := .behind (first.asExperimentStep.withValues (l.lookup ·)) fun x table => (sitesAt standIn bytes x).firstSlotsFrom 1 (Given.joined l table)
/-- slotsInner, begun on given answers. -/
def slotsFrom (l : QueryLog) : (tagged J).BySlot := .behind (first.asExperimentStep.withValues (l.lookup ·)) fun x table => (sitesAt standIn bytes x).slotsFrom (Given.joined l table)
variable [Lifetime]
variable (J) in
/-- The error without the searches that may fail. -/
def plainError : ℝ≥0∞ := J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))
theorem plainError_le {copies : ℕ} : (copies * (9 * Lifetime.turns) / 2 ^ 160 + (Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) : ℝ≥0∞) + 5 * (1 / 2 ^ 250) ≤ (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 := by
  rw [add_mul (copies : ℝ≥0∞), ENNReal.add_div, add_assoc, add_assoc (_ / _)]; refine add_le_add le_rfl ?_; simp only [Indexed.Proof.most]; over_turns
namespace Proof
variable {standIn first bytes} (rule : Rule J) (w : J.Weights) (s : Safeguards J) (formed : J.Formed) (room : J.HasRoom) {n} (few : first.asExperimentStep.QueryBound n) (le : l.length + n ≤ 2 ^ 67) {t : Service (tagged J).wholeFace}
  (real : Mix.Real first.asExperimentStep t fun x => Final.Beside.taggedBesideUnder (tables rule w s) (bytes x) (Final.Beside.secrets s.1 w))
include formed room few le real
attribute [local irreducible] ZeroKnowledgeAtValuesBy After.Wide in
set_option maxHeartbeats 800000 in
theorem wholeAt : Hidden (I := (tagged J).wholeFace) l (.behind (first.asExperimentStep.withValues (l.lookup ·)) fun x table => (sitesAt standIn bytes x).simulatorFrom (Given.joined l table)) t
    (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))) (Final.Beside.Proof.taggedLimits (tables rule w s) (Final.Beside.secrets s.1 w) Indexed.Proof.most) (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + 2 * stuckAt l) := by
  have := Lifetime.least
  have k x := Final.Beside.Proof.acrossTight formed (others := fun kit => ⟨(J.site kit).provider, rfl, rfl⟩) (bytes x) room standIn (Final.Beside.Proof.tiedAdopting _ (rule.fit w s)) (q := Indexed.Proof.most) (n := 2 ^ 67) (by unfold Indexed.Proof.most; omega)
  exact Given.behind (I := (tagged J).wholeFace) (S := fun x => (sitesAt standIn bytes x).simulatorFrom) few real (Mix.ideal_behind _) fun x l' u => ofWide (k x) (u.trans le)
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
set_option maxHeartbeats 800000 in
theorem firstAt : Hidden (I := (tagged J).wholeFace) l (firstFrom standIn first bytes l) ((t.underRule endRule).trimming (firstSlots 1))
    (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit)))) (Final.Beside.Proof.taggedLimits (tables rule w s) (Final.Beside.secrets s.1 w) Indexed.Proof.most) (plainError J + 3 * stuckAt l) := by
  have k := OwnSlot.kitsAt (sitesAt standIn bytes) 1 (fun x => onceSlots standIn (bytes x)) (some := fun x => (sitesAt standIn bytes x).firstSlotsFrom 1) (trim := firstSlots 1) (fun _ => by computes) (wholeAt (standIn := standIn) rule w s formed room few le real).underRule
  refine Hidden.mono k (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (show Indexed.Proof.most ≤ Indexed.Proof.most + Lifetime.turns * 2 ^ 24 from le_self_add)) _)) ?_)
  rw [plainError, show (Final.Beside.Proof.taggedLimits (tables rule w s) (Final.Beside.secrets s.1 w) Indexed.Proof.most).batches = Lifetime.turns from rfl]; ring
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
set_option maxHeartbeats 800000 in
theorem slotsAt (still : t.Still) : Hidden (I := (tagged J).slotFace) l (slotsFrom standIn first bytes l).perAsk (t.asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
    (Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most Lifetime.turns) (plainError J + 2 * stuckAt l) := by
  have := Lifetime.most
  let L : Limits (tagged J).wholeFace.Mode := Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most Lifetime.turns
  have k := OwnSlot.fewerAt (wholeAt (standIn := standIn) rule w s formed room few le real) (limits' := { L with parts := Lifetime.turns + L.batches }) (fun _ _ => id) le_rfl le_rfl (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by omega)
  have k := OwnSlot.askedKitsAt (sitesAt standIn bytes) (fun x => onceSlots standIn (bytes x)) (by norm_num) (some := fun x => (sitesAt standIn bytes x).slotsFrom) (ask := ()) (cut := slotPart) (fun _ => by computes) (limits := L) still (fun b => OwnSlot.Paired.withLinks _ _) k
  exact Hidden.mono k (le_of_eq (add_right_comm ..))
omit formed room few le real
omit [Lifetime] in
set_option maxHeartbeats 800000 in
theorem ownReal : let budget kit := (J.site kit).budget
    Mix.Real J.making.asExperimentStep (((outers J).serving rule.onceProvider).whole budget (Kits.drawBehind J.making J.masters) (Kits.outsetBehind J.making rule.onceProvider budget rule.onceOutset) w s)
      fun made => Final.Beside.taggedBesideUnder (tables rule w s) (Final.Beside.stamped J.own made) (Final.Beside.secrets s.1 w) :=
  (congrArg (Mix.Real _ _) (funext fun made => (rule.onceWhole_isBeside made w s).trans (Final.Beside.Proof.sameTagged _ _ (rule.fit w s)))).mp
    (Kits.real_behind (first := J.making) (provider := rule.onceProvider) (budget := fun kit => (J.site kit).budget) (draw := J.masters) (outset := rule.onceOutset) w s)
end Proof
variable {Key : Type} (key : Key → (seals J).Place × ℕ) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets) (le : l.length ≤ 2 ^ 66)
/-- **The simulator for kits**, begun on given answers. -/
def onceFrom (rule : Rule J) (l : QueryLog) := let Y := outers J; let I := index J (roomOf key); let P := Y.serving rule.onceProvider
  (Y.ahead rule.onceProvider key I).simulator (Y.seals.simulator P key I (Kits.simulator P _ (firstFrom standIn J.making (Final.Beside.stamped J.own) l) Lifetime.turns))
/-- The same with links by kit and a drawn slot. -/
def Run.simulatorFrom {seating} (run : Run J seating) (l : QueryLog) := let Y := outers J; let I := index J (roomOf key); let P := Y.serving run.provider
  (Y.ahead run.provider key I).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit P key I (Kits.seatedByKit P _ (slotsFrom standIn J.making (Final.Beside.stamped J.own) l) (seating.on (untagged J)) Lifetime.turns))
include rooms all
theorem plain {provider} : Coinless (2 ^ 56) ((outers J).ahead provider key (index J (roomOf key))).argument.index := have formed := formedOnce all
  Once.Coinless.more (Kits.Outers.plain (index_plain formed.2 _) (index_few formed.1 _ rooms) ⟨make_few formed.1 (fewKits rooms), make_plain formed.1⟩) (by norm_num)
include room le
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem onceAt (rule : Rule J) {N links turns} (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (few : turns * (J.last + 1) ≤ Lifetime.turns) :
    HidesAt l (relation J key).withLinks ((outers J).ahead rule.onceProvider key (index J (roomOf key))).linking.argument (renewing links N turns) (onceFrom standIn key rule l).linked fun t => if t ≤ 2 ^ 64 then plainError J + 5 * stuckAt l else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed.1
  have fewer := (Nat.le_mul_of_pos_right _ J.last.succ_pos).trans few
  have cheap : J.making.asExperimentStep.QueryBound (2 ^ 47) := ManyProofsKit.qb_mono (by omega) (Final.Beside.Proof.cheapOwn formed.1).1
  let names := (seals J).names key
  have hidden := Kits.hiddenAt (l := l) (K := tagged J) (key := names) (R := taggedRelation J names) (admits := fun w s kit => (Proof.staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit)) (tells := fun w s kit => (Proof.staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Kits.starts_behind (first := J.making) (onceStarts rule)) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v ok =>
      have fits := Final.Rooms.Proof.fitted (Proof.staff rule w s _) (untagged J (names name).1).2 (w.1 _, s.1 _) _ (absurd · ok.1) ok.2
      ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (names name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩)
    fun w s => Proof.firstAt (standIn := standIn) rule w s f room cheap (by omega) (Proof.ownReal rule w s)
  refine HidesAt.upTo (Kits.Outers.hidesAt (Y := outers J) (provider := rule.onceProvider) (key := key) (R' := relation J key) (fun _ _ => ⟨rfl, rfl⟩) ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf key) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden) fun q u => ?_
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul fewer (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq (by ring)
attribute [local irreducible] ZeroKnowledgeAtValuesBy Service.AsksAtMost in
set_option maxHeartbeats 800000 in
theorem Run.fromKeysAt {seating} (run : Run J seating) (keys : KeyPlan (tagged J).Turn) {links N : Fin (J.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (few : turns ≤ Lifetime.turns) :
    let kitOf name := (key name).1.1; let X := (run.steps keys).named (outers J) run.provider key (index J (roomOf key)) (run.named key standIn).extractor (run.simulatorFrom standIn key l)
    HidesAt l (run.fitting key).withLinks (X.linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (X.simulator.linked kitOf) fun t => if t ≤ 2 ^ 64 then plainError J + Lifetime.square / 2 ^ 195 + 5 * stuckAt l else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed.1
  have cheap : J.making.asExperimentStep.QueryBound (2 ^ 47) := ManyProofsKit.qb_mono (by omega) (Final.Beside.Proof.cheapOwn formed.1).1
  let names := (seals J).names key
  let R := run.fitting fun name => (untagged J (names name).1, (names name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := ⟨rfl, rfl⟩
  have fits {i w s kit m l} (k : ((run.rules i).routines w s kit).troupe.Fits (w.1 kit, s.1 kit) m l) : (Proof.staff (run.rules i) w s kit).troupe.Fits (w.1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have price : KeyPlan.price (Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54 = 2 ^ 65 + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * (2 ^ 50 + 2 ^ 54) by simp only [Indexed.Proof.most]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have hides w s := Hidden.mono (Kits.derivedAt (l := l) (K := tagged J) (p := fun i => (run.rules i).onceProvider) (outset := fun i => (run.rules i).onceOutset) keys cheap (fun i made => Proof.onceAsks (run.rules i) made f room w s)
    (admits := fun kit move requests => move.elim (requests = []) fun m => ∀ i, (Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) (leak := slotLeak (leakOfAll fun kit => leakWithLinks ((Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
    (Given.drawn fun i => OwnSlot.fewerAt (Proof.slotsAt (standIn := standIn) (run.rules i) w s f room cheap (by omega) (Proof.ownReal (run.rules i) w s) (Kits.still_whole fun kit => Kits.still_behind fun made => Proof.onceStill w s (run.rules i) made kit))
      (fun | ⟨_, none⟩, _, k => k | ⟨_, some _⟩, _, k => k i) le_rfl le_rfl le_rfl)) (add_le_add (add_le_add le_rfl price) le_rfl)
  have hidden := Kits.fromKeysAt (l := l) (K := tagged J) (first := J.making) (p := fun i => (run.rules i).onceProvider) (key := names) (plan := keys) (seating := seating.on (untagged J)) (company := fun w s m => run.dealer.batch w s (untagged J m))
    (R := R) (admits := fun w s kit m l => ∀ i, (Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m l) (tells := fun w s kit => (Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    ((outers J).serving run.provider) (fun i => Proof.onceBegun (run.rules i)) (fun w s i => Proof.onceStill w s (run.rules i)) within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (Proof.staff (run.rules 0) w s _) (key name.1).1.2 name.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) hides
  refine HidesAt.upTo (Kits.Steps.hidesAt (Y := outers J) (provider := run.provider) (key := key) same ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf key) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden (run.named key standIn).extractor) fun q u => ?_
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq (by ring)
end KL.Keyed.Beside
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
variable [Lifetime] {copies : ℕ}
omit [Lifetime] in
theorem Picked.HidesAt.within {Key M G Rq Sh : Type} {R : Relation Key M G Rq Sh} {A budget S l most} {a b : ℝ≥0∞} (k : HidesAt l R A budget S fun t => if t ≤ most then a else 1) (le : a ≤ b) : HidesAt l R A budget S fun t => if t ≤ most then b else 1 :=
  HidesAt.upTo k fun _ u => (if_pos u).trans_le le
namespace Joined.WithKeys
open Keyed.OwnCounts (Planner PublicParameters)
open InOrder.OwnCounts (Order Bit)
variable {seatings : Keyed.AsRun.Kits.Seatings} {order : Order} {kept : Bit} (provider : Provider copies seatings order kept) {pp : PublicParameters}
attribute [local irreducible] Beside.Run.provider Beside.Run.steps Beside.Run.simulatorFrom in
def ownFrom (passes : pp.Passes copies) {seating : Seating pp.Place} (run : Beside.Run passes.beside seating) (keys : KeyPlan (Beside.tagged passes.beside).Turn) (l : QueryLog) : (own passes run keys).linking.Simulator Unit := let J := passes.beside
  (run.steps keys).ownWith (Beside.outers J) run.provider pp.key (index passes) (Sets.extractor J.sets) (Beside.someSafeguards J) (Joined.AsRun.below passes run).simulator (Beside.Run.simulatorFrom (J := J) passes.standIn pp.key run l)
attribute [local irreducible] own in
/-- **The simulator**, begun on given answers. -/
def simulatorFrom (passes : pp.Passes copies) (l : QueryLog) : (keyed provider passes).linking.Simulator Bool :=
  (provider.attempt pp passes).simulatorByKey order.key (ownFrom passes (provider.runs pp passes) (provider.keys pp passes) l)
attribute [local irreducible] HidesAt in
theorem _root_.KL.Keyed.Joined.triedAt {R R' : Relation pp.Key pp.Model pp.Safeguards Request Unit} {bit ζ l} (passes : InOrder.OwnCounts.Passes copies order pp) (X : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit) (attempt : Try (R.showing bit) X.argument) (runs : Covers order R R' bit)
    {S : X.linking.Simulator Unit} (k : HidesAt l R'.withLinks (X.linking.argument pp.kitOf) (budget pp) (S.linked pp.kitOf) ζ) : HidesAt l (R.showing bit).withLinks ((X.inOrder attempt order.key).linking.argument pp.kitOf) (budget pp) ((attempt.simulatorByKey order.key S).linked pp.kitOf) ζ := by
  obtain ⟨-, runs⟩ := runs
  choose asked back using fun kit => (passes.ordered kit).back
  refine HidesAt.inOrder (R' := R') (group := pp.kitOf) (tried := order.key) attempt (fun _ => rfl) k (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right takes => ?_
  obtain ⟨total, plain, first⟩ := runs key w s r right takes; have back := back _ key.1.2 total
  revert first; cases bit key w s r <;> intro first
  · exact ⟨plain, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) back.1⟩
  · exact ⟨(first rfl).2, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) (back.2 (first rfl).1)⟩
attribute [local irreducible] HidesAt Beside.Run.provider Beside.Run.steps Beside.Run.simulatorFrom Keyed.Kits.Steps.ownWith in
theorem hidesAt (passes : InOrder.OwnCounts.Passes copies order pp) {l} (le : l.length ≤ 2 ^ 66) : HidesAt l ((Keyed.AsRun.Kits.relation pp).showing (kept pp)).withLinks ((keyed provider passes.once).linking.argument pp.kitOf) (budget pp) ((simulatorFrom provider passes.once l).linked pp.kitOf)
    fun t => if t ≤ 2 ^ 64 then Beside.plainError passes.once.beside + Lifetime.square / 2 ^ 195 + 5 * stuckAt l else 1 := by
  have once := passes.once; let run := provider.runs pp once; let keys := provider.keys pp once; let Y := Beside.outers once.beside
  have k := Beside.Run.fromKeysAt (J := once.beside) once.standIn pp.key once.rooms once.room once.formed le run keys (fun _ => ⟨le_rfl, le_rfl⟩) once.turns.2
  have covers : Covers order (Keyed.AsRun.Kits.relation pp) (run.fitting pp.key) (kept pp) := ⟨rfl, fun key w s r right takes =>
    have plain {key} (v : pp.relation.holds key w s r) : (Beside.relation once.beside pp.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
    ⟨(takes _ (.head _)).choose_spec.1.1, ⟨⟨plain right, List.forall_mem_singleton.2 (run.deals_ofRoom w s _ _ takes)⟩, trivial⟩, fun k => let fits := provider.fits pp once key w s r right takes k
      ⟨fits.1, ⟨plain ((passes.claims ..).mpr right), List.forall_mem_singleton.2 fits.2⟩, trivial⟩⟩⟩
  exact triedAt passes (own once run keys) (provider.attempt pp once) covers (Keyed.Kits.Steps.ownWith_hides (T := run.steps keys) (Y := Y) (provider := run.provider) (key := pp.key) (index := index once) k)
theorem plain (passes : pp.Passes copies) : Coinless (2 ^ 56) (keyed provider passes).argument.index := ((Beside.plain (J := passes.beside) (provider := (provider.runs pp passes).provider) pp.key passes.rooms passes.formed).map _).map _
end Joined.WithKeys
end KL.Keyed
