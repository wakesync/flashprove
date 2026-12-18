-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedShared.lean: the steps of KL/KeyedGRunKitsKeysJoined under any bytes for the digests of the files: drawn tables, PRF keys that the kits share, fillers and a drawn slot. -/
import KL.PickedSharedFalls
import KL.PickedKitsTop
noncomputable section
namespace KL.Picked.Shared
open KL.Klv KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Picked.Kits (kits outers index modelOf weightsOf safeguardOf roomOf outset)
open Keyed.Beside (untagged)
open scoped ENNReal Classical
variable {J : Final.Beside} (bytes : J.Seal) {seating : Seating (Beside.kits J).Place} (run : Beside.Run J seating) (keys : KeyPlan (Beside.tagged J).Turn)
/-- Run.provider and Run.steps, under these bytes. -/
def provider (made : J.Made) : (kits bytes).Provider := .dealing (fun i => Kits.provider bytes (run.rules i) made) (seating.on (untagged J)) fun w s m => run.dealer.batch w s (untagged J m)
def steps : (kits bytes).Steps := .fromKeys (Final.Beside.makingUnder bytes) (fun i => Kits.provider bytes (run.rules i)) keys (seating.on (untagged J)) fun w s m => run.dealer.batch w s (untagged J m)
/-- Beside.someSafeguards, under these bytes. -/
def someSafeguards (digest : Fin J.guards → Commitment) (log : QueryLog) : Option (Keyed.Beside.Safeguards J) := let found kit := safeguardOf (bytes.1 kit) (digest (J.guardOf kit)) log
  if all : ∃ safeguards : Keyed.Beside.Safeguards J, (∃ kit, (found kit).isSome) ∧ ∀ kit, ∀ own ∈ found kit, safeguards.1 kit = own then some all.choose else none
variable {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (standIn : J.StandIn) [Lifetime]
/-- **The simulator**, begun on given answers. It follows the law of the slot alone. -/
def simulator (asked : Trace 256) := let Y := outers bytes; let I := index bytes (roomOf key); let P := Y.serving (provider bytes run)
  (Y.ahead (provider bytes run) key I).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit P key I
    (Keyed.Kits.seatedByKit P _ (Beside.slotsFrom standIn (Final.Beside.makingUnder bytes) (Final.Beside.stamped bytes) asked) (seating.on (untagged J)) Lifetime.turns))
/-- **The steps under a key**, ahead of tries. -/
def own : ByKeyAfter 256 Key J.Weights (Keyed.Beside.Safeguards J) Request Unit (Fin (J.last + 1)) :=
  madeOwn (steps bytes run keys) (outers bytes) (provider bytes run) key (index bytes (roomOf key)) (modelOf bytes) (someSafeguards bytes) (simulator bytes run key standIn)
namespace Proof
omit [Lifetime]
theorem found {d log} {s : Keyed.Beside.Safeguards J} (some' : (∃ kit, (safeguardOf (bytes.1 kit) (d (J.guardOf kit)) log).isSome) ∧ ∀ kit, ∀ own ∈ safeguardOf (bytes.1 kit) (d (J.guardOf kit)) log, s.1 kit = own) :
    ∃ t ∈ someSafeguards bytes d log, ∀ kit, ∀ own ∈ safeguardOf (bytes.1 kit) (d (J.guardOf kit)) log, t.1 kit = own :=
  have all : ∃ t : Keyed.Beside.Safeguards J, (∃ kit, (safeguardOf (bytes.1 kit) (d (J.guardOf kit)) log).isSome) ∧ ∀ kit, ∀ own ∈ safeguardOf (bytes.1 kit) (d (J.guardOf kit)) log, t.1 kit = own := ⟨s, some'⟩
  ⟨_, dif_pos all, all.choose_spec.2⟩
theorem atKeeper (common : J.Common) {c log} (i) : ∀ y ∈ safeguardOf (bytes.1 i) c log, ∃ z ∈ safeguardOf (bytes.1 (J.keeper (J.guardOf i))) c log, z.1 = y.1 := fun y m => by
  obtain e | ⟨⟨g, x, s⟩, -⟩ := common i; · rw [← e]; exact ⟨y, m, rfl⟩
  have frame (files : PublicFiles) (a b : Seal) (e : a.safeguardFrame = b.safeguardFrame) : files.safeguardExtractorUnder a = files.safeguardExtractorUnder b := by obtain ⟨⟩ := a; obtain ⟨⟩ := b; cases e; rfl
  let b := (bytes.1 i).at 0
  rw [safeguardOf, ← frame _ b ((bytes.1 _).at 0) (bytes.2 i).2]
  exact Beside.Proof.sameGuard (a := ((J.sets i).setup 0).sealed b) (b := ((J.sets _).setup 0).sealed b) (by simp only [PublicFiles.sealed]; rw [g]) x s y m
theorem joinsAlone (one : Sets.OneFrame J.sets) (common : J.Common) : (kits bytes).JoinsAlone (fun kit => weightsOf (bytes.1 kit)) (fun kit => safeguardOf (bytes.1 kit)) (modelOf bytes) (someSafeguards bytes) := by
  refine ⟨fun kit c log w m => ?_, fun kit d log g m => ?_⟩
  · obtain ⟨all, rfl⟩ := Sets.spread one kit w; exact ⟨all, (Kits.joins bytes one).oneModel _ _ _ (Kits.moves bytes one all m), rfl⟩
  obtain ⟨all, e⟩ := Beside.spread common fun j => (safeguardOf (bytes.1 (J.keeper j)) (d j) log).getD (J.site _).provider.tables.blank
  obtain ⟨t, u, v⟩ := found bytes (s := all) ⟨⟨kit, Option.isSome_of_mem m⟩, fun i own y => Subtype.ext (by
    obtain ⟨z, a, b⟩ := atKeeper bytes common i own y
    rw [all.2 i, e, a]; exact b)⟩
  exact ⟨t, u, v kit g m⟩
theorem oneSafeguards (d log) (s : Keyed.Beside.Safeguards J) (all : ∀ master, safeguardOf (bytes.1 (J.keeper master)) (d master) log = some (s.1 _)) : someSafeguards bytes d log = some s := by
  have k master : safeguardOf (bytes.1 (J.keeper master)) (d (J.guardOf (J.keeper master))) log = some (s.1 _) := (congrArg (fun j => safeguardOf (bytes.1 (J.keeper master)) (d j) log) (J.keeps master)).trans (all _)
  obtain ⟨t, u, v⟩ := found bytes (s := s) ⟨⟨_, Option.isSome_of_mem (k (J.guardOf 0))⟩, fun i own y => Subtype.ext ((s.2 i).trans (Kits.oneVector bytes i y (all _)).symm)⟩
  exact u.trans (congrArg some (Subtype.ext (funext fun i => Subtype.ext ((t.2 i).trans ((congrArg Subtype.val (v _ _ (k _))).trans (s.2 i).symm)))))
theorem opens (made) : Keyed.Kits.Opens (provider bytes run made) := fun w s r h => Kits.opens bytes (run.rules r.1) made w s r.2 h
section
variable (rule : Beside.Rule J) (made : J.Made)
set_option maxHeartbeats 800000 in
theorem begun : Keyed.Kits.Begun (Kits.provider bytes rule made) (J.site · |>.budget) J.masters (outset bytes rule made) := fun w s h => by
  let N kit := Final.Beside.namesTagged (Final.Beside.stamped bytes made) kit
  let out kit r := let staff := (J.site kit).provider.toStaff
    ((Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) (N kit)).release staff.someTagged (w.1 kit, s.1 kit) r).evaluate h
  refine ⟨fun r => (default, fun kit => out kit (r kit)), ?_, fun r kit => ⟨(Beside.namedReleased rule kit (N kit) w s (r kit) h).1.symm, (Beside.namedReleased rule kit (N kit) w s (r kit) h).2.symm⟩⟩
  have k ν kit : fixed h (outset bytes rule made w s kit ν) = ((Kits.serving bytes rule kit (made kit)).sample.bind fun own => .done ((J.site kit).provider.troupe.written J.size (ν ∘ J.master kit) own)).bind fun r => .done ((out kit r).1, (out kit r).2, [], none, r, []) := by
    simp only [outset, Compiler.Kits.outset, fixed_bind, fixed_step, fixed, Ride.assoc, RandomizedOracleAlgorithm.bind]
    exact congrArg₂ _ (fixed_quiet h _ (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _)) (funext fun r => by computes)
  refine (fixed_bind ..).trans ((congrArg₂ _ (fixed_quiet h _ (Final.Beside.Proof.masters (Beside.Proof.tables rule w s) (Final.Beside.secrets s.1 w) ▸ Compiler.Kits.Sites.quiet)) (funext fun ν => ?_)).trans (Ride.assoc ..).symm)
  refine (fixed_bind ..).trans ((congrArg₂ _ ((fixed_each ..).trans ((congrArg _ (funext (k ν))).trans (each_then ..))) rfl).trans ((Ride.assoc ..).trans rfl))
set_option maxHeartbeats 800000 in
theorem asks (formed : J.Formed) (room : J.HasRoom) (w s) : ((Kits.provider bytes rule made).whole (J.site · |>.budget) J.masters (outset bytes rule made) w s).AsksAtMost ((J.last + 1) * 2 ^ 54) (2 ^ 54) 0 := by
  let T := Beside.Proof.tables rule w s; let x := Final.Beside.secrets s.1 w; let P i := Final.Beside.staff T i
  have light i : (P i).tagged.best.Light (P i).links (P i).blank (J.site i).budget.links (2 ^ 53) := ⟨Final.Rooms.Proof.work ((J.site i).provider.taking (T i)), (room.renews i).1.1, fun m => (Final.Keyed.Proof.idle (formed i) (P i) m).met⟩
  refine (congrArg (fun S : Service (kits bytes).wholeFace => S.AsksAtMost _ _ _) ((Kits.whole_isBeside bytes rule made w s).trans ((Final.Beside.Proof.sameTagged _ _ (rule.fit w s)).trans (Final.Beside.Proof.taggedSites T _ x formed)))).mpr ?_
  exact Fleet.asksNamed (F := Final.Beside.taggedFleet T) (x := x) (blank := fun i : Fin (J.last + 1) => (P i).blank) (a := 2 ^ 54) (Final.Beside.Proof.taggedReady T formed) (Final.Beside.Proof.framedTagged T _) (fun i => (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some) light (by norm_num)
theorem still (w s kit) : ((Kits.provider bytes rule made).service w s kit).Still := fun _ _ _ => ⟨_, rfl⟩
end
variable [Lifetime] (formed : J.FormedOnce) {links N : Fin (J.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns)
include formed within some few
set_option maxHeartbeats 800000 in
theorem servesHeld (made) (key : Key → (kits bytes).Place × ℕ) : let kitOf name := (key name).1.1
    Completeness (run.fitting fun name => (untagged J (key name).1, (key name).2)).withLinks ((Keyed.Kits.byKit ((outers bytes).heldBy made (provider bytes run made)) key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  let own i w s kit := Final.Rooms.Proof.adopting ((run.rules i).routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  refine Keyed.Kits.completenessDealing (K := (outers bytes).held made) (p := fun i => (outers bytes).heldBy made (Kits.provider bytes (run.rules i) made)) (seating := seating.on (untagged J)) (company := fun w s m => run.dealer.batch w s (untagged J m))
    (budget := (J.site · |>.budget)) (draw := J.masters) (outset := fun i => outset bytes (run.rules i) made)
    (admits := fun i w s kit => (own i w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => Kits.starts bytes (run.rules i) made) (fun i => Kits.begins bytes (run.rules i) made F) (fun i => Beside.heldOpens (Kits.opens bytes (run.rules i) made))
    (fun i w s kit => Beside.namedInOrder (run.rules i) kit _ w s) (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i w s kit => ?_) (fun name w s request right _ => ?_) fun i w s kit => ?_
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i w s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (Keyed.OneSetup.Proof.idle _))⟩
  · exact ⟨fun i d le => (right.2 _ (.head _) d le).imp_left fun y => (Final.Keyed.Proof.fits (F _) ..).2 ((congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr (y i)), right.1.1, right.1.1.1,
      fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1.1).unique is (right.1.2 bits e)⟩
  · have e : (((outers bytes).heldBy made (Kits.provider bytes (run.rules i) made)).service w s kit).within (J.site kit).budget = _ := Kits.within bytes (run.rules i) kit (made kit) w s _
    rw [e]; exact Kits.serves (bytes.1 kit) (made kit) (formed kit) _ _ _
attribute [local irreducible] ZeroKnowledgeAtValuesBy Service.AsksAtMost in
set_option maxHeartbeats 800000 in
/-- All right requests that it deals are served and hidden, also in first rooms. -/
theorem hides (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) :
    (own bytes run keys key standIn).Hides (run.fitting key) (fun name => (key name).1.1) N links turns (2 ^ 56) (2 ^ 64) (Beside.plainError J + Lifetime.square / 2 ^ 195) 5 := by
  have kits := Beside.fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed
  have one := Kits.index_quiet bytes formed (roomOf key) rooms; have once := Kits.make_quiet bytes formed kits
  let Y := outers bytes; let P := provider bytes run; let T := steps bytes run keys; let names := Y.seals.names key
  let R := run.fitting fun name => (untagged J (names name).1, (names name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := ⟨rfl, rfl⟩
  let E := (Y.ahead P key (index bytes (roomOf key))).extractor (Y.seals.extractor _ key _ (modelOf bytes) (someSafeguards bytes))
  refine ⟨(Once.Coinless.more (Keyed.Kits.Outers.plain (Y := Y) (provider := P) (key := key) one.plain one.few ⟨once.few, once.plain⟩) (by norm_num)).map _, ?_, fun l le => ?_⟩
  · exact Keyed.Kits.Steps.ownServes (T := T) (Y := Y) (provider := P) (key := key) J.keeps (Keyed.Kits.Steps.completeness (Y := Y) (provider := P) (key := key) Keyed.Kits.withinDealing (Keyed.Kits.Outers.Proof.opens (opens bytes run))
      (Keyed.Kits.Outers.ByKit.completeness (Y := Y) (provider := P) (key := key) (fun _ => rfl) (Kits.honest bytes formed) same ⟨one.few, fun x place made => Kits.held_few bytes formed x place made⟩
        (fun h name => Kits.index_honest bytes formed (roomOf key) h name (key name).1.2.2) (Keyed.Kits.Outers.ByKit.opening (opens bytes run)) fun x => servesHeld bytes run formed within some few x _))
  have fits {i w s kit m l} (k : ((run.rules i).routines w s kit).troupe.Fits (w.1 kit, s.1 kit) m l) : (Beside.Proof.staff (run.rules i) w s kit).troupe.Fits (w.1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have price : KeyPlan.price (Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54 = 2 ^ 65 + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * (2 ^ 50 + 2 ^ 54) by simp only [Indexed.Proof.most]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have cheap : (Final.Beside.makingUnder bytes).asExperimentStep.QueryBound (2 ^ 47) := once.few.queryBound
  have hides w s := Hidden.mono (Keyed.Kits.derivedAt (l := l) (K := Kits.kits bytes) (p := fun i => Kits.provider bytes (run.rules i)) (outset := fun i => outset bytes (run.rules i)) keys cheap (fun i made => asks bytes (run.rules i) made f room w s)
    (admits := fun kit move requests => move.elim (requests = []) fun m => ∀ i, (Beside.Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) (leak := slotLeak (leakOfAll fun kit => leakWithLinks ((Beside.Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
    (Given.drawn fun i => OwnSlot.fewerAt (Beside.Proof.slotsAt (standIn := standIn) (run.rules i) w s f room cheap (by omega) (Kits.Proof.real bytes (run.rules i) w s) (Keyed.Kits.still_whole fun kit => Keyed.Kits.still_behind fun made => still bytes (run.rules i) made w s kit))
      (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl)) (add_le_add (add_le_add le_rfl price) le_rfl)
  have hidden := Keyed.Kits.fromKeysAt (l := l) (K := Kits.kits bytes) (first := Final.Beside.makingUnder bytes) (p := fun i => Kits.provider bytes (run.rules i)) (key := names) (plan := keys) (seating := seating.on (untagged J)) (company := fun w s m => run.dealer.batch w s (untagged J m))
    (R := R) (admits := fun w s kit m l => ∀ i, (Beside.Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m l) (tells := fun w s kit => (Beside.Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Y.serving P) (fun i => begun bytes (run.rules i)) (fun w s i made kit => still bytes (run.rules i) made w s kit) within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (Beside.Proof.staff (run.rules 0) w s _) (key name.1).1.2 name.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) hides
  refine Keyed.Kits.Steps.ownAt (T := T) (Y := Y) (provider := P) (key := key) (E := E) (model := modelOf bytes) (safeguards := someSafeguards bytes) (HidesAt.upTo (Keyed.Kits.Steps.hidesAt (Y := Y) (provider := P) (key := key) same ⟨one.few, Kits.pasted_few bytes formed⟩ once.few (Kits.pastes_few bytes formed kits) hidden E) fun q u => ?_)
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq (by ring)
omit within some few
open Picked.Proof in
theorem falls (texts : Kits.Texts J) (one : Sets.OneFrame J.sets) (common : J.Common) (masters : J.guards ≤ 16) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32)
    (sealed : ∀ kit room, (texts.picked bytes kit room).files.FormedOnce ∧ ((J.sets kit).setup room).Unlisted) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ kit room, (Final.Once.tie (texts.picked bytes kit room)).evaluate h = true) :
    FallsByKey (own bytes run keys key standIn) (Beside.relation J key) (fun name => (key name).1.1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) Ok Wins (OpensOther model) (OpensOther guard) Wins :=
  let x kit room : Final.Once.Brings := ⟨texts.picked bytes kit room, (sealed kit room).1, Final.Once.Proof.unlistedAt (sealed kit room).2⟩
  fallsOwn (Y := outers bytes) (joinsAlone bytes one common) J.keeps (Kits.joins bytes one).oneModel (oneSafeguards bytes) (fun _ => rfl) (Kits.honest bytes formed) (fun h name => (Kits.index_honest bytes formed (roomOf key) h name (key name).1.2.2).taken)
    ((Kits.index_quiet bytes formed _ rooms).both (Kits.make_quiet bytes formed (Beside.fewKits rooms))).pays (show J.guards + 1 ≤ _ by omega)
    (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (Rooms.Weights.at w m.1)) (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (Rooms.Weights.at w m.1) (Rooms.Safeguard.at s m.1))
    (fun kit c m => Option.some ⟨x kit (Rooms.Proof.inRoom (rooms := J.sets kit) m).1, c, Picked.Proof.moved ((bytes.1 kit).at _) (Rooms.Proof.inRoom (rooms := J.sets kit) m).2⟩) (fun h yes kit _ _ _ _ among k => ⟨_, rfl, ⟨among, ok h yes ..⟩, wrong_moved (Rooms.Proof.wrong_inRoom (formed kit) k)⟩)
    (fun w r => Option.some ⟨(x 0 0).1, w, r⟩) (fun _ _ _ _ _ _ m k => ⟨_, rfl, Kits.OpensOther.among (otherModel (x 0 0).1 k) m⟩)
    (fun kit w (r : Picked.Proof.Coins) => Option.some ⟨(x kit 0).1, w, r⟩) fun _ _ kit _ _ _ _ m k => ⟨_, rfl, Kits.OpensOther.among (otherGuard (x kit 0).1 k) m⟩
end Proof
end KL.Picked.Shared
