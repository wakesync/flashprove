-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedBeside.lean: the batches of KL/ArchBatchKitsKeysTried under any bytes for the digests of the files, ahead of tries. After KL/PickedShared. -/
import KL.ArchBatchPickedKits
import KL.ArchBatchKitsBeside
import KL.PickedShared
noncomputable section
namespace KL.Picked.SharedBatches
open KL.Klv hiding Asked
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Picked.Kits (kits outers index modelOf weightsOf safeguardOf roomOf outset modes)
open Picked.Shared (someSafeguards)
open Keyed.InBatches (Asked Slotted withTags)
open Keyed.InBatches.Kits (budgetOf)
open Keyed.Beside.Proof (staff)
open scoped ENNReal Classical
local notation "zero" => InBatches.Kits.zero
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (bytes : rooms.Seal)
theorem slotted (mode) : Slotted ((modes bytes).at (Indexed.Rooms.place rooms mode)) := let setup := rooms.setup mode.1.1
  ⟨rfl, (show setup.kernel.slots < _ from (of_decide_eq_true (Final.Proof.checked setup.accepted).1.passes).2.1).le, fun _ _ _ _ _ _ h => (of_decide_eq_true (of_decide_eq_true h).1).2.2⟩
theorem fewBatch (formed : rooms.Formed) (m : rooms.Places × Tag) (sealed cs files kept) : Few (((rooms.sealingUnder bytes).key m sealed).batch cs files kept) (2 ^ 50) Any := by
  let setup := rooms.setup m.1.1; let y := bytes.at m.1.1
  have one : Few (((setup.sealingUnder y).key (m.1.2, m.2) sealed).batch cs files kept) (2 ^ 50) Any := by
    have c := Final.Proof.checked setup.accepted; have calls : setup.kernel.calls ≤ 2 ^ 48 := c.2.1
    obtain ⟨a, n, le, light, -, small, z⟩ := Guarded.Formed.few_parts (Spun.formedNamed (setup.names y) (formed m.1.1).1) y.batch.length y.indexFrame setup.kernel.bareKinds id (Pair.passes_named _ _ c.1.passes) (m.1.2, m.2) sealed
    replace le : a + n ≤ 2 * setup.kernel.calls + 4 := le
    rw [Paths.Key.batch, map_eq_pure_bind]
    refine Counted.step (a := n + 2 ^ 47) (P := Any) (few_le (Paths.few_by light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..) (Nat.add_le_add_right (Nat.sub_le ..) _)) (fun _ _ => done trivial) (by omega)
    obtain ⟨v, _, _, e, u⟩ := z s o d d'
    exact e ▸ Costs.few' u (List.forall_mem_append.2 ⟨k, List.forall_mem_singleton.2 small⟩)
  let S := rooms.roomUnder bytes m.1.1; let K := (setup.sealingUnder y).key (m.1.2, m.2) sealed
  exact (Rooms.Keyed.Proof.onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Few (Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs files kept) (2 ^ 50) Any) m.1.1).mp one
end
variable {J : Final.Beside}
section
variable [Lifetime] {l : QueryLog} {X : Type} {standIn : J.StandIn} {first : DeterministicOracleAlgorithm X} {bytes : X → J.Seal} (rule : Beside.Rule J) (w : J.Weights) (s : Keyed.Beside.Safeguards J) (formed : J.Formed) (room : J.HasRoom) {n} (few : first.asExperimentStep.QueryBound n)
  (le : l.length + n ≤ 2 ^ 67) {t : Service (Beside.tagged J).wholeFace} (real : Mix.Real first.asExperimentStep t fun x => Final.Beside.taggedBesideUnder (Beside.Proof.tables rule w s) (bytes x) (Final.Beside.secrets s.1 w))
include formed room few le real
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
set_option maxHeartbeats 800000 in
/-- Beside.Proof.slotsAt, with an ask for each slot of each batch. -/
theorem slotsAt (still : t.Still) : Hidden (I := (Beside.tagged J).slotFace) l (Beside.slotsFrom standIn first bytes l).perAsk (t.asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
    (Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most (2 ^ 54)) (Beside.plainError J + 2 * stuckAt l) := by
  have := Lifetime.most
  let L : Limits (Beside.tagged J).wholeFace.Mode := Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most (2 ^ 54)
  have k := OwnSlot.fewerAt (Beside.Proof.wholeAt (standIn := standIn) rule w s formed room few le real) (limits' := { L with parts := 2 ^ 54 + L.batches }) (fun _ _ => id) le_rfl le_rfl (show 2 ^ 54 + Lifetime.turns ≤ 2 ^ 64 by omega)
  have k := OwnSlot.askedKitsAt (Beside.sitesAt standIn bytes) (fun x => Beside.Proof.onceSlots standIn (bytes x)) (by norm_num) (some := fun x => (Beside.sitesAt standIn bytes x).slotsFrom) (ask := ()) (cut := slotPart) (fun _ => by computes) (limits := L) still (fun b => OwnSlot.Paired.withLinks _ _) k
  exact Hidden.mono k (le_of_eq (add_right_comm ..))
end
variable (bytes : J.Seal) {count : ℕ} (rules : Fin (count + 1) → Beside.Rule J) (keys : KeyPlan (Beside.tagged J).Turn) {Key : Type} (key : Key → Σ kit, (J.sets kit).Places)
/-- InBatches.Beside.provider and steps, under these bytes. -/
def provider (made : J.Made) : (kits bytes).Provider := .drawn fun i => Kits.provider bytes (rules i) made
abbrev steps : InBatches.Kits.Steps (kits bytes) := .fromKeys (Final.Beside.makingUnder bytes) (fun i => Kits.provider bytes (rules i)) keys
theorem opened (made) : Keyed.Kits.Opens (provider bytes rules made) := fun w s r h => Kits.opens bytes (rules r.1) made w s r.2 h
variable [Lifetime] (standIn : J.StandIn)
/-- **The steps under a key**, ahead of tries. The simulator is begun on given answers. -/
def own : BatchedAfter 256 Key J.Weights (Keyed.Beside.Safeguards J) Asked Unit (Fin (J.last + 1)) :=
  (steps bytes rules keys).after (outers bytes) (provider bytes rules) key (index bytes (roomOf (zero key))) (modelOf bytes) (someSafeguards bytes) (Beside.slotsFrom standIn (Final.Beside.makingUnder bytes) (Final.Beside.stamped bytes)) Lifetime.turns
theorem blind : (own bytes rules keys key standIn).Blind := by unfold own; exact InBatches.Kits.Steps.after_blind
theorem givesKeys : (own bytes rules keys key standIn).argument.GivesKeys := by unfold own; exact InBatches.Kits.Steps.after_givesKeys
theorem steady (f) : ∃ names, (own bytes rules keys key standIn).argument.index.run f = .pure (.some names) := by unfold own; exact ⟨_, InBatches.Kits.Steps.after_run f⟩
variable {rules key} {R : Relation Key J.Weights (Keyed.Beside.Safeguards J) (BatchOf Asked) Unit} {links N : Fin (J.last + 1) → ℕ} {turns : ℕ} (formed : J.FormedOnce)
include formed
theorem apart : (own bytes rules keys key standIn).Apart Asked.Same (2 ^ 51) := InBatches.Kits.Steps.after_apart (Y := outers bytes) (fun kit => slotted (bytes.1 kit)) fun kit => fewBatch (bytes.1 kit) (formed kit).1
variable (asked : InBatches.Beside.Asks rules key R) (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns)
include asked within some few
set_option maxHeartbeats 800000 in
theorem servesHeld (made : J.Made) : let Y := outers bytes
    Completeness (withTags Tag R).withLinks (InBatches.Kits.directLinked (K := Y.held made) (Y.heldBy made (provider bytes rules made)) (InBatches.Kits.tagged (Y.heldSeals made) key)) (budgetOf (K := kits bytes) (fun name => (InBatches.Kits.tagged Y.seals key name).1) turns links N) 0 := by
  let own i w s kit := Final.Rooms.Proof.adopting ((rules i).routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  refine InBatches.Kits.directServes (K := (outers bytes).held made) (p := fun i => (outers bytes).heldBy made (Kits.provider bytes (rules i) made)) (budget := (J.site · |>.budget)) (draw := J.masters) (outset := fun i => outset bytes (rules i) made)
    (admits := fun i w s kit => (own i w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => Kits.starts bytes (rules i) made) (fun i => Kits.begins bytes (rules i) made F) (fun i => Beside.heldOpens (Kits.opens bytes (rules i) made))
    (fun i w s kit => Beside.namedInOrder (rules i) kit _ w s) (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i w s kit => ?_) (fun name w s batch a b => ?_) fun i w s kit => ?_
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i w s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (Keyed.OneSetup.Proof.idle _))⟩
  · have k := asked w s name.1 batch a b
    exact ⟨fun i => (Final.Keyed.Proof.fits (F _) ..).2 (k.1 i), fun m mem => ⟨(k.2 m mem).1, (k.2 m mem).1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ (k.2 m mem).1.1).unique is ((k.2 m mem).2 bits e)⟩⟩
  · have e : (((outers bytes).heldBy made (Kits.provider bytes (rules i) made)).service w s kit).within (J.site kit).budget = _ := Kits.within bytes (rules i) kit (made kit) w s _
    rw [e]; exact Kits.serves (bytes.1 kit) (made kit) (formed kit) _ _ _
variable (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32)
include rooms
set_option maxHeartbeats 800000 in
theorem serves : Completeness R.withLinks ((own bytes rules keys key standIn).named.linking.argument fun name => (key name).1) (budgetOf (K := kits bytes) (fun name => (key name).1) turns links N) 0 := by
  let Y := outers bytes; let I := index bytes (roomOf (zero key))
  let P (made : J.Made) : (kits bytes).Provider := .dealing (fun i => Kits.provider bytes (rules i) made) ⟨fun _ _ => 0, fun _ _ _ => 0⟩ fun _ _ _ alone _ => [alone]
  refine InBatches.Kits.Steps.ownServes (Y := Y) J.keeps (InBatches.Kits.Steps.aheadServes (Y := Y) (provider := provider bytes rules) InBatches.Kits.withinDrawn (fun w s => ?_) ?_)
  · exact le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) (InBatches.Kits.Steps.open_eq (Y := Y) P w s))
      (Keyed.Kits.Steps.opening (Y := Y) (provider := P) (key := zero key) (index := I) (Keyed.Kits.withinDealing (K := kits bytes) (plan := keys)) (fun w s r h => Kits.opens bytes (rules r.2.1) r.1 w s r.2.2 h) w s)
  refine InBatches.Kits.aheadServes (Y := Y) (provider := provider bytes rules) (key := key) (fun _ => rfl) (Kits.honest bytes formed) ⟨(Kits.index_quiet bytes formed _ rooms).few, fun x place made => Kits.held_few bytes formed x place made⟩
    (fun h name => Kits.index_honest bytes formed (roomOf (zero key)) h name (key name).2.2) (fun w s => ?_) fun x => servesHeld bytes formed asked within some few x
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (Keyed.Kits.Outers.ByKit.opening (Y := Y) (key := zero key) (index := I) (opened bytes rules) w s)
  simp only [openExp, Argument.withKeys, InBatches.Kits.Proof.ahead_index, Keyed.Kits.Outers.ByKit.index_eq, CommitAndProve.Preprocessing.Proof.bind_assoc]; rfl
omit asked within some few in
attribute [local irreducible] ZeroKnowledgeAtValuesBy Service.AsksAtMost in
set_option maxHeartbeats 800000 in
theorem keysHide (room : J.HasRoom) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) (w s) : let first := Final.Beside.makingUnder bytes
    Hidden (I := (kits bytes).slotFace) l (Beside.slotsFrom standIn first (Final.Beside.stamped bytes) l).perAsk
      (Keyed.Proof.FromKeys.derived (K := kits bytes) first (fun i => Kits.provider bytes (rules i)) (J.site · |>.budget) J.masters (fun i => outset bytes (rules i)) keys w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) Lifetime.turns Indexed.Proof.most (2 ^ 54)) (Beside.plainError J + 2 * stuckAt l + Lifetime.square / 2 ^ 195 + stuckAt l) := by
  have kits := Beside.fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed
  have price : KeyPlan.price (Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54 = 2 ^ 65 + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * (2 ^ 50 + 2 ^ 54) by simp only [Indexed.Proof.most]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have cheap : (Final.Beside.makingUnder bytes).asExperimentStep.QueryBound (2 ^ 47) := (Kits.make_quiet bytes formed kits).few.queryBound
  have k := Hidden.mono (Keyed.Kits.derivedAt (l := l) (K := Kits.kits bytes) (p := fun i => Kits.provider bytes (rules i)) (outset := fun i => outset bytes (rules i)) keys cheap (fun i made => Shared.Proof.asks bytes (rules i) made f room w s)
    (admits := fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) (leak := slotLeak (leakOfAll fun kit => leakWithLinks ((staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
    (Given.drawn fun i => OwnSlot.fewerAt (slotsAt (standIn := standIn) (rules i) w s f room cheap (by omega) (Kits.Proof.real bytes (rules i) w s) (Keyed.Kits.still_whole fun kit => Keyed.Kits.still_behind fun made => Shared.Proof.still bytes (rules i) made w s kit))
      (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl)) (add_le_add (add_le_add le_rfl price) le_rfl)
  exact k
attribute [local irreducible] ZeroKnowledgeAtValuesBy HidesAt in
/-- All right batches that fit the tables are served and hidden, also in first rooms. -/
theorem hides (room : J.HasRoom) : (own bytes rules keys key standIn).named.Hides R (fun name => (key name).1) N links turns (2 ^ 56) (2 ^ 64) (Beside.plainError J + Lifetime.square / 2 ^ 195) 5 := by
  have kits := Beside.fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed; have := Lifetime.most
  have one := Kits.index_quiet bytes formed (roomOf (zero key)) rooms; have once := Kits.make_quiet bytes formed kits
  let Y := outers bytes; let P := provider bytes rules
  have plain : Coinless (2 ^ 53 + 2 ^ 47) (own bytes rules keys key standIn).argument.index := by unfold own; exact InBatches.Kits.Steps.after_plain one.plain one.few ⟨once.few, once.plain⟩
  refine ⟨Once.Coinless.more plain (by norm_num), serves bytes keys standIn formed asked within some few rooms, fun l le => ?_⟩
  have hidden := InBatches.Kits.fromKeysAt (l := l) (K := Kits.kits bytes) (first := Final.Beside.makingUnder bytes) (p := fun i => Kits.provider bytes (rules i)) (key := InBatches.Kits.tagged Y.seals key) (plan := keys) (R := withTags Tag R)
    (admits := fun w s kit m l => ∀ i, (staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m l) (tells := fun w s kit => (staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit)) (count := Lifetime.turns) (parts := 2 ^ 54) (each := 2 ^ 24)
    (fun w s i made kit => Shared.Proof.still bytes (rules i) made w s kit) within ⟨few, by omega⟩ (fun w s name batch a b => asked.told f w s name batch a b) (Y.serving P) (fun i => Shared.Proof.begun bytes (rules i)) (keysHide bytes keys standIn formed rooms room le)
  have k := HidesAt.upTo (most := 2 ^ 64) (ζ' := Beside.plainError J + Lifetime.square / 2 ^ 195 + 5 * stuckAt l) (InBatches.Kits.Steps.aheadAt (Y := Y) (provider := P) (key := key) ⟨one.few, Kits.pasted_few bytes formed⟩ once.few (Kits.pastes_few bytes formed kits) hidden) fun q u => by
    have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
    rw [if_pos (by unfold Indexed.Proof.most; omega)]
    exact le_of_eq (by ring)
  unfold own; exact InBatches.Kits.Steps.afterAt k
omit asked within some few
open Picked.Proof Shared.Proof InBatches.Kits.Steps in
theorem falls (texts : Kits.Texts J) (one : Sets.OneFrame J.sets) (common : J.Common) (masters : J.guards ≤ 16)
    (sealed : ∀ kit room, (texts.picked bytes kit room).files.FormedOnce ∧ ((J.sets kit).setup room).Unlisted) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ kit room, (Final.Once.tie (texts.picked bytes kit room)).evaluate h = true)
    {Sh} {Q : Relation Key J.Weights (Keyed.Beside.Safeguards J) Asked Sh} (right : ∀ name w s x, (InBatches.relation key (Beside.Valid J) (Beside.IsVerdict J) (Beside.Admits J)).holds name w s x → Q.holds name w s x) :
    FallsByKey ((own bytes rules keys key standIn).one Sh) Q (fun name => (key name).1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) Ok Wins (OpensOther model) (OpensOther guard) Wins := by
  let x kit room : Final.Once.Brings := ⟨texts.picked bytes kit room, (sealed kit room).1, Final.Once.Proof.unlistedAt (sealed kit room).2⟩
  let I := index bytes (roomOf (zero key))
  have same h (name : Key × ℕ) : (forScores I).evaluate h name = I.evaluate h name.1 := congrFun (through_evaluate_bind ..) name
  have k := fallsOwn (T := (steps bytes rules keys).toSteps) (Y := outers bytes) (provider := provider bytes rules) (key := byScore key) (index := forScores I) (S := fun _ => ⟨⟨Empty, .pure none, nofun, nofun⟩, fun _ => nofun⟩) (Admits := Beside.Admits J) (most := 8 + 9) (Ok := Ok) (Bad := Wins) (Other := OpensOther model) (Other' := OpensOther guard)
    (joinsAlone bytes one common) J.keeps (Kits.joins bytes one).oneModel (oneSafeguards bytes) (fun _ => rfl) (Kits.honest bytes formed)
    (fun h name => by dsimp only; erw [same]; exact (Kits.index_honest bytes formed (roomOf (zero key)) h name.1 (key name.1).2.2).taken)
    (((Kits.index_quiet bytes formed _ rooms).map _).both (Kits.make_quiet bytes formed (Beside.fewKits rooms))).pays (show J.guards + 1 ≤ _ by omega)
    (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (Rooms.Weights.at w m.1)) (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (Rooms.Weights.at w m.1) (Rooms.Safeguard.at s m.1))
    (fun kit c m => Option.some ⟨x kit (Rooms.Proof.inRoom (rooms := J.sets kit) m).1, c, Picked.Proof.moved ((bytes.1 kit).at _) (Rooms.Proof.inRoom (rooms := J.sets kit) m).2⟩) (fun h yes kit _ _ _ _ among k => ⟨_, rfl, ⟨among, ok h yes ..⟩, wrong_moved (Rooms.Proof.wrong_inRoom (formed kit) k)⟩)
    (fun w r => Option.some ⟨(x 0 0).1, w, r⟩) (fun _ _ _ _ _ _ m k => ⟨_, rfl, Kits.OpensOther.among (otherModel (x 0 0).1 k) m⟩)
    (fun kit w (r : Picked.Proof.Coins) => Option.some ⟨(x kit 0).1, w, r⟩) fun _ _ kit _ _ _ _ m k => ⟨_, rfl, Kits.OpensOther.among (otherGuard (x kit 0).1 k) m⟩
  exact after_falls (Y := outers bytes) (fun name w s x v => right name w s x v) k
end KL.Picked.SharedBatches
