-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRootTree.lean: batches on a tree of kits under a pinned root: all properties, also in first rooms, with fresh draws and with draws from keys. After KL/KeyedRootRunTree, KeyedRootRunSecure and KeyedRootKeysTree. -/
import KL.ArchBatchRootHides
import KL.ArchBatchRootSound
import KL.ArchBatchKitsBeside
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
namespace InBatches.Ring
open KL.Klv hiding Asked
open KL.Final FlashProve.Compiler.Ahead Final.Ring
open Keyed.Ring (slotsInner slotError onceMost onceSlots perAsk_unshown)
variable {J : Final.Ring} [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem slotsAt (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) (t : J.Tags) {q} (le : q + Lifetime.turns * 2 ^ 24 ≤ Lifetime.turns * 2 ^ 50) : let K := J.runBy other
    ZeroKnowledgeBy (I := J.taggedFace.asking (Option ℕ)) (ServiceSimulator.perAsk (I := J.taggedFace.asking (Option ℕ)) (Compiler.Joint.slotsSimulator ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)))
      ((taggedBesides x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))).asking () slotPart)
      (slotLeak (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i)))) { Final.Ring.Keyed.tags (J := K) x q with parts := 2 ^ 54 }
      (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  intro K
  let T := Final.Ring.Once.sites (J := K) t x standIn.own
  have near := Final.Ring.Once.across t (Final.Ring.Once.formed' formed) hands room quiet stands k q (by omega)
  rw [if_pos (by omega)] at near
  have still := TwoParty.Once.besidesStill x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))
  have zk := Compiler.Joint.remembers (node := T.node) near
  rw [← Final.Ring.Once.besides_eq (J := K) t (Final.Ring.Once.formed' (J := K) formed)] at zk
  have z := OwnSlot.askedJoint _ (onceSlots t standIn.own) (by norm_num) _ _ (parts := 2 ^ 54) still (TwoParty.Proof.pairedAll fun _ => .withLinks _) (TwoParty.Proof.fewerParts (show 2 ^ 54 + Lifetime.turns ≤ 2 ^ 64 by have := Lifetime.most; omega) zk)
  have z := z.mono' (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 le) _))
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem slotsTied (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) : let K := J.runBy other
    let s t := taggedBesides x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))
    ∀ {t : Service (J.taggedFace.asking (Option ℕ))}, Mix.Real (I := J.taggedFace.asking (Option ℕ)) J.making.asExperimentStep t (fun made => (s (tagsOf (J := K) made)).asking () slotPart) →
    ZeroKnowledgeBy (I := J.taggedFace.asking (Option ℕ)) (slotsInner standIn).perAsk t
      (slotLeak (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i)))) { Final.Ring.Keyed.tags (J := K) x onceMost with parts := 2 ^ 54 } (slotError J) := by
  intro K s t real
  have f := Final.Ring.Once.formed' (J := K) formed; have n := room.roots.few.1; have := Lifetime.most; have := Lifetime.least
  have files t := Final.Ring.Once.filesMeek (J := K) t f hands (Final.Ring.Proof.roomBy (other := other) room)
  have meek t := Final.Ring.Once.meek (J := K) t (x := x) f (fun i => (room.renews i).1) n (files t).1 (files t).2
  have seam := Indexes.hides (I := J.taggedFace.asking (Option ℕ)) (Final.Ring.Once.good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) Final.Ring.Once.makes
    (T := fun t => (s t).asking () slotPart) (t := fun made => (s (tagsOf (J := K) made)).asking () slotPart) (fun _ => rfl) (fun t h ok u => ⟨((meek t).1 h ok u).1, fun σ => ⟨(((meek t).1 h ok u).2 σ).1, fun _ _ => ((((meek t).1 h ok u).2 σ).2 ..).map _⟩⟩) (s := 2 ^ 61) (b := 2 ^ 55)
    (fun t => ⟨(meek t).2.2.1, fun σ => ⟨((meek t).2.2.2 σ).1, fun i y => ManyProofsKit.qb_bind (n := 0) (((meek t).2.2.2 σ).2 i ()) fun _ => trivial⟩⟩)
    (limits := { Final.Ring.Keyed.tags (J := K) x onceMost with parts := 2 ^ 54 }) (by show 2 ^ 61 + (Lifetime.turns * _ + Lifetime.turns * 2 ^ 55) ≤ _; omega) (sim := fun t => (ServiceSimulator.perAsk (I := J.taggedFace.asking (Option ℕ)) (Compiler.Joint.slotsSimulator ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn))))
    fun t => OwnSlot.fewerRuns (slotsAt formed room quiet stands k hands t (q := onceMost + 2 ^ 48) (by unfold onceMost; omega) :) (fun _ _ => id) le_rfl le_rfl le_rfl
  exact Eq.mp (congrArg (ZeroKnowledgeBy · t _ _ _) (perAsk_unshown ..)) (Mix.unshown real seam)
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
/-- As Ring.slotsHide, with an ask for each slot of each batch. -/
theorem slotsHide (rules : Final.Ring.Rules x) {t : Service (J.taggedFace.asking (Option ℕ))}
    (real : Mix.Real (I := J.taggedFace.asking (Option ℕ)) J.making.asExperimentStep t fun made => let u := tagsOf (J := J.runBy other) made; (taggedBesides (J := J.runBy other) x (rules.proversAt (J := J.runBy other) u) (rules.filesAt (J := J.runBy other) u)).asking () slotPart) :
    let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    ZeroKnowledgeBy (I := J.taggedFace.asking (Option ℕ)) (slotsInner standIn).perAsk t
      (slotLeak (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost (2 ^ 54)) (slotError J) := by
  intro C
  obtain ⟨k, hands, e⟩ := Final.Ring.Once.filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2] at real
  have z := slotsTied formed room quiet stands (other := o) (x := y) k hands (t := t) (cast (by computes) real)
  exact cast (by computes) z
end InBatches.Ring
namespace InBatches.OnTree
open KL.Klv hiding Asked
open KL.Final Counted CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open KL.Keyed.Beside (outers seals index roomOf someSafeguards Safeguards Valid IsVerdict Admits)
open KL.Keyed.Beside.Proof (staff)
open KL.Keyed.Tree
local notation "zero" => Kits.zero
/-- **What the provider runs**: rules for the kits to draw from and, as in Tree.Rule, the weights and the twins' hands for the rows. -/
structure Rules (T : Keyed.Tree) where
  count : ℕ
  kits : Fin (count + 1) → Keyed.Beside.Rule T.beside
  weights : T.Model → T.beside.Weights
  hand : ∀ rows e, let staff := (T.site (T.ties.memberOf e)).provider.toStaff; (T.ring.circle.tie e).bound.Hand (staff.tables, (weights rows).1 _, staff.tables.blank)
  rows : ∀ rows e, (hand rows e).rows = rows.1.1
variable {T : Keyed.Tree} (run : Rules T) {Key : Type} (key : Key → (seals T.beside).Place)
def Rules.rule (i : Fin (run.count + 1)) : T.Rule := ⟨run.kits i, run.weights, run.hand, run.rows⟩
def Rules.several : T.rooted.Several T.ring.Made run.count := ⟨fun i => (run.rule i).providers.kits, run.weights, fun i => (run.rule i).providers.names, fun i => (run.rule i).providers.files⟩
def Rules.providers : T.rooted.Providers T.ring.Made := Rooted.drawn run.several
/-- **The steps**: with fresh draws, or with all draws hashed from a key schedule. -/
def Rules.steps : Option (KeyPlan (Keyed.Beside.tagged T.beside).Turn) → Rooted.Steps T.rooted
  | none => .of (run.providers.behind (outers T.beside).make)
  | some keys => .fromKeys run.several (outers T.beside).make keys
variable (keys : Option (KeyPlan (Keyed.Beside.tagged T.beside).Turn))
/-- **The argument**: pins, one kit's files and twin, links by kit, batches. The simulator has tables and secrets of its own. -/
def batched [Lifetime] (standIn : T.ring.circle.Secrets) : BatchedByKey 256 Key T.Model (Safeguards T.beside) Asked Unit (Fin (T.last + 1)) :=
  Rooted.batched (R := T.rooted) (Y := outers T.beside) (run.steps keys) T.under.twinOnce run.providers key (index T.beside (roomOf (zero key))) T.extractor (someSafeguards T.beside) (Keyed.Ring.slotsInner standIn) Lifetime.turns
/-- **What is asked fits the tables of each rule**, also in a first room, and its marked requests are right at the weights for the rows. -/
def Asks (R : Relation Key T.Model (Safeguards T.beside) (BatchOf Asked) Unit) : Prop := ∀ rows s name batch, R.holds name rows s batch → R.takes name batch → let kit := (key name).1; let w := run.weights rows
  (∀ i, (staff (run.kits i) w s kit).troupe.Fits (w.1 kit, s.1 kit) (key name).2 (batch.requests.map Asked.client)) ∧ Right (Valid T.beside (key name)) (IsVerdict T.beside (key name)) w s batch
/-- What keys add to the error of hiding. -/
def price [Lifetime] {α : Type 1} (keys : Option α) : ℝ≥0∞ := keys.elim 0 fun _ => Lifetime.square / 2 ^ 195
variable [Lifetime] {run key} {R : Relation Key T.Model (Safeguards T.beside) (BatchOf Asked) Unit} {links N : Fin (T.last + 1) → ℕ} {turns : ℕ}
  (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (few : turns ≤ Lifetime.turns) (asked : Asks run key R)
section
variable (formed : T.ring.FormedOnce)
include formed within few asked
set_option maxHeartbeats 1600000 in
theorem servesHeld (made : T.ring.Made) (some : ∀ kit, 1 ≤ N kit) : let Y := outers T.beside; let B := Keyed.Kits.Root.heldBy (R := T.rooted) (Y := Y) T.under.twinOnce run.providers made
    Completeness (withTags Tag R).withLinks (Rooted.directLinked (R := Keyed.Kits.Root.held (Y := Y) T.rooted T.under.twinOnce made) (.of B) B (Kits.tagged (Y.heldSeals made) key)) (Kits.budgetOf (fun name => (Kits.tagged Y.seals key name).1) turns links N) 0 := by
  intro Y _
  let J := T.beside; let w := run.weights
  have F : T.ring.Formed := fun kit => (formed.1 kit).1
  let own i rows s kit := Final.Rooms.Proof.adopting ((run.kits i).routines (w rows) s kit)
  have opens i := opensAt (run.rule i) made
  have same {N A} [DecidableEq N] (D) (p : Committed N A) s w r : p.commit s w r = (Paths.Direct.part D p).commit s w r := (Once.Proof.commit_eq (p := p) (D := D) rfl .rfl).symm
  let D : (Keyed.Kits.Root.held (Y := Y) T.rooted T.under.twinOnce made).Several Unit run.count := ⟨fun i _ => Y.heldBy made ((run.rule i).kitsAt made), w, fun i _ => (run.rule i).namesAt made, fun i _ => (run.rule i).providers.files made⟩
  refine Rooted.directServes (K := Y.held made) (T := Keyed.Kits.Root.held (Y := Y) T.rooted T.under.twinOnce made) (D := D) (x := ())
    (budget := (T.site · |>.budget)) (draw := T.ring.draw) (outset := fun i => (run.rule i).outsetAt made) (more := fun i => (run.rule i).moreAt made)
    (admits := fun i rows s kit => (own i rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => startsAt (run.rule i) made) (fun i => At.begins (run.rule i) made F) (fun i rows s h z a kit => ?_)
    (fun i rows s r h => ⟨(opens i rows s r h).1, fun j => ((opens i rows s r h).2 j).trans (congrArg _ (same ..))⟩) (fun i w s kit => Keyed.Beside.namedInOrder (run.kits i) kit _ w s)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i rows s kit => ?_) (fun name rows s batch a b => ?_)
    fun i rows s kit => Keyed.Beside.onceServes (run.kits i) kit (made kit) (formed.1 kit) _ s _ _
  · have k := (congrArg (fun S : Service T.ring.taggedFace => S.Begins (endRule.on h) fun _ y => Final.Ring.Once.Held (Final.Ring.tagsOf made) (endRule.on h) y) ((run.rule i).wholeAt_isRing made rows s)).mpr
      (Keyed.Ring.At.held (J := T.ring) _ F ((run.rule i).rules rows s) h) z a
    refine (evaluate_underRule ..).trans ((through_evaluate_bind ..).trans ?_)
    split; swap; · rfl
    rename_i e
    exact At.compared made formed ((run.rule i).secrets rows s) (fun j => congrFun (e.symm.trans Keyed.Kits.Outers.Proof.make_eq) j) k kit
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i rows s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (Keyed.OneSetup.Proof.idle _))⟩
  · have k := asked rows s name.1 batch a b
    exact ⟨fun i => (Final.Keyed.Proof.fits (F _) ..).2 (k.1 i), fun m mem => ⟨(k.2 m mem).1, (k.2 m mem).1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ (k.2 m mem).1.1).unique is ((k.2 m mem).2 bits e)⟩⟩
variable (room : T.ring.HasRoom) {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn)
include room quiet stands
omit within few asked in
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem slotsHideAt (rule : T.Rule) (w s) : let first := (outers T.beside).make; let budget kit := (T.site kit).budget; let staff kit := staff rule.kits (rule.weights w) s kit
    ZeroKnowledgeBy (I := T.rooted.slotFace) (Keyed.Ring.slotsInner standIn).perAsk (((rule.providers.behind first).whole budget (Keyed.Kits.drawBehind first T.ring.draw) (Keyed.Kits.outsetBehind first rule.providers.kits budget rule.outsetAt)
      (Keyed.Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s).asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff kit).tagged.best.tells ((rule.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) ((staff kit).tagged.Fits ((rule.weights w).1 kit, s.1 kit) · requests)) Lifetime.turns Keyed.Ring.onceMost (2 ^ 54)) (Keyed.Ring.slotError T.ring) := by
  intro first budget staff
  let whole : Service (T.ring.taggedFace.asking (Option ℕ)) := ((rule.providers.behind first).whole budget (Keyed.Kits.drawBehind first T.ring.draw) (Keyed.Kits.outsetBehind first rule.providers.kits budget rule.outsetAt)
    (Keyed.Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s).asking () slotPart
  have real := Keyed.Kits.Root.real_asked (first := first) (P := rule.providers) (budget := budget) (draw := T.ring.draw) (outset := rule.outsetAt) (more := rule.moreAt) w s
  replace real := Keyed.Kits.Root.real_congr real fun made => rule.wholeAt_isRing made w s
  have k := Ring.slotsHide (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) (cast (by computes) real)
  exact cast (by computes) k
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
theorem hidesTagged (kits : T.last + 1 ≤ 32) : let P := run.providers.behind (outers T.beside).make; let names := Kits.tagged (seals T.beside) key; let U := run.steps keys
    CommitAndProve.Preprocessing.ZeroKnowledge (withTags Tag R).withLinks (Rooted.directLinked U P names) (Kits.budgetOf (fun name => (names name).1) turns links N)
      ((Rooted.directSimulator U P names (Keyed.Ring.slotsInner standIn) Lifetime.turns).linked _) fun queries => if queries ≤ Keyed.Ring.onceMost then Keyed.Ring.onceError T.ring + price keys else 1 := by
  intro P names U
  let at' i w s kit := staff (run.kits i) (run.weights w) s kit
  have f := Final.Ring.Once.formed' formed; have := Lifetime.most
  have each w s : ZeroKnowledgeBy (I := T.rooted.slotFace) (Keyed.Ring.slotsInner standIn).perAsk (Keyed.Kits.Root.slotService run.several (outers T.beside).make (T.site · |>.budget) T.ring.draw (fun i => (run.rule i).outsetAt) (fun i => (run.rule i).moreAt) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Keyed.Ring.onceMost (2 ^ 54)) (Keyed.Ring.slotError T.ring) :=
    undrawn (drawn_hides fun i => OwnSlot.fewerRuns (slotsHideAt formed room quiet stands (run.rule i) w s :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl)
  have told w s (name : Key × Tag) batch (a : R.holds name.1 w s batch) (b : R.takes name.1 batch) : let m := names name
      ((∀ i, (at' i w s m.1).tagged.Fits ((run.weights w).1 _, s.1 _) m.2 (batch.requests.map Asked.client)) ∧ batch.length ≤ 2 ^ 24) ∧ Told ((at' 0 w s m.1).tagged.best.tells ((run.weights w).1 _, s.1 _)) m.2 batch :=
    let k := asked w s name.1 batch a b
    ⟨⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (k.1 i), Rooms.Proof.few _ _ (k.1 0)⟩, Rooms.Proof.told (at' 0 w s _) (key name.1).2 name.2 (k.1 0) k.2⟩
  have still w s i := Keyed.Beside.Proof.onceStill' (run.rule i) w s
  cases keys with
  | none =>
    exact Rooted.hidesBy (K := Keyed.Beside.tagged T.beside) (T := T.rooted) (R := withTags Tag R) (admits := fun w s kit m l => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit)) (each := 2 ^ 24) (parts := 2 ^ 54) ⟨few, by omega⟩
      (fun w s => Rooted.Proof.Hides.real_eq (D := run.several) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (fun i => startsAt (run.rule i)) (still _ s) few within) told
      fun w s => ((each w s).underRule endRule_rare).mono' le_self_add
  | some keys =>
    have cheap : (outers T.beside).make.asExperimentStep.QueryBound (2 ^ 54) := ManyProofsKit.qb_mono (by norm_num) (Keyed.Beside.make_few (J := T.beside) formed.1 kits).queryBound
    have cost : KeyPlan.price (Keyed.Ring.onceMost + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
      rw [show Keyed.Ring.onceMost + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = 2 ^ 54 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Keyed.Ring.onceMost]; ring]
      exact Lifetime.price_le (by omega) (by omega)
    exact Rooted.hidesBy (K := Keyed.Beside.tagged T.beside) (T := T.rooted) (R := withTags Tag R) (admits := fun w s kit m l => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit)) (each := 2 ^ 24) (parts := 2 ^ 54) ⟨few, by omega⟩
      (fun w s => Rooted.Proof.Hides.held_eq (D := run.several) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (fun i => begunAt (run.rule i)) (still _ s) few within) told
      fun w s => (Keyed.Kits.Root.derivedHides (D := run.several) keys cheap (fun i made => asksAt (run.rule i) made formed room w s) (each w s)).mono' (le_of_le_of_eq (add_le_add (add_le_add le_rfl cost) le_rfl) (add_right_comm ..))
end
variable {standIn : T.ring.circle.Secrets} (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32)
include all rooms
include within few asked in
theorem serves (some : ∀ kit, 1 ≤ N kit) : Completeness R.withLinks ((batched run key keys standIn).named.linking.argument fun name => (key name).1) (Kits.budgetOf (fun name => (key name).1) turns links N) 0 := by
  have formed := ringFormed all; have F : T.beside.Formed := fun kit => (formed.1 kit).1
  have opened x : Keyed.Kits.Root.Opens (run.providers.at x) := fun w s r h => opensAt (run.rule r.1) x w s r.2 h
  have fresh := Rooted.ownServes (R := T.rooted) (Y := outers T.beside) T.keeps (Rooted.aheadServes (R := T.rooted) (Y := outers T.beside) (compare := T.under.twinOnce) (key := key) (P := run.providers) (fun _ => rfl) (Keyed.Beside.onceHonest formed.1)
    ⟨(Keyed.Beside.index_counted F (roomOf (zero key)) rooms).1, Keyed.Beside.held_few formed.1⟩ (fun h name => Keyed.Beside.index_honest F (roomOf (zero key)) h name (key name).2.2)
    (Rooted.opensAhead opened) fun made => servesHeld within few asked formed made some)
  cases keys with
  | none => exact fresh
  | some keys => exact Rooted.servesWithin (T := T.rooted) (Y := outers T.beside) T.keeps opened (Rooted.nothingNew keys) fresh
include within few asked in
set_option maxHeartbeats 800000 in
theorem hides (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {ζ} (le' : T.ring.error + Lifetime.square / 2 ^ 182 ≤ ζ) : let X := (batched run key keys standIn).named; let kit name := (key name).1
    CommitAndProve.Preprocessing.ZeroKnowledge R.withLinks (X.linking.argument kit) (Kits.budgetOf kit turns links N) (X.simulator.linked kit) fun queries => if queries ≤ 2 ^ 64 then ζ + price keys else 1 := by
  let J := T.beside; have formed := ringFormed all
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Keyed.Beside.fewKits rooms
  refine Rooted.ownHides (R := T.rooted) (Y := outers J) (Fitting.upTo (Rooted.aheadHides (R := T.rooted) (Y := outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key)
    (Keyed.Beside.index_counted f (roomOf (zero key)) rooms) (Keyed.Beside.make_few once kits) (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) (hidesTagged keys within few asked formed room quiet stands kits)) fun q le => ?_)
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Keyed.Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Keyed.Ring.onceMost; omega)]
  exact le_of_eq_of_le (by ring) (add_le_add (Keyed.Ring.onceError_le.trans le') le_rfl)
theorem places : let X := batched run key keys standIn
    X.batching.SameAtEachPlace X.extractor Asked.Same (fun a b => indexedError (a + b)) ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => indexedError (a + b) :=
  have formed := (Keyed.Beside.formedOnce all).1; let J := T.beside
  have a kit mode := Rooms.slotted (rooms := J.sets kit) mode; have b := Once.Proof.few_both (Keyed.Beside.index_few formed (roomOf (zero key)) rooms) (Keyed.Beside.make_few formed (Keyed.Beside.fewKits rooms)); have c kit := Rooms.fewBatch (formed kit).1
  ⟨Rooted.sameAtEachPlace (Y := outers J) a b c ⟨by norm_num, le_rfl⟩, Rooted.sameOnLinks (Y := outers J) a b c ⟨by norm_num, le_rfl⟩⟩
variable (one : Sets.OneFrame T.beside.sets) (kept : Sets.Kept T.beside.sets) (twins : T.under.Kept) (shaped : T.under.TwinsFormed) (digests : 2 * (T.last + 1) + T.guards ≤ 35) (common : T.beside.Common)
include one kept twins shaped digests common
/-- **Binding, and soundness for each marked request**: it is right at all weights with the tensors of the root's rows. -/
theorem sound {Q : Relation Key T.Model (Safeguards T.beside) Asked Unit} {takes} (right : ∀ name rows s r, (∀ w, T.Of rows w → (relation key (Valid T.beside) (IsVerdict T.beside) (Admits T.beside)).holds name w s r) → Q.holds name rows s r) :
    let X := (batched run key keys standIn).named; let kit name := (key name).1; let A := X.linking.argument kit; let E := X.linking.extractor kit X.extractor; let ε a b := UnderRoot.Pinned.rootError (a + b)
    Binding A E ε ∧ Soundness (Q.inBatches takes fun _ _ _ _ => ()).withLinks A E ε := by
  let J := T.beside
  have old := pinnedAny (zero key) run.providers all rooms one kept twins shaped digests common (Keyed.Ring.onceInner standIn) 0
  have game := onDigests rooms all one twins shaped kept digests (roomOf (zero key))
  rw [← (Keyed.Beside.Proof.indexingOnce rooms all (roomOf (zero key))).1.2] at game
  exact ⟨Rooted.ownBinding (R := T.rooted) (Y := outers J) (Keyed.Kits.Root.ByKit.fromAll (R := T.rooted) (Y := outers J) (S := Keyed.Kits.Root.seatedByKit _ _ (Keyed.Ring.slotsInner standIn) ⟨fun _ _ => 0, fun _ _ _ => 0⟩ 0) old.1 old.2).1,
    Rooted.ownSound (R := T.rooted) (Y := outers J) (Keyed.Beside.joinsAlone common).safeguard (Keyed.Beside.onceHonest all.2.1) game (fun _ => rfl) (fun name rows s r a b => right name rows s r fun _ of => ⟨a _ (of _), fun bits m => b bits m _ (of _)⟩)
      fun h name => (Keyed.Beside.index_honest (Keyed.Beside.formedOnce all).2 (roomOf (zero key)) h name (key name).2.2).taken⟩
end InBatches.OnTree
end KL.Keyed
