-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetRootTop.lean: zero knowledge of the single theorems under a root, with picks after queries, by simulators that ask the oracle and set answers. After KL/PickedRootTop, whose limits hold. -/
import KL.PickedSetRootRing
import KL.PickedSetRootWraps
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
variable {l : QueryLog}
namespace Ring
open Final.Ring
variable {J : Final.Ring}
/-- The service's simulator as a program, which opens each slot at its ask. -/
def slotsProgram (standIn : J.circle.Secrets) : Star.Program (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  .behind J.making.asExperimentStep fun made => let t := tagsOf made; Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)
set_option maxHeartbeats 800000 in
attribute [local irreducible] Given.Close in
theorem slotsBy [Lifetime] {standIn : J.circle.Secrets} {t : Service J.taggedFace} (still : t.Still) {leak admits ε} (paired : ∀ b, ∀ told ∈ PMF.support (leak b), told.1.isSome → told.2.isSome) (k : Given.Close (I := J.taggedFace) l ((wholeProgram standIn).simulatorFrom (l.lookup ·)) t leak (.all admits Lifetime.turns onceMost (2 ^ 64)) ε) :
    Given.Close (I := J.taggedFace.asking (Option ℕ)) l ((slotsProgram standIn).perAsk.simulatorFrom (l.lookup ·)) (t.asking () slotPart) (slotLeak leak) (.all admits Lifetime.turns onceMost Lifetime.turns)
      (ε + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have := Lifetime.most
  let L : Limits J.taggedFace.Mode := .all admits Lifetime.turns onceMost Lifetime.turns
  let Q (made : J.Made) : Star.Program (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option ℕ → Option (List ℕ)) := let t := tagsOf made; (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)).perAsk
  have z := OwnSlot.lazyClose (I := J.taggedFace) (limits := L) (most := 2 ^ 24) (parts := Lifetime.turns) (Q := Q) (ask := ()) (cut := slotPart) (less := fun told ask => told.map (cutTo ask)) (ok := fun now later => now.isSome → later.isSome) (P := fun made => programAt (tagsOf made) standIn (ownFiles (tagsOf made) standIn))
    (fun made => (OwnSlot.jointLazy _ (onceSlots (tagsOf made) standIn.own) (by norm_num) ((fleetAt (tagsOf made)).firsts standIn.own) (ownFiles (tagsOf made) standIn) :)) (fun made => (OwnSlot.jointStarts _ (onceSlots (tagsOf made) standIn.own) (by norm_num) ((fleetAt (tagsOf made)).firsts standIn.own) (ownFiles (tagsOf made) standIn) :)) still paired
    (OwnSlot.fewerClose k (fun _ _ => id) le_rfl le_rfl (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by omega))
  exact Given.Close.mono z (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (show onceMost + Lifetime.turns * 2 ^ 24 ≤ _ by unfold onceMost; omega)) _))
end Ring
namespace Tree
variable [Lifetime] {T : Tree} {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) {standIn : T.ring.circle.Secrets}
variable (standIn) in
/-- **The simulator for kits under a root.** -/
def onceSetter (rule : T.Rule) : (sealedOnce key rule standIn).linking.Setter Unit :=
  Kits.Root.onceSetter (T := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce rule.providers key (Beside.index T.beside (Beside.roomOf key)) (Kits.Root.setter _ _ (Ring.firstProgram standIn))
variable (standIn) in
/-- The same under pins, with links by kit and a drawn slot. -/
def Run.setter {seating} (run : T.Run seating) : (run.pinned key standIn).linking.Setter Unit :=
  Kits.Root.pinnedSetter (T := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce run.providers key (Beside.index T.beside (Beside.roomOf key)) (Kits.Root.seatedSetter _ _ (Ring.slotsProgram standIn) (seating.on (Beside.untagged T.beside)))
theorem Run.setter_at {seating} (run : T.Run seating) : (run.setter key standIn).at = fun f => Kits.Root.pinnedWith (T := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce run.providers key (Beside.index T.beside (Beside.roomOf key))
    (Kits.Root.seatedUnlogged _ _ ((Ring.slotsProgram standIn).at f) (seating.on (Beside.untagged T.beside)) Lifetime.turns) := funext fun _ => (Kits.Root.pinnedSetter_at ..).trans (congrArg _ (Kits.Root.seatedSetter_at ..))
variable (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32)
include all rooms
variable (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) (le : l.length ≤ 2 ^ 66)
include room quiet stands le
omit rooms in
set_option maxHeartbeats 800000 in
attribute [local irreducible] Given.Close in
theorem serviceBy (rule : T.Rule) (w s) : let first := (Beside.outers T.beside).make; let budget kit := (T.site kit).budget; let staff kit := Beside.Proof.staff rule.kits (rule.weights w) s kit; let x kit := ((rule.weights w).1 kit, s.1 kit)
    let whole := (rule.providers.behind first).whole budget (Kits.drawBehind first T.ring.draw) (Kits.outsetBehind first rule.providers.kits budget rule.outsetAt) (Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s
    let leak := leakOfAll fun kit => leakWithLinks ((staff kit).tagged.best.tells (x kit)); let limits := Limits.all (fun kit move requests => Option.elim move (requests = []) ((staff kit).tagged.Fits (x kit) · requests)) Lifetime.turns Ring.onceMost
    Given.Close (I := (Beside.tagged T.beside).wholeFace.also T.rooted.Files) l ((Ring.firstProgram standIn).simulatorFrom (l.lookup ·)) ((whole.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) leak) (limits (2 ^ 64)) (Ring.plainError T.ring.copies + 5 * stuckAt l) ∧
    Given.Close (I := T.rooted.slotFace) l ((Ring.slotsProgram standIn).perAsk.simulatorFrom (l.lookup ·)) (whole.asking () slotPart) (slotLeak leak) (limits Lifetime.turns) (Ring.plainError T.ring.copies + 4 * stuckAt l) := by
  intro first budget staff x whole leak limits
  have formed := ringFormed all; have := Lifetime.least
  have real := Kits.Root.real_behind (first := first) (P := rule.providers) (budget := budget) (draw := T.ring.draw) (outset := rule.outsetAt) (more := rule.moreAt) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => rule.wholeAt_isRing made w s)).mp real
  have few : Ring.onceMost + l.length + 2 ^ 46 ≤ Lifetime.turns * 2 ^ 50 := by unfold Ring.onceMost; omega
  have a := Ring.firstBy (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) few (cast (by computes) real)
  have b := Ring.slotsBy (J := T.ring) (t := whole) (fun σ => Kits.still_whole (draw := Kits.drawBehind first T.ring.draw) (outset := Kits.outsetBehind first rule.providers.kits budget rule.outsetAt) (fun kit => Kits.still_behind fun made => Beside.Proof.onceStill' rule _ s made kit) σ) (TwoParty.Proof.pairedAll fun _ => .withLinks _)
    (Ring.wholeBy (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) few (cast (by computes) real))
  replace a := Given.Close.mono a (ε' := Ring.plainError T.ring.copies + 5 * stuckAt l) (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (le_self_add.trans (le_self_add.trans few))) _)) (by rw [Ring.plainError]; ring))
  replace b := Given.Close.mono b (ε' := Ring.plainError T.ring.copies + 4 * stuckAt l) (le_of_eq (add_right_comm ..))
  exact ⟨cast (by computes) a, cast (by computes) b⟩
set_option maxHeartbeats 800000 in
attribute [local irreducible] Given.Close in
theorem onceBy (rule : T.Rule) {N links turns} (within : ∀ kit, links ≤ (T.site kit).budget.links ∧ N ≤ (T.site kit).budget.batches) (few : turns * (T.last + 1) ≤ Lifetime.turns) :
    HidesBy l (T.relation key).withLinks (sealedOnce key rule standIn).linking.argument (renewing links N turns) (fun f => ((onceSetter key standIn rule).at f).linked) fun t => if t ≤ 2 ^ 64 then Ring.plainError T.ring.copies + 7 * stuckAt l else 1 := by
  let J := T.beside; have formed := ringFormed all; let names := (Beside.seals J).names key
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  have fewer := (Nat.le_mul_of_pos_right _ T.last.succ_pos).trans few
  let staff w s kit := Beside.Proof.staff rule.kits (rule.weights w) s kit
  have hidden := Kits.Root.hiddenBy (l := l) (K := Beside.tagged J) (T := T.rooted) (key := names) (R := T.taggedRelation names) (parts := 2 ^ 64) (admits := fun w s kit => (staff w s kit).tagged.Fits ((rule.weights w).1 kit, s.1 kit))
    (tells := fun w s kit => (staff w s kit).tagged.best.tells ((rule.weights w).1 kit, s.1 kit)) (Kits.Root.starts_behind (P := rule.providers) (startsAt rule)) within ⟨few, by have := Lifetime.most; omega⟩ (fun _ _ _ _ => ⟨_, rfl⟩) (fun w s name request v ok =>
      have v := v _ (rule.paired w)
      have fits := Final.Rooms.Proof.fitted (staff w s _) (Beside.untagged J (names name).1).2 ((rule.weights w).1 _, s.1 _) _ (absurd · ok.1) ok.2
      ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (names name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩) fun w s => (serviceBy all room quiet stands le rule w s).1
  rw [show (onceSetter key standIn rule).at = _ from funext fun f => (Kits.Root.onceSetter_at ..).trans (congrArg _ (congrArg _ (Kits.Root.setter_at _ _ _ Lifetime.turns f)))]
  refine HidesBy.upTo (Kits.Root.onceBy (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := rule.providers) (key := key) (R' := T.relation key) (untagged key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits)
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul fewer (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Ring.onceMost; omega)]
  exact le_of_eq (by ring)
variable {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating)
omit rooms in
attribute [local irreducible] Given.Close in
theorem Run.drawnBy (w s) : let staff i kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
    Given.Close (I := T.rooted.slotFace) l ((Ring.slotsProgram standIn).perAsk.simulatorFrom (l.lookup ·)) (Kits.Root.slotService run.several (Beside.outers T.beside).make (T.site · |>.budget) T.ring.draw (fun i => (run.rule i).outsetAt) (fun i => (run.rule i).moreAt) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff 0 kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff i kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Ring.onceMost Lifetime.turns) (Ring.plainError T.ring.copies + 4 * stuckAt l) :=
  Given.Close.drawn fun i => OwnSlot.fewerClose ((serviceBy all room quiet stands le (run.rule i) w s).2 :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl
end Tree
namespace Tree.Run
variable [Lifetime] {T : Tree} {Key : Type} {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating) (key : Key → (Beside.seals T.beside).Place × ℕ) {standIn : T.ring.circle.Secrets}
  (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) (le : l.length ≤ 2 ^ 66)
  {links N : Fin (T.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (few : turns ≤ Lifetime.turns)
include all rooms room quiet stands le within few
set_option maxHeartbeats 800000 in
attribute [local irreducible] Given.Close in
theorem pinnedBy : let kitOf name := (key name).1.1
    HidesBy l (run.fitting key).withLinks ((run.pinned key standIn).linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (fun f => ((run.setter key standIn).at f).linked kitOf) fun t => if t ≤ 2 ^ 64 then Ring.plainError T.ring.copies + 7 * stuckAt l else 1 := by
  let J := T.beside; have formed := ringFormed all; let names := (Beside.seals J).names key
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  let staff i w s kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have hidden := Kits.Root.dealingBy (l := l) (K := Beside.tagged J) (T := T.rooted) (D := run.several) (key := names) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (seating := seating.on (Beside.untagged J)) (company := fun w s m => run.kits.dealer.batch w s (Beside.untagged J m))
    (R := run.fitting fun name => (Beside.untagged J (names name).1, (names name).2)) (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    within ⟨few, le_rfl⟩ (fun _ _ _ _ => ⟨_, rfl⟩) (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (staff 0 w s _) (Beside.untagged J (names name).1).2 (names name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) (fun i => startsAt (run.rule i)) fun w s => (run.drawnBy all room quiet stands le w s).underRule
  rw [run.setter_at]
  refine HidesBy.upTo (Kits.Root.pinnedBy (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key) (run.same key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits)
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Ring.onceMost; omega)]
  exact le_of_eq (by ring)
set_option maxHeartbeats 800000 in
attribute [local irreducible] Given.Close Service.AsksAtMost in
theorem keysBy (keys : KeyPlan (Beside.tagged T.beside).Turn) : let kitOf name := (key name).1.1
    HidesBy l (run.fitting key).withLinks ((run.fromKeys keys key standIn).linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (fun f => ((run.prover keys key standIn).simulator ((run.setter key standIn).at f)).linked kitOf)
      fun t => if t ≤ 2 ^ 64 then Ring.plainError T.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 := by
  let J := T.beside; have formed := ringFormed all; let names := (Beside.seals J).names key
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  let staff i w s kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have cheap : (Beside.outers J).make.asExperimentStep.QueryBound (2 ^ 54) := ManyProofsKit.qb_mono (by norm_num) (Beside.make_few once kits).queryBound
  have price : KeyPlan.price (Ring.onceMost + l.length + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Ring.onceMost + l.length + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = l.length + 2 ^ 54 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Ring.onceMost]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have hidden := Kits.Root.fromKeysBy (l := l) (K := Beside.tagged J) (T := T.rooted) (D := run.several) (key := names) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (seating := seating.on (Beside.untagged J)) (company := fun w s m => run.kits.dealer.batch w s (Beside.untagged J m))
    (R := run.fitting fun name => (Beside.untagged J (names name).1, (names name).2)) (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    within ⟨few, le_rfl⟩ (fun _ _ _ _ => ⟨_, rfl⟩) (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (staff 0 w s _) (Beside.untagged J (names name).1).2 (names name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) (plan := keys) (run.providers.behind (Beside.outers J).make) (fun i => begunAt (run.rule i)) (fun w s i => Beside.Proof.onceStill' (run.rule i) w s)
    fun w s => Given.Close.mono (Kits.Root.derivedBy (D := run.several) keys cheap (fun i made => asksAt (run.rule i) made formed room w s) (run.drawnBy all room quiet stands le w s)) (add_le_add (add_le_add le_rfl price) le_rfl)
  rw [run.setter_at]
  refine HidesBy.upTo (Kits.Root.provedBy (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key) (run.same key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits)
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Ring.onceMost; omega)]
  exact le_of_eq (by ring)
end Tree.Run
variable [Lifetime] {copies : ℕ}
namespace UnderRoot.Once
/-- **Zero knowledge for kits under one root, by a simulator that reads no query.** -/
theorem hidesBySetting (planner : Planner) (rule : Rule copies) :
    (scheme planner rule).hashed.HidesBySetting (fun pp _ => Named.setterIf fun passes : Passes copies pp => Tree.onceSetter (T := passes.toPasses.tree) pp.kits.key passes.toPasses.standIn (rule pp passes.toPasses))
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 :=
  Named.hidesBySetting (n := 2 ^ 56) Ring.plainError_le fun spec par passes => let P := passes.toPasses; ⟨⟨Tree.plain (T := P.tree) _ passes.formedOnce passes.rooms, passes.turns.1⟩, fun l le => by
    have fewer : P.tree.ring.copies ≤ copies := le_of_eq_of_le (Fin.sum_const ((planner.derive spec par).last + 1) (par.links + 1)) passes.few.2
    refine (congrArg (fun R : Relation _ _ _ _ _ => HidesBy l R.withLinks _ _ _ _) P.relation_eq).mpr ?_
    exact HidesBy.within (Tree.onceBy (T := P.tree) _ passes.formedOnce passes.rooms P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 (by omega) _ (fun _ => ⟨le_rfl, le_rfl⟩) passes.turns.2) (by unfold Ring.plainError; gcongr)⟩
end UnderRoot.Once
namespace Joined.UnderRoot
open OwnRoot (Planner PublicParameters)
open InOrder.OwnCounts (Order)
variable {seatings : Keyed.AsRun.Kits.Seatings} {order : Order} {kept : Bit} {pp : PublicParameters}
set_option maxHeartbeats 800000 in
attribute [local irreducible] HidesBy in
theorem triedBy {bit ζ} (passes : Passes copies order pp) {seating} (run : passes.once.tree.Run seating) (X : NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit pp.kits.Kit) (attempt : Try ((relation pp).showing bit) X.argument)
    (fits : ∀ key rows safeguards request, (relation pp).holds key rows safeguards request → (relation pp).takes key request → bit key rows safeguards request →
      (pp.kits.kit key.1.1).first (order pp.kits key.1.1 key.1.2).1 ∧ run.kits.Deals (run.weights rows) safeguards (order.key key).1 (alone key.2 request)) {S : CommitAndProve.Oracle 256 → X.linking.Simulator Unit}
    (k : HidesBy l (run.fitting pp.kits.key).withLinks (X.linking.argument pp.kits.kitOf) (budget pp) (S · |>.linked pp.kits.kitOf) ζ) :
    HidesBy l ((relation pp).showing bit).withLinks ((X.inOrder attempt order.key).linking.argument pp.kits.kitOf) (budget pp) (fun f => (attempt.simulatorByKey order.key (S f)).linked pp.kits.kitOf) ζ := by
  choose asked back using fun kit => (passes.ordered kit).back
  refine HidesBy.inOrder (tried := order.key) attempt (fun _ => rfl) k (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right takes => ?_
  have fits := fits key w s r right takes; have back := back _ key.1.2 (takes _ (.head _)).choose_spec.1.1; replace right := right _ ((run.rule 0).of w)
  have plain {key w} (v : pp.kits.relation.holds key w s r) : (Beside.relation passes.once.beside pp.kits.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases bit key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, List.forall_mem_singleton.2 (run.kits.deals_ofRoom _ s _ _ takes)⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((Proof.claims passes ..).mpr right), List.forall_mem_singleton.2 (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) (back.2 (fits rfl).1)⟩
section
variable (provider : Provider copies seatings order kept)
/-- **The simulator.** -/
def setter (passes : pp.Passes copies) : (keyed provider passes).linking.Setter Bool :=
  (provider.attempt pp passes).setterByKey order.key ((provider.runs pp passes).setter (T := passes.tree) pp.kits.key passes.standIn)
attribute [local irreducible] HidesBy Tree.Run.pinned Tree.Run.setter Tree.Run.prover in
theorem hidesBy (passes : Passes copies order pp) {l} (le : l.length ≤ 2 ^ 66) : HidesBy l ((relation pp).showing (kept pp)).withLinks ((keyed provider passes.once).linking.argument pp.kits.kitOf) (budget pp) (fun f => ((setter provider passes.once).at f).linked pp.kits.kitOf)
    fun t => if t ≤ 2 ^ 64 then Ring.plainError passes.once.tree.ring.copies + 7 * stuckAt l else 1 := by
  have P := passes.once; let run := provider.runs pp P
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have k := run.pinnedBy (T := P.tree) pp.kits.key P.formed P.rooms P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 le within P.turns.2
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg (LinkingByKey.Simulator.linked pp.kits.kitOf) (Try.setterByKey_at ..))).mpr ?_
  exact triedBy passes run (below P run) (provider.attempt pp P) (provider.fits pp P) k
/-- **Zero knowledge under a pinned root, by a simulator that reads no query**; where the asker keeps the counts, and where the provider does. -/
theorem hidesBySetting (planner : Planner) :
    (scheme provider planner).hashed.HidesBySetting (fun pp _ => NamedByKey.setterIf fun passes : Passes copies order pp => setter provider passes.once)
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 := by
  refine HashedByKey.hidesBySetting (n := 2 ^ 56) (c := 7) Ring.plainError_le (fun _ => trivial) fun spec par _ => ⟨?_, fun l le => ?_⟩
  · exact NamedByKey.setter_cases (fun p => setter provider p.once) (fun X _ => Coinless (2 ^ 56) X.argument.index) (fun p => plain provider p.once) ⟨trivial, fun _ => ⟨_, rfl⟩⟩
  refine NamedByKey.setter_cases _ (fun X S => HidesBy l _ (X.linking.argument _) _ (fun f => (S.at f).linked _) _) (fun p => HidesBy.within (hidesBy provider p (l := l) (by omega)) ?_) (HidesBy.refused rfl fun _ => PMF.pure_map ..)
  have fewer : p.once.tree.ring.copies ≤ copies := p.once.few.2
  unfold Ring.plainError; gcongr
end
namespace WithKeys
variable (provider : Provider copies seatings order kept)
/-- **The simulator.** -/
def setter (passes : pp.Passes copies) : (keyed provider passes).linking.Setter Bool := let run := provider.runs pp passes
  (provider.attempt pp passes).setterByKey order.key ((run.prover (T := passes.tree) (provider.keys pp passes) pp.kits.key passes.standIn).setter (run.setter (T := passes.tree) pp.kits.key passes.standIn))
attribute [local irreducible] HidesBy Tree.Run.pinned Tree.Run.setter Tree.Run.prover in
theorem hidesBy (passes : Passes copies order pp) {l} (le : l.length ≤ 2 ^ 66) : HidesBy l ((relation pp).showing (kept pp)).withLinks ((keyed provider passes.once).linking.argument pp.kits.kitOf) (budget pp) (fun f => ((setter provider passes.once).at f).linked pp.kits.kitOf)
    fun t => if t ≤ 2 ^ 64 then Ring.plainError passes.once.tree.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 := by
  have P := passes.once; let run := provider.runs pp P; let keys := provider.keys pp P
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have k := run.keysBy (T := P.tree) pp.kits.key P.formed P.rooms P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 le within P.turns.2 keys
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg (LinkingByKey.Simulator.linked pp.kits.kitOf) (Try.setterByKey_at ..))).mpr ?_
  exact triedBy passes run (below P run keys) (provider.attempt pp P) (provider.fits pp P) k
/-- **The same with draws from keys.** -/
theorem hidesBySetting (planner : Planner) :
    (scheme provider planner).hashed.HidesBySetting (fun pp _ => NamedByKey.setterIf fun passes : Passes copies order pp => setter provider passes.once)
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := by
  refine HashedByKey.hidesBySetting (n := 2 ^ 56) (c := 7) (le_of_eq_of_le (add_right_comm ..) (add_le_add Ring.plainError_le le_rfl)) (fun _ => trivial) fun spec par _ => ⟨?_, fun l le => ?_⟩
  · exact NamedByKey.setter_cases (fun p => setter provider p.once) (fun X _ => Coinless (2 ^ 56) X.argument.index) (fun p => plain provider p.once) ⟨trivial, fun _ => ⟨_, rfl⟩⟩
  refine NamedByKey.setter_cases _ (fun X S => HidesBy l _ (X.linking.argument _) _ (fun f => (S.at f).linked _) _) (fun p => HidesBy.within (hidesBy provider p (l := l) (by omega)) ?_) (HidesBy.refused rfl fun _ => PMF.pure_map ..)
  have fewer : p.once.tree.ring.copies ≤ copies := p.once.few.2
  unfold Ring.plainError; gcongr
end WithKeys
end Joined.UnderRoot
end KL.Keyed
