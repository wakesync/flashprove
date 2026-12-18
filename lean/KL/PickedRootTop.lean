-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootTop.lean: completeness and zero knowledge of the single theorems under a root, where inputs and secrets are picked after queries. After KL/KeyedOnceRootHidden, KeyedRootRunTree, KeyedRootRunSecure, KeyedRootKeysTree, KeyedRootJoinedTop and KeyedRootKeysTop, whose limits hold. -/
import KL.PickedRootRing
import KL.PickedRootWraps
import KL.PickedKits
import KL.KeyedRootKeysTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
variable {l : QueryLog}
namespace Ring
open Final.Ring
variable {J : Final.Ring}
/-- slotsInner, begun on given answers. -/
def slotsFrom (standIn : J.circle.Secrets) (l : QueryLog) : ServiceSimulator (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  .behind (J.making.asExperimentStep.withValues (l.lookup ·)) fun made L => let t := tagsOf made
    Compiler.Joint.from' (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)) (Given.joined l L)
variable [Lifetime]
/-- The error without the searches that may fail. -/
def plainError (copies : ℕ) : ℝ≥0∞ := copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))
theorem plainError_le {copies : ℕ} : plainError copies + 7 * (1 / 2 ^ 250) ≤ (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 := by
  rw [plainError, add_mul (copies : ℝ≥0∞), ENNReal.add_div, add_assoc, add_assoc, add_assoc (_ / _)]; refine add_le_add le_rfl ?_; over_turns
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
/-- An ask shows one slot. -/
theorem slotsOf {standIn : J.circle.Secrets} {t : Service J.taggedFace} (still : t.Still) {leak admits ε} (paired : ∀ b, ∀ told ∈ PMF.support (leak b), told.1.isSome → told.2.isSome) (k : Hidden (I := J.taggedFace) l (behindFrom (fun t => programAt t standIn (ownFiles t standIn)) l) t leak (.all admits Lifetime.turns onceMost (2 ^ 64)) ε) :
    Hidden (I := J.taggedFace.asking (Option ℕ)) l (slotsFrom standIn l).perAsk (t.asking () slotPart) (slotLeak leak) (.all admits Lifetime.turns onceMost Lifetime.turns)
      (ε + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have := Lifetime.most
  let L : Limits J.taggedFace.Mode := .all admits Lifetime.turns onceMost Lifetime.turns
  let Q (made : J.Made) : Star.Program (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option ℕ → Option (List ℕ)) := let t := tagsOf made; (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)).perAsk
  have z := OwnSlot.askedAt (limits := L) (leak' := slotLeak leak) (d := []) (most := 2 ^ 24) (parts := Lifetime.turns) (S' := fun made T => Compiler.Joint.from' (I := J.taggedFace.asking (Option ℕ)) (Q made) (Given.joined l T)) OwnSlot.hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) () slotPart still (Mix.ideal_behind _) (Mix.ideal_behind _)
    (OwnSlot.fewerAt k (fun _ _ => id) le_rfl le_rfl (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by omega))
    (fun made T n => let small := onceSlots (tagsOf made) standIn.own; let first := (fleetAt (tagsOf made)).firsts standIn.own; let more := ownFiles (tagsOf made) standIn
      ((OwnSlot.jointLazy _ small (by norm_num) first more).world (OwnSlot.jointStarts _ small (by norm_num) first more (Given.joined l T)) leak paired n :)) fun _ _ => remembering_consistent _ _ _ _
  exact Hidden.mono z (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (show onceMost + Lifetime.turns * 2 ^ 24 ≤ _ by unfold onceMost; omega)) _))
end Ring
namespace Tree
variable [Lifetime] {T : Tree} {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) {standIn : T.ring.circle.Secrets}
variable (standIn) in
/-- sealedOnce, with the simulator begun on given answers. -/
def onceFrom (rule : T.Rule) (l : QueryLog) := (Kits.Root.namedOnce (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce rule.providers key (Beside.index T.beside (Beside.roomOf key)) T.extractor (Beside.safeguardsExtractor T.beside) (Ring.innerFrom standIn l) Lifetime.turns).simulator
variable (standIn) in
/-- The same for Run.pinned. -/
def Run.pinnedFrom {seating} (run : T.Run seating) (l : QueryLog) : (run.pinned key standIn).linking.Simulator Unit :=
  (Kits.Root.pinnedByKit (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce run.providers key (Beside.index T.beside (Beside.roomOf key)) T.extractor (Beside.someSafeguards T.beside)
    (Kits.Root.seatedByKit _ _ (Ring.slotsFrom standIn l) (seating.on (Beside.untagged T.beside)) Lifetime.turns)).simulator
variable (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32)
include all rooms
theorem plain {P} : Coinless (2 ^ 56) (Kits.Root.ahead (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce P key (Beside.index T.beside (Beside.roomOf key))).argument.index := have formed := Beside.formedOnce all
  Once.Coinless.more (Kits.Root.plain (Beside.index_plain formed.2 _) (Beside.index_few formed.1 _ rooms) ⟨Beside.make_few formed.1 (Beside.fewKits rooms), Beside.make_plain formed.1⟩) (by norm_num)
variable (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) (le : l.length ≤ 2 ^ 66)
include room quiet stands le
omit rooms in
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem serviceAt (rule : T.Rule) (w s) : let first := (Beside.outers T.beside).make; let budget kit := (T.site kit).budget; let staff kit := Beside.Proof.staff rule.kits (rule.weights w) s kit; let x kit := ((rule.weights w).1 kit, s.1 kit)
    let whole := (rule.providers.behind first).whole budget (Kits.drawBehind first T.ring.draw) (Kits.outsetBehind first rule.providers.kits budget rule.outsetAt) (Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s
    let leak := leakOfAll fun kit => leakWithLinks ((staff kit).tagged.best.tells (x kit)); let limits := Limits.all (fun kit move requests => Option.elim move (requests = []) ((staff kit).tagged.Fits (x kit) · requests)) Lifetime.turns Ring.onceMost
    Hidden (I := (Beside.tagged T.beside).wholeFace.also T.rooted.Files) l (Ring.innerFrom standIn l) ((whole.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) leak) (limits (2 ^ 64)) (Ring.plainError T.ring.copies + 5 * stuckAt l) ∧
    Hidden (I := T.rooted.slotFace) l (Ring.slotsFrom standIn l).perAsk (whole.asking () slotPart) (slotLeak leak) (limits Lifetime.turns) (Ring.plainError T.ring.copies + 4 * stuckAt l) := by
  intro first budget staff x whole leak limits
  have formed := ringFormed all; have := Lifetime.least
  have real := Kits.Root.real_behind (first := first) (P := rule.providers) (budget := budget) (draw := T.ring.draw) (outset := rule.outsetAt) (more := rule.moreAt) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => rule.wholeAt_isRing made w s)).mp real
  have few : Ring.onceMost + l.length + 2 ^ 46 ≤ Lifetime.turns * 2 ^ 50 := by unfold Ring.onceMost; omega
  have a := Ring.onceHidesAt (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) few (cast (by computes) real)
  have b := Ring.slotsOf (J := T.ring) (t := whole) (fun σ => Kits.still_whole (draw := Kits.drawBehind first T.ring.draw) (outset := Kits.outsetBehind first rule.providers.kits budget rule.outsetAt) (fun kit => Kits.still_behind fun made => Beside.Proof.onceStill' rule _ s made kit) σ) (TwoParty.Proof.pairedAll fun _ => .withLinks _)
    (Ring.wholeHides (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) few (cast (by computes) real))
  replace a := Hidden.mono a (ε' := Ring.plainError T.ring.copies + 5 * stuckAt l) (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (le_self_add.trans (le_self_add.trans few))) _)) (by rw [Ring.plainError]; ring))
  replace b := Hidden.mono b (ε' := Ring.plainError T.ring.copies + 4 * stuckAt l) (le_of_eq (add_right_comm ..))
  exact ⟨cast (by computes) a, cast (by computes) b⟩
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem onceAt (rule : T.Rule) {N links turns} (within : ∀ kit, links ≤ (T.site kit).budget.links ∧ N ≤ (T.site kit).budget.batches) (few : turns * (T.last + 1) ≤ Lifetime.turns) :
    HidesAt l (T.relation key).withLinks (sealedOnce key rule standIn).linking.argument (renewing links N turns) (onceFrom key standIn rule l).linked fun t => if t ≤ 2 ^ 64 then Ring.plainError T.ring.copies + 7 * stuckAt l else 1 := by
  let J := T.beside; have formed := ringFormed all; let names := (Beside.seals J).names key
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  have fewer := (Nat.le_mul_of_pos_right _ T.last.succ_pos).trans few
  let staff w s kit := Beside.Proof.staff rule.kits (rule.weights w) s kit
  have hidden := Kits.Root.hiddenAt (l := l) (K := Beside.tagged J) (T := T.rooted) (key := names) (R := T.taggedRelation names) (parts := 2 ^ 64) (admits := fun w s kit => (staff w s kit).tagged.Fits ((rule.weights w).1 kit, s.1 kit))
    (tells := fun w s kit => (staff w s kit).tagged.best.tells ((rule.weights w).1 kit, s.1 kit)) (Kits.Root.starts_behind (P := rule.providers) (startsAt rule)) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v ok =>
      have v := v _ (rule.paired w)
      have fits := Final.Rooms.Proof.fitted (staff w s _) (Beside.untagged J (names name).1).2 ((rule.weights w).1 _, s.1 _) _ (absurd · ok.1) ok.2
      ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (names name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩) fun w s => (serviceAt all room quiet stands le rule w s).1
  refine HidesAt.upTo (Kits.Root.onceAt (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := rule.providers) (key := key) (R' := T.relation key) (untagged key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits)
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) T.extractor (Beside.safeguardsExtractor J) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul fewer (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Ring.onceMost; omega)]
  exact le_of_eq (by ring)
variable {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating)
omit rooms in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem Run.drawnAt (w s) : let staff i kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
    Hidden (I := T.rooted.slotFace) l (Ring.slotsFrom standIn l).perAsk (Kits.Root.slotService run.several (Beside.outers T.beside).make (T.site · |>.budget) T.ring.draw (fun i => (run.rule i).outsetAt) (fun i => (run.rule i).moreAt) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff 0 kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff i kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Ring.onceMost Lifetime.turns) (Ring.plainError T.ring.copies + 4 * stuckAt l) :=
  Given.drawn fun i => OwnSlot.fewerAt ((serviceAt all room quiet stands le (run.rule i) w s).2 :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl
end Tree
namespace Tree.Run
variable [Lifetime] {T : Tree} {Key : Type} {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating) (key : Key → (Beside.seals T.beside).Place × ℕ) {standIn : T.ring.circle.Secrets}
  (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) (le : l.length ≤ 2 ^ 66)
  {links N : Fin (T.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (few : turns ≤ Lifetime.turns)
include all rooms room quiet stands le within few
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem pinnedAt : let kitOf name := (key name).1.1
    HidesAt l (run.fitting key).withLinks ((run.pinned key standIn).linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) ((run.pinnedFrom key standIn l).linked kitOf) fun t => if t ≤ 2 ^ 64 then Ring.plainError T.ring.copies + 7 * stuckAt l else 1 := by
  let J := T.beside; have formed := ringFormed all; let names := (Beside.seals J).names key
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  let staff i w s kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have hidden := Kits.Root.dealingAt (l := l) (K := Beside.tagged J) (T := T.rooted) (D := run.several) (key := names) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (seating := seating.on (Beside.untagged J)) (company := fun w s m => run.kits.dealer.batch w s (Beside.untagged J m))
    (R := run.fitting fun name => (Beside.untagged J (names name).1, (names name).2)) (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (staff 0 w s _) (Beside.untagged J (names name).1).2 (names name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) (fun i => startsAt (run.rule i)) fun w s => (run.drawnAt all room quiet stands le w s).underRule
  refine HidesAt.upTo (Kits.Root.pinnedAt (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key) (run.same key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits)
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) T.extractor (Beside.someSafeguards J) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Ring.onceMost; omega)]
  exact le_of_eq (by ring)
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy Service.AsksAtMost in
theorem keysAt (keys : KeyPlan (Beside.tagged T.beside).Turn) : let kitOf name := (key name).1.1
    HidesAt l (run.fitting key).withLinks ((run.fromKeys keys key standIn).linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (((run.prover keys key standIn).simulator (run.pinnedFrom key standIn l)).linked kitOf)
      fun t => if t ≤ 2 ^ 64 then Ring.plainError T.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 := by
  let J := T.beside; have formed := ringFormed all; let names := (Beside.seals J).names key
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  let staff i w s kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have cheap : (Beside.outers J).make.asExperimentStep.QueryBound (2 ^ 54) := ManyProofsKit.qb_mono (by norm_num) (Beside.make_few once kits).queryBound
  have price : KeyPlan.price (Ring.onceMost + l.length + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Ring.onceMost + l.length + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = l.length + 2 ^ 54 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Ring.onceMost]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have hidden := Kits.Root.fromKeysAt (l := l) (K := Beside.tagged J) (T := T.rooted) (D := run.several) (key := names) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (seating := seating.on (Beside.untagged J)) (company := fun w s m => run.kits.dealer.batch w s (Beside.untagged J m))
    (R := run.fitting fun name => (Beside.untagged J (names name).1, (names name).2)) (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (staff 0 w s _) (Beside.untagged J (names name).1).2 (names name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) (plan := keys) (run.providers.behind (Beside.outers J).make) (fun i => begunAt (run.rule i)) (fun w s i => Beside.Proof.onceStill' (run.rule i) w s)
    fun w s => Hidden.mono (Kits.Root.derivedAt (D := run.several) keys cheap (fun i made => asksAt (run.rule i) made formed room w s) (run.drawnAt all room quiet stands le w s)) (add_le_add (add_le_add le_rfl price) le_rfl)
  refine HidesAt.upTo (Kits.Root.provedAt (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key) (run.same key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits)
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) T.extractor (Beside.someSafeguards J) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Ring.onceMost; omega)]
  exact le_of_eq (by ring)
end Tree.Run
variable [Lifetime] {copies : ℕ}
namespace UnderRoot.Once
/-- **Completeness and zero knowledge for kits under one root, with inputs and secrets picked after queries**, at the error of isPreprocessingArgument. -/
theorem servesAndHides (planner : Planner) (rule : Rule copies) :
    (scheme planner rule).hashed.ServesAndHides (fun pp _ l => Named.simulatorIf fun passes : Passes copies pp => Tree.onceFrom (T := passes.toPasses.tree) pp.kits.key passes.toPasses.standIn (rule pp passes.toPasses) l) 0
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 :=
  Named.servesAndHides (n := 2 ^ 56) Ring.plainError_le fun spec par passes => let P := passes.toPasses; ⟨⟨Tree.plain (T := P.tree) _ passes.formedOnce passes.rooms, passes.turns.1⟩, secure passes _, fun l le => by
    have fewer : P.tree.ring.copies ≤ copies := le_of_eq_of_le (Fin.sum_const ((planner.derive spec par).last + 1) (par.links + 1)) passes.few.2
    refine (congrArg (fun R : Relation _ _ _ _ _ => HidesAt l R.withLinks _ _ _ _) P.relation_eq).mpr ?_
    exact Picked.HidesAt.within (Tree.onceAt (T := P.tree) _ passes.formedOnce passes.rooms P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 (by omega) _ (fun _ => ⟨le_rfl, le_rfl⟩) passes.turns.2) (by unfold Ring.plainError; gcongr)⟩
end UnderRoot.Once
namespace Joined.UnderRoot
open OwnRoot (Planner PublicParameters)
open InOrder.OwnCounts (Order)
variable {seatings : Keyed.AsRun.Kits.Seatings} {order : Order} {kept : Bit} {pp : PublicParameters}
abbrev budget (pp : PublicParameters) : Budget pp.kits.Key (Option Request) := byGroup pp.kits.kitOf pp.par.turns fun kit => renewing (pp.kits.kit kit).par.links (pp.kits.kit kit).par.requests pp.par.turns
set_option maxHeartbeats 800000 in
attribute [local irreducible] HidesAt in
theorem triedAt {bit ζ} (passes : Passes copies order pp) {seating} (run : passes.once.tree.Run seating) (X : NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit pp.kits.Kit) (attempt : Try ((relation pp).showing bit) X.argument)
    (fits : ∀ key rows safeguards request, (relation pp).holds key rows safeguards request → (relation pp).takes key request → bit key rows safeguards request →
      (pp.kits.kit key.1.1).first (order pp.kits key.1.1 key.1.2).1 ∧ run.kits.Deals (run.weights rows) safeguards (order.key key).1 (alone key.2 request)) {S : X.linking.Simulator Unit}
    (k : HidesAt l (run.fitting pp.kits.key).withLinks (X.linking.argument pp.kits.kitOf) (budget pp) (S.linked pp.kits.kitOf) ζ) :
    HidesAt l ((relation pp).showing bit).withLinks ((X.inOrder attempt order.key).linking.argument pp.kits.kitOf) (budget pp) ((attempt.simulatorByKey order.key S).linked pp.kits.kitOf) ζ := by
  choose asked back using fun kit => (passes.ordered kit).back
  refine HidesAt.inOrder (tried := order.key) attempt (fun _ => rfl) k (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right takes => ?_
  have fits := fits key w s r right takes; have back := back _ key.1.2 (takes _ (.head _)).choose_spec.1.1; replace right := right _ ((run.rule 0).of w)
  have plain {key w} (v : pp.kits.relation.holds key w s r) : (Beside.relation passes.once.beside pp.kits.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases bit key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, List.forall_mem_singleton.2 (run.kits.deals_ofRoom _ s _ _ takes)⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((Proof.claims passes ..).mpr right), List.forall_mem_singleton.2 (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) (back.2 (fits rfl).1)⟩
section
variable (provider : Provider copies seatings order kept)
/-- **The simulator**, begun on given answers. -/
def simulatorFrom (passes : pp.Passes copies) (l : QueryLog) : (keyed provider passes).linking.Simulator Bool :=
  (provider.attempt pp passes).simulatorByKey order.key ((provider.runs pp passes).pinnedFrom (T := passes.tree) pp.kits.key passes.standIn l)
attribute [local irreducible] HidesAt Tree.Run.pinned Tree.Run.pinnedFrom Tree.Run.prover in
theorem hidesAt (passes : Passes copies order pp) {l} (le : l.length ≤ 2 ^ 66) : HidesAt l ((relation pp).showing (kept pp)).withLinks ((keyed provider passes.once).linking.argument pp.kits.kitOf) (budget pp) ((simulatorFrom provider passes.once l).linked pp.kits.kitOf)
    fun t => if t ≤ 2 ^ 64 then Ring.plainError passes.once.tree.ring.copies + 7 * stuckAt l else 1 := by
  have P := passes.once; let run := provider.runs pp P
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have k := run.pinnedAt (T := P.tree) pp.kits.key P.formed P.rooms P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 le within P.turns.2
  exact triedAt passes run (below P run) (provider.attempt pp P) (provider.fits pp P) k
theorem plain (passes : pp.Passes copies) : Coinless (2 ^ 56) (keyed provider passes).argument.index := ((Tree.plain (T := passes.tree) (P := (provider.runs pp passes).providers) pp.kits.key passes.formed passes.rooms).map _).map _
/-- **Completeness and zero knowledge under a pinned root, with inputs and secrets picked after queries**, at the error of isPreprocessingArgument; where the asker keeps the counts, and where the provider does. -/
theorem servesAndHides (planner : Planner) :
    (scheme provider planner).hashed.ServesAndHides (fun pp _ l => NamedByKey.simulatorIf fun passes : Passes copies order pp => simulatorFrom provider passes.once l) 0
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 := by
  refine HashedByKey.servesAndHides (n := 2 ^ 56) (c := 7) (fun _ => trivial) Ring.plainError_le fun spec par _ => ⟨?_, ?_, fun l le => ?_⟩
  · exact NamedByKey.ifPasses_cases (S := fun p => simulatorFrom provider p.once []) (fun X _ => Coinless (2 ^ 56) X.argument.index) (fun p => plain provider p.once) ⟨trivial, fun _ => ⟨_, rfl⟩⟩
  · exact have k := ((isPreprocessingArgument provider planner).1 spec par).1; ⟨k.core.completeness, k.linked.completeness⟩
  refine NamedByKey.ifPasses_cases (fun X S => HidesAt l _ (X.linking.argument _) _ (S.linked _) _) (fun p => Picked.HidesAt.within (hidesAt provider p (by omega)) ?_) (HidesAt.refused rfl (PMF.pure_map ..))
  have fewer : p.once.tree.ring.copies ≤ copies := p.once.few.2
  unfold Ring.plainError; gcongr
end
namespace WithKeys
variable (provider : Provider copies seatings order kept)
/-- **The simulator**, begun on given answers. -/
def simulatorFrom (passes : pp.Passes copies) (l : QueryLog) : (keyed provider passes).linking.Simulator Bool := let run := provider.runs pp passes
  (provider.attempt pp passes).simulatorByKey order.key ((run.prover (T := passes.tree) (provider.keys pp passes) pp.kits.key passes.standIn).simulator (run.pinnedFrom (T := passes.tree) pp.kits.key passes.standIn l))
attribute [local irreducible] HidesAt Tree.Run.pinned Tree.Run.pinnedFrom Tree.Run.prover in
theorem hidesAt (passes : Passes copies order pp) {l} (le : l.length ≤ 2 ^ 66) : HidesAt l ((relation pp).showing (kept pp)).withLinks ((keyed provider passes.once).linking.argument pp.kits.kitOf) (budget pp) ((simulatorFrom provider passes.once l).linked pp.kits.kitOf)
    fun t => if t ≤ 2 ^ 64 then Ring.plainError passes.once.tree.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 := by
  have P := passes.once; let run := provider.runs pp P; let keys := provider.keys pp P
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have k := run.keysAt (T := P.tree) pp.kits.key P.formed P.rooms P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 le within P.turns.2 keys
  exact triedAt passes run (below P run keys) (provider.attempt pp P) (provider.fits pp P) k
theorem plain (passes : pp.Passes copies) : Coinless (2 ^ 56) (keyed provider passes).argument.index := ((Tree.plain (T := passes.tree) (P := (provider.runs pp passes).providers) pp.kits.key passes.formed passes.rooms).map _).map _
/-- **The same with draws from keys.** -/
theorem servesAndHides (planner : Planner) :
    (scheme provider planner).hashed.ServesAndHides (fun pp _ l => NamedByKey.simulatorIf fun passes : Passes copies order pp => simulatorFrom provider passes.once l) 0
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := by
  refine HashedByKey.servesAndHides (n := 2 ^ 56) (c := 7) (fun _ => trivial) (le_of_eq_of_le (add_right_comm ..) (add_le_add Ring.plainError_le le_rfl)) fun spec par _ => ⟨?_, ?_, fun l le => ?_⟩
  · exact NamedByKey.ifPasses_cases (S := fun p => simulatorFrom provider p.once []) (fun X _ => Coinless (2 ^ 56) X.argument.index) (fun p => plain provider p.once) ⟨trivial, fun _ => ⟨_, rfl⟩⟩
  · exact have k := ((isPreprocessingArgument provider planner).1 spec par).1; ⟨k.core.completeness, k.linked.completeness⟩
  refine NamedByKey.ifPasses_cases (fun X S => HidesAt l _ (X.linking.argument _) _ (S.linked _) _) (fun p => Picked.HidesAt.within (hidesAt provider p (by omega)) ?_) (HidesAt.refused rfl (PMF.pure_map ..))
  have fewer : p.once.tree.ring.copies ≤ copies := p.once.few.2
  unfold Ring.plainError; gcongr
end WithKeys
end Joined.UnderRoot
end KL.Keyed
