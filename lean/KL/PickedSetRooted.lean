-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetRooted.lean: zero knowledge of KL/PickedRootedTop by a simulator that asks the oracle and sets answers. After KL/PickedRootHides; the limits of KL/PickedRootedTop hold. -/
import KL.PickedSetRootTop
import KL.PickedSetShared
import KL.PickedRootedTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Picked
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
variable {l : QueryLog}
namespace Ring
open KL.Final.Ring KL.Keyed.Ring
variable {J : Final.Ring} [Lifetime] (formed : J.Formed) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Given.Close in
theorem hidesBy (k : Tied x) (hands : Final.Ring.Proof.Hands x) (t : Seal J) (fine : Fine t) {q} (le : q + l.length ≤ Lifetime.turns * 2 ^ 50) : let K := J.runBy other
    Given.Close (I := J.taggedFace) l ((programAt t standIn).simulatorFrom (l.lookup ·)) (taggedBesides (J := K) x (proversAt (J := K) t) (filesBy (J := K) t x (proversAt (J := K) t) hands.held))
      (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i))) (Final.Ring.Keyed.tags (J := K) x q) (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := by
  intro K
  let _ : Star.At.Given := ⟨l⟩
  have near := acrossAt t formed fine hands room quiet stands k q (le.trans (Nat.mul_le_mul_left _ (by norm_num)))
  rw [if_pos (show q + Star.At.size ≤ _ from le), ← stuck_law] at near
  have z := Compiler.Joint.closeAt (node := (sites (J := K) t x standIn.own).node) near
  rw [besides_eq (J := K) t formed fine standIn.own]
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Given.Close in
/-- At one slot an ask, for any service that first hashes, and then serves by these rules under the bytes that it finds. -/
theorem slotsBy (rules : Rules x) {X : Type} {first : DeterministicOracleAlgorithm X} (few : first.asExperimentStep.QueryBound (2 ^ 47)) (bytes : X → Seal J) (fine : ∀ z, Fine (bytes z)) {t : Service J.taggedFace} (still : t.Still) (le : l.length ≤ 2 ^ 66)
    (real : Mix.Real (I := J.taggedFace) first.asExperimentStep t fun z => served (J := J.runBy other) (bytes z) rules) : let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    Given.Close (I := J.taggedFace.asking (Option ℕ)) l ((Star.Program.behind (I := J.taggedFace.asking (Option ℕ)) first.asExperimentStep fun z => let t := bytes z
        Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)).perAsk.simulatorFrom (l.lookup ·)) (t.asking () slotPart)
      (slotLeak (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i)))) (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost Lifetime.turns) (plainError J.copies + 4 * stuckAt l) := by
  intro C
  have := Lifetime.most; have := Lifetime.least
  obtain ⟨k, hands, e⟩ := filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [served, (e _ _).1, fun t => (e t (filesAt t rules)).2] at real
  have z := Given.Close.behind (I := J.taggedFace) (l := l) (t := t) (s := fun z => taggedBesides (J := J.runBy o) y (proversAt (J := J.runBy o) (bytes z)) (filesBy (J := J.runBy o) (bytes z) y (proversAt (J := J.runBy o) (bytes z)) hands.held))
    (S := fun z => (programAt (J := J) (bytes z) standIn).simulatorFrom) few (cast (by computes) real) (Given.ideal_behind (I := J.taggedFace) fun z => programAt (J := J) (bytes z) standIn)
    fun z l' u => hidesBy formed room quiet stands (other := o) (x := y) k hands (bytes z) (fine z) (l := l') (q := onceMost) (by unfold onceMost; omega)
  let leak : VerifiableInference.Batch J.taggedFace.Mode → _ := leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))
  let L : Limits J.taggedFace.Mode := .all (fun i move requests => Option.elim move (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost Lifetime.turns
  replace z : Given.Close (I := J.taggedFace) l ((Star.Program.behind (I := J.taggedFace) first.asExperimentStep fun z => programAt (J := J) (bytes z) standIn).simulatorFrom (l.lookup ·)) t leak { L with parts := 2 ^ 64 }
    (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := cast (by computes) z
  let Q (z : X) : Star.Program (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option ℕ → Option (List ℕ)) := let t := bytes z; (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)).perAsk
  have w := OwnSlot.lazyClose (I := J.taggedFace) (limits := L) (most := 2 ^ 24) (parts := Lifetime.turns) (Q := Q) (ask := ()) (cut := slotPart) (less := fun told ask => told.map (cutTo ask)) (ok := fun now later => now.isSome → later.isSome) (P := fun z => programAt (J := J) (bytes z) standIn)
    (fun z => (OwnSlot.jointLazy _ (slots (bytes z) standIn.own) (by norm_num) ((fleetAt (bytes z)).firsts standIn.own) (ownFiles (bytes z) standIn) :)) (fun z => (OwnSlot.jointStarts _ (slots (bytes z) standIn.own) (by norm_num) ((fleetAt (bytes z)).firsts standIn.own) (ownFiles (bytes z) standIn) :)) still (TwoParty.Proof.pairedAll fun _ => .withLinks _)
    (OwnSlot.fewerClose z (fun _ _ => id) le_rfl le_rfl (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by omega))
  exact Given.Close.mono w (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (show onceMost + Lifetime.turns * 2 ^ 24 ≤ Lifetime.turns * 2 ^ 50 by unfold onceMost; omega)) _)) (add_right_comm ..))
end Ring
namespace Root
open KL.Keyed (Seating Request)
open KL.Keyed.Beside (untagged)
section
variable {T : Keyed.Tree} (bytes : Seal T)
/-- The service's simulator as a program. -/
def slotsProgram (standIn : T.ring.circle.Secrets) : Star.Program (rooted bytes).slotFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := .behind (Kits.outers bytes.kits).make.asExperimentStep fun made => let t := ringSeal bytes made
  Compiler.Joint.slotsProgram ((Ring.fleetAt t).sites standIn.own) ((Ring.fleetAt t).firsts standIn.own) (Ring.ownFiles t standIn)
variable [Lifetime] {seating : Seating (Keyed.Beside.kits T.beside).Place} (run : T.Run seating) {Key : Type}
/-- The simulator ahead of tries. -/
def ownSetter (keys : KeyPlan (Keyed.Beside.tagged T.beside).Turn) (standIn : T.ring.circle.Secrets) (key : Key → (Σ kit, (T.beside.sets kit).Places) × ℕ) : (own bytes run keys standIn key).linking.Setter Unit :=
  Prover.setter _ (Keyed.Kits.Root.pinnedSetter (T := rooted bytes) (Y := Kits.outers bytes.kits) (twins bytes) (dealing bytes run) key (Kits.index bytes.kits (Kits.roomOf key)) (Keyed.Kits.Root.seatedSetter _ _ (slotsProgram bytes standIn) (seating.on (untagged T.beside))))
variable (apart : bytes.Apart) (bare : ∀ kit, (T.under.root kit).papers.guard.part.near = none) (all : Sets.AllFormedOnce T.beside.sets) (room : T.ring.HasRoom)
  {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32)
include apart bare all room quiet stands rooms
set_option maxHeartbeats 800000 in
attribute [local irreducible] Given.Close in
theorem serviceBy (le : l.length ≤ 2 ^ 66) (rule : T.Rule) (w s) : let first := (Kits.outers bytes.kits).make; let budget kit := (T.site kit).budget; let staff kit := Keyed.Beside.Proof.staff rule.kits (rule.weights w) s kit; let x kit := ((rule.weights w).1 kit, s.1 kit)
    let P := providers bytes rule; let whole := (P.behind first).whole budget (Keyed.Kits.drawBehind first T.ring.draw) (Keyed.Kits.outsetBehind first P.kits budget (outsetAt bytes rule)) (Keyed.Kits.Root.moreBehind first P budget T.ring.draw (outsetAt bytes rule) (moreAt bytes rule)) w s
    Given.Close (I := (rooted bytes).slotFace) l ((slotsProgram bytes standIn).perAsk.simulatorFrom (l.lookup ·)) (whole.asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff kit).tagged.best.tells (x kit))))
      (Limits.all (fun kit move requests => Option.elim move (requests = []) ((staff kit).tagged.Fits (x kit) · requests)) Lifetime.turns Keyed.Ring.onceMost Lifetime.turns) (Keyed.Ring.plainError T.ring.copies + 4 * stuckAt l) := by
  intro first budget staff x P whole
  have real := Keyed.Kits.Root.real_behind (first := first) (P := P) (budget := budget) (draw := T.ring.draw) (outset := outsetAt bytes rule) (more := moreAt bytes rule) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => whole_isRing bytes rule made w s)).mp real
  have b := Ring.slotsBy (J := T.ring) (l := l) (fun kit => (all.2.1 kit).1) room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s)
    (Kits.make_quiet bytes.kits all.2.1 (Keyed.Beside.fewKits rooms)).few.queryBound (ringSeal bytes) (fine bytes apart bare) (t := whole)
    (fun σ => Keyed.Kits.still_whole (draw := Keyed.Kits.drawBehind first T.ring.draw) (outset := Keyed.Kits.outsetBehind first P.kits budget (outsetAt bytes rule)) (fun kit => Keyed.Kits.still_behind fun made _ _ _ => ⟨_, rfl⟩) σ) le (cast (by computes) real)
  exact cast (by computes) b
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Given.Close Service.AsksAtMost in
theorem sets {links N : Fin (T.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (few : turns ≤ Lifetime.turns) (keys : KeyPlan (Keyed.Beside.tagged T.beside).Turn) (key : Key → (Σ kit, (T.beside.sets kit).Places) × ℕ) (le : l.length ≤ 2 ^ 66) :
    let kitOf name := (key name).1.1
    HidesBy l (run.fitting key).withLinks ((own bytes run keys standIn key).linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (fun f => ((ownSetter bytes run keys standIn key).at f).linked kitOf)
      fun t => if t ≤ 2 ^ 64 then Keyed.Ring.plainError T.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 := by
  let J := T.beside; have once : J.FormedOnce := all.2.1; have f : J.Formed := fun kit => (once kit).1; have kits := Keyed.Beside.fewKits rooms
  let Y := Kits.outers bytes.kits; let P := dealing bytes run; let names := Y.seals.names key; let I := Kits.index bytes.kits (Kits.roomOf key)
  have one := Kits.index_quiet bytes.kits once (Kits.roomOf key) rooms; have make := Kits.make_quiet bytes.kits once kits
  let R := run.fitting fun name => (untagged J (names name).1, (names name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := run.same key name tag
  let staff i w s kit := Keyed.Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mpr k
  have price : KeyPlan.price (Keyed.Ring.onceMost + l.length + (2 ^ 47 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Keyed.Ring.onceMost + l.length + (2 ^ 47 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = l.length + 2 ^ 47 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Keyed.Ring.onceMost]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have drawn w s : Given.Close (I := (rooted bytes).slotFace) l ((slotsProgram bytes standIn).perAsk.simulatorFrom (l.lookup ·)) (Keyed.Kits.Root.slotService (several bytes run) Y.make (T.site · |>.budget) T.ring.draw (fun i => outsetAt bytes (run.rule i)) (fun i => moreAt bytes (run.rule i)) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Keyed.Ring.onceMost Lifetime.turns) (Keyed.Ring.plainError T.ring.copies + 4 * stuckAt l) :=
    Given.Close.drawn fun i => OwnSlot.fewerClose (serviceBy (l := l) bytes apart bare all room quiet stands rooms (by omega) (run.rule i) w s :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl
  have hidden := Keyed.Kits.Root.fromKeysBy (l := l) (K := Kits.kits bytes.kits) (T := rooted bytes) (D := several bytes run) (key := names) (outset := fun i => outsetAt bytes (run.rule i)) (more := fun i => moreAt bytes (run.rule i)) (seating := seating.on (untagged J))
    (company := fun w s m => run.kits.dealer.batch w s (untagged J m)) (R := R) (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    within ⟨few, le_rfl⟩ (fun _ _ _ _ => ⟨_, rfl⟩) (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), Keyed.AsRun.Rooms.Proof.told (staff 0 w s _) (untagged J (names name).1).2 (names name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩)
    (plan := keys) (P.behind Y.make) (fun i => begunFixed bytes (run.rule i)) (fun _ _ _ _ _ _ _ _ => ⟨_, rfl⟩)
    fun w s => Given.Close.mono (Keyed.Kits.Root.derivedBy (D := several bytes run) keys make.few.queryBound (fun i made => asksAt bytes apart bare all room (run.rule i) made w s) (drawn w s)) (add_le_add (add_le_add le_rfl price) le_rfl)
  rw [show (ownSetter bytes run keys standIn key).at = _ from funext fun f => (Prover.setter_at ..).trans (congrArg _ ((Keyed.Kits.Root.pinnedSetter_at ..).trans (congrArg _ (Keyed.Kits.Root.seatedSetter_at _ _ _ _ Lifetime.turns f))))]
  refine HidesBy.upTo (Keyed.Kits.Root.provedBy (T := rooted bytes) (Y := Y) (compare := twins bytes) (P := P) (key := key) same ⟨one.few, Kits.pasted_few bytes.kits once⟩ make.few
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Keyed.Once.Proof.fewPastesBy (x := A.names ((bytes.kits.1 kit).at 0)) (n := ((bytes.kits.1 kit).batch 0).length) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Kits.kits bytes.kits).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Keyed.Ring.onceMost; omega)]
  exact le_of_eq (by ring)
end
open KL.Keyed
open Keyed.OwnRoot (Planner PublicParameters)
open InOrder.OwnCounts (Order)
open Joined.UnderRoot (relation Bit)
variable [Lifetime] {copies : ℕ} {order : Order} {papers : Papers} {pp : PublicParameters} {seatings : Keyed.AsRun.Kits.Seatings} {kept : Bit} (tries : Tries copies order seatings kept)
attribute [local irreducible] own in
/-- **The simulator** under these bytes. -/
def setter (passes : pp.Passes copies) (bytes : Seal passes.tree) : (keyed tries passes bytes).linking.Setter Bool :=
  (tries.attempt pp passes bytes).setterByKey order.key (ownSetter bytes (tries.runs pp passes) (tries.keys pp passes) passes.standIn pp.kits.key)
attribute [local irreducible] HidesBy own ownSetter in
theorem Proof.setsAt {d} (takes : Takes order papers pp d) (le : l.length ≤ 2 ^ 66) : HidesBy l ((relation pp).showing (kept pp)).withLinks ((keyed tries takes.once (d.1 takes.once).1).linking.argument pp.kits.kitOf) (Joined.UnderRoot.budget pp)
    (fun f => ((setter tries takes.once (d.1 takes.once).1).at f).linked pp.kits.kitOf) fun t => if t ≤ 2 ^ 64 then Keyed.Ring.plainError takes.once.tree.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 := by
  have P := takes.once; let run := tries.runs pp P; let X := own (d.1 P).1 run (tries.keys pp P) P.standIn pp.kits.key
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have k := sets (T := P.tree) (d.1 P).1 run takes.apart.1 P.bare P.formed P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 P.rooms within P.turns.2 (tries.keys pp P) pp.kits.key le
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg (LinkingByKey.Simulator.linked pp.kits.kitOf) (Try.setterByKey_at ..))).mpr ?_
  exact Joined.UnderRoot.triedBy takes.toPasses run ⟨X.argument, X.linking, X.extractor, X.simulator []⟩ (tries.attempt pp P _) (tries.fits pp P) k
end Root
end KL.Picked
