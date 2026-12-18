-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceBench.lean: statements 4 and 5 for kits and judges in one view, under keys for the batches and for the one-time files. -/
import KL.FinalKeyedBenchShown
import KL.FinalOnceJudgeServe
import KL.FinalOnceShown
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference Counted
open scoped ENNReal Classical
namespace Seat
/-- The form that keys ask. -/
def FormedOnce : Seat → Prop | kit s | sealed s _ => s.rooms.FormedOnce | judge j .. => j.FormedOnce
/-- The indexers of the seat's one-time programs. -/
def making : Seat → DeterministicOracleAlgorithm Stamps | kit s => s.rooms.outer.make | sealed s b => (s.rooms.outerUnder b).make | judge j .. => j.outer.make
/-- The seat's bytes, with the tags behind the first bytes of the one-time programs. -/
def stampedNames : (s : Seat) → Stamps → Names s.Tagged
  | kit s, made => s.rooms.namesTagged (s.rooms.stamped s.rooms.own made) | sealed s b, made => s.rooms.namesTagged (s.rooms.stamped b made)
  | judge j .., made => let x := j.stamped made; ⟨x.bound, x.guardBound, x.frame, x.guardFrame, fun m => (j.kernel.under x j.schedules.describe.length).describe m.2⟩
abbrev roomsStamping {kinds} (rooms : Rooms kinds) (b : rooms.Seal) (z) := (rooms.sealingUnder b).stamped (rooms.indexingUnder b) rooms.named ℕ z
abbrev judgeStamping (j : Judge) (made : Stamps) := let x := j.stamped made; let n := j.schedules.describe.length
  (j.kernel.sealingAt x n j.schedules.indexFrame).stamped (j.kernel.indexingAt x n j.schedules.indexFrame ()) judgeNamed ℕ (j.outer.stamp made)
/-- What the provider adds: as adding, with the openings in the first files and the packed seals. -/
def stamping : (s : Seat) → Stamps → type_of% s.adding
  | kit s, made => (roomsStamping s.rooms (s.rooms.stamped s.rooms.own made) (s.rooms.outer.stamp made)).withLinks _
  | sealed s b, made => (roomsStamping s.rooms (s.rooms.stamped b made) ((s.rooms.outerUnder b).stamp made)).withLinks _
  | judge j .., made => ((judgeStamping j made).withLinks _).renamed (Option.map fun _ => ()) (Option.map fun _ => ⟨(), ()⟩) fun | none | some _ => rfl
def OnceServed : (s : Seat) → s.Secrets → Hash → ServiceView (keyedTurns s.Places) → Prop
  | kit s, x => fun hash => s.provider.AsRunBy s.budget x.2 x.1 hash s.rooms.outer (Final.Provider.Opens (setup := s.rooms.setup 0) x.2 x.1 hash)
  | sealed s b, x => fun hash => s.provider.AsRunBy s.budget x.2 x.1 hash (s.rooms.outerUnder b) ((s.rooms.sealed b 0).Opens x.2 x.1 hash)
  | judge _ _ b _, x => fun hash view => Judge.Provider.OnceServed b x.2 x.1 hash (plainKeyed view)
abbrev stampedTroupe (s : Seat) (T : s.Tables) (made : Stamps) := (s.tagged T).named (s.stampedNames made)
abbrev stampedNode (s : Seat) (T : s.Tables) (made : Stamps) : Star.Node ℕ := (s.stampedTroupe T made).node (s.plans.links s.papers.pair) s.someTagged (s.blank T) (2 ^ 26) s.budget
theorem stampingBack (s : Seat) (made) : (s.stamping made).back = s.adding.back := by cases s <;> rfl
end Seat
namespace Bench
variable (J : Bench)
abbrev Made : Type := Fin J.n → Stamps
def FormedOnce : Prop := ∀ i, (J.seat i).FormedOnce
/-- **The first step** makes the indexes of each seat's one-time programs. -/
def making : DeterministicOracleAlgorithm J.Made := .each fun i => (J.seat i).making
abbrev taggedFace : Interface := (Ride.Linked Unit ℕ).all fun i => Option (J.seat i).Tagged
def stamping (made : J.Made) : type_of% J.adding := Recast.all (I := Ride.Linked Unit ℕ) (fun i => (J.seat i).stamping (made i)) Beside.keyedPart
theorem stampingBack (made) : (J.stamping made).back = J.adding.back := funext fun m => congrArg (Sigma.mk m.1) (congrFun (Seat.stampingBack ..) m.2)
def addingOnce : Recast (J.taggedFace.also J.Made) J.interface.Mode J.interface.Published J.interfaceAsRun.BatchFile := Recast.behind J.stamping _ Beside.keyedPart J.stampingBack fun _ => id
def onceError [Lifetime] : ℝ≥0∞ := J.error + J.copies ^ 2 * J.n / 2 ^ 160
variable {J} (tables : J.Tables) (x : J.Secrets)
def stampedFleet (made : J.Made) := (fleet tables).named fun i : Fin J.n => (J.seat i).stampedNames (made i)
def stampedSeats (made : J.Made) : Service J.taggedFace := Kits.together (I := Ride.Linked Unit ℕ) J.draw (fun i => ((J.seat i).stampedNode (tables i) (made i)).service (x i)) fun i drawn =>
  Kits.outset ((J.seat i).stampedNode (tables i) (made i)) (x i) (((J.seat i).stampedTroupe (tables i) (made i)).written J.size (drawn ∘ J.master i))
def onceUnruled : Service J.interface := routed (I := J.interfaceAsRun) (route x) (Service.grading (I := J.interfaceAsRun) (Service.recast J.addingOnce (.after J.making.asExperimentStep (stampedSeats tables x)) :) (scores x))
/-- **The service** first makes the indexes of all one-time programs, and goes on as under the batches' keys. -/
def onceService : Service J.interface := (onceUnruled tables x).underRule endRule
def onceDrawn {count} (tables : Fin (count + 1) → J.Tables) (x : J.Secrets) (keys : Option (KeyPlan J.interface.Call)) : Service J.interface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => onceUnruled (tables c) x
def onceBelow := ServiceSimulator.after (I := J.taggedFace) J.making.asExperimentStep fun made => ((stampedFleet tables made).sites x).simulatorFrom
/-- **The simulator** runs the first step, makes all copies at these stand-in secrets, and adds the same on its own answers. -/
def onceSimulator : ServiceSimulator J.interface (J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (ServiceSimulator.grading (I := J.interfaceAsRun) (J.addingOnce.simulator (onceBelow tables x)) J.classes)
/-- As Served. -/
def OnceServed (hash : Hash) (view : ServiceView J.interface) : Prop :=
  ((∀ i, (J.seat i).OnceServed (x i) hash (ServiceView.only (I := keyedTurns Unit) (asRun view) i)) ∧
    ∃ id : Fin J.masters → Commitment, ∀ i, (view.published i).1 = id (J.master i false) ∧ (view.published i).2.map (·.safeguardCommitment) = [id (J.master i true)]) ∧
  ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.seat _).standsFor shown.2.1.1.2⟩ = shown.1
def lateBelow := Later.after (I := J.taggedFace) (first := J.making.asExperimentStep) fun made => Afterwards.fromTable (stampedFleet tables made) x
/-- The simulator of 5, which makes a client's file when it is shown. -/
def onceOpening : Opening (onceSimulator tables x) J.interface.Mode (Option ℕ × Bool) := Afterwards.named (I := J.interfaceAsRun) (Later.labelled (Later.recast (lateBelow tables x) J.addingOnce) J.classes)
end Bench

/-! ## Proofs -/

namespace Seat
def TagsAt : (s : Seat) → Stamps → Hash → s.Tagged → Prop
  | kit s, made => Sealing.Tagged (s.rooms.indexingUnder (s.rooms.stamped s.rooms.own made)) s.rooms.named | sealed s b, made => Sealing.Tagged (s.rooms.indexingUnder (s.rooms.stamped b made)) s.rooms.named
  | judge j .., made => Sealing.Tagged (j.kernel.indexingAt (j.stamped made) j.schedules.describe.length j.schedules.indexFrame ()) judgeNamed
variable (s : Seat) (T : s.Tables) (x : s.Secrets) (made : Stamps)
theorem tagsAt (h c p m) : ∀ y ∈ (s.stamping made).mode (((s.stamping made).start c p).evaluate h) m, s.TagsAt made h y := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s <;> obtain _ | m := m <;> rintro _ ⟨⟩ <;> exact Outer.tagged_mode ..
theorem guardsAt (p k) : ((s.stamping made).shows p k).map (·.safeguardCommitment) = p.map (·.safeguardCommitment) :=
  have e own : (p.map (newly own)).map (·.safeguardCommitment) = p.map (·.safeguardCommitment) := List.map_map.trans (List.map_congr_left fun f _ => by dsimp only [Function.comp]; unfold newly; split <;> rfl)
  by cases s <;> exact e _
theorem partsAt : (s.stamping made).part = Beside.keyedPart := by cases s <;> exact funext fun | none | some (.inl _) | some (.inr _) => rfl
theorem blindAt (k) : ∀ batch : VerifiableInference.Batch (Option s.Places), leakWithLinks ((s.tagged T).tells x) ⟨(s.stamping made).mode k batch.mode, batch.members⟩ = leakWithLinks ((s.troupe T).tells x) batch := by
  cases s <;> rintro ⟨_ | _, _⟩ <;> rfl
theorem modeAt (k) (m : s.Places) : ∃ tag, (s.stamping made).mode k (some m) = some ⟨m.1, m.2, tag⟩ ∧ (s.stamping made).mode k none = none := by cases s <;> exact ⟨_, rfl, rfl⟩
theorem framedAt (c) : (bif c then (s.stampedNames made).guardFrame else (s.stampedNames made).frame) = s.frame c := by cases s <;> cases c <;> rfl
variable {s} (formed : s.FormedOnce)
include formed
theorem formedOf : s.Formed := by cases s <;> exact formed.1
theorem cheapAt : s.making.asExperimentStep.QueryBound (2 ^ 42) ∧ (s.stamping made).Asks (2 ^ 54) (5 * 2 ^ 47 + 4) ∧ Keyed.Proof.Blind (s.stamping made) := by
  have more {I M P F} {R : Recast I M P F} {a b} (k : R.Asks a b) (le : a ≤ 2 ^ 54) : R.Asks (2 ^ 54) b := ⟨fun c p => ManyProofsKit.qb_mono le (k.1 c p), k.2⟩
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s
  · exact ⟨(Rooms.cheap formed).1, (more (Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll _ formed.1) ((Rooms.cheap formed).2 _)) (by norm_num)).withLinks _, (Once.Proof.blindStamped (Keyed.Proof.blindRoomsUnder formed.1 _) _).withLinks _⟩
  · exact ⟨(Rooms.cheapUnder formed y).1, (more (Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll _ formed.1) ((Rooms.cheapUnder formed y).2 _)) (by norm_num)).withLinks _, (Once.Proof.blindStamped (Keyed.Proof.blindRoomsUnder formed.1 _) _).withLinks _⟩
  have c := Judge.Proof.cheapAt formed (j.stamped made)
  have k : (judgeStamping j made).Asks _ _ := more (Sealing.stamped_asks (Sealing.asks c.1 c.2) ((Judge.Proof.cheapOnce formed).2 made)) (by norm_num)
  have b : Keyed.Proof.Blind (judgeStamping j made) := Once.Proof.blindStamped (fun _ _ _ => Keyed.Proof.blind_then (Keyed.Proof.blind_then (Judge.Proof.pasteAsksAt formed ..))) _
  exact ⟨(Judge.Proof.cheapOnce formed).1, ⟨(k.withLinks _).1, (k.withLinks _).2⟩, b.withLinks _⟩
set_option maxHeartbeats 800000 in
theorem foundAt (turns queries bitChecks) : HoldsInEveryRun (I := turnsAt s.Tagged) ((s.stampedNode T made).service x) (Limits.withLinks ⟨fun m => s.Fits T x ⟨m.1, m.2.1⟩, turns, queries, bitChecks⟩) fun h view => (SearchesFind h →
    (s.stampedTroupe T made).Shows (s.plans.links s.papers.pair) s.someTagged (s.blank T) (fun _ => True) (2 ^ 26) x s.budget h view) ∧ KL.Keyed.Lies view :=
  let r := (steadyTagged T (formedOf formed)).1; let N := s.stampedNames made; let C := s.tagged T
  (Troupe.Steady.servesFound (C := C.named N) (V := fun _ => True) s.someTagged (s.blank T) (2 ^ 26) (r.1.named (C := C) N) (r.2.namedLink (C := C) N) x s.budget ⟨fun m => s.Fits T x ⟨m.1, m.2.1⟩, turns, queries, bitChecks⟩
    fun m l k => (congrFun₃ (Troupe.same_named (C := C) N).1 ..).mpr (met T x (formedOf formed) m l k)).both ((C.named N).lies ..).1
omit formed in
theorem linkedSealed (s : Site) (y T) (blank : (sealed s y).Secrets) (trees) (b : s.rooms.Seal) (m : (sealed s y).Tagged) : let C := ((sealed s y).tagged T).named (s.rooms.namesTagged b)
    (⟨C.firstAt m, (C.later ((sealed s y).plans.links (sealed s y).papers.pair) (sealed s y).someTagged blank (fun _ => True) trees).links m⟩ : LinkedProtocol _ _ _) = (s.rooms.modesUnder b).linked (s.rooms.named m) := by
  intro C
  have k {S S' : Spun p128} (e : S = S') {n z z' x x'} (v : z ≍ z') (u : x ≍ x') : Spun.named (Guarded.tagged (S.named z) n) x = Spun.named (Guarded.tagged (S'.named z') n) x' := by cases e; cases v; cases u; rfl
  let N : Names ((s.rooms.setup m.1).Places × Tag) := ⟨b.oneTime, b.safeguardOneTime, b.frame, b.safeguardFrame, (s.rooms.roomUnder b m.1).describe⟩
  have room : C.room m.1 = s.rooms.roomUnder b m.1 := k (Rooms.Proof.own (s.provider.taking T).toStaff m.1) (n := (y.batch m.1).length) (z := (s.rooms.setup m.1).names (y.at m.1)) (z' := (s.rooms.setup m.1).names (y.at m.1)) (x := N) (x' := N) .rfl .rfl
  have e := Guarded.batch_congr room (m := m.2) (m' := m.2) .rfl
  exact (show _ = Rooms.Proof.linkedBy C.S ((C.room m.1).strings.batch m.2) ((C.room m.1).spun.batch m.2) from rfl).trans (congrArg₂ (Rooms.Proof.linkedBy _) e.1 e.2)
set_option maxHeartbeats 800000 in
theorem servedAt {hash} {u : ServiceView (turnsAt s.Tagged)} {v : ServiceView (keyedTurns s.Places)} (made' : made = s.making.evaluate (endRule.on hash))
    (shows : (s.stampedTroupe T made).Shows (s.plans.links s.papers.pair) s.someTagged (s.blank T) (fun _ => True) (2 ^ 26) x s.budget (endRule.on hash) u) (lies : KL.Keyed.Lies u)
    (tags : ∀ y ∈ u.batches, ∀ m ∈ y.1, s.TagsAt made (endRule.on hash) m) (e : v.onRequests (s.tag x) = (s.stamping made).view (endRule.on hash) u) : s.OnceServed x hash v := by
  have within : u.ServedWithin s.budget := shows.choose_spec.2.2.1
  subst made'
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s
  · let P := s.provider.taking T; let S := P.toStaff; let b := s.rooms.stamped s.rooms.own (s.rooms.outer.make.evaluate (endRule.on hash)); let N := s.rooms.namesTagged b
    refine P.asRunBy (Opened := (S.tagged.best.named N).Opens S.someTagged x (endRule.on hash)) (fun _ _ o => Beside.Proof.opensOwn (Rooms.Proof.opens_under S b o)) (Eq.mpr (congrArg _ e) ?_)
    exact Outer.serves (Rooms.bridged formed _) within lies (Sealing.serves (T := S.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank N) (later := Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank N) (x := x)
      (Rooms.Keyed.Proof.linkedUnder b S _ _) (Rooms.Keyed.Proof.honestAll b formed.1 _) (fun _ => ⟨rfl, rfl, rfl⟩) tags shows)
  · let P := s.provider.taking T; let S := P.toStaff; let b := s.rooms.stamped y ((s.rooms.outerUnder y).make.evaluate (endRule.on hash)); let N := s.rooms.namesTagged b; let C := ((sealed s y).tagged T).named N
    refine P.asRunBy (Opened := C.Opens S.someTagged x (endRule.on hash)) (fun _ _ o => (Rooms.opens_stamped _ _ _ _ _ _).1 (Rooms.Proof.opens_under S b o)) (Eq.mpr (congrArg _ e) ?_)
    exact Outer.serves (Rooms.bridgedUnder formed _ y) within lies (Sealing.serves (T := C.dressedTypes) (X := s.rooms.sealingUnder b) (N := s.rooms.indexingUnder b) (named := s.rooms.named) (x := x)
      (linkedSealed s y T _ _ b) (Rooms.Keyed.Proof.honestAll b formed.1 _) (fun _ => ⟨rfl, rfl, rfl⟩) tags shows)
  let made := j.outer.make.evaluate (endRule.on hash); let C := (judge j P b r).stampedTroupe T made; let z := j.stamped made; let n := j.schedules.describe.length
  have k := Outer.serves (Judge.Proof.bridged formed _) within lies (Sealing.serves (T := C.dressedTypes) (X := j.kernel.sealingAt z n j.schedules.indexFrame) (N := j.kernel.indexingAt z n j.schedules.indexFrame ()) (named := judgeNamed)
    (relation := j.kernel.relation x.1) (right := (j.kernel.IsRight · x.1.1 x.2.1)) (slots := fun _ => j.schedules.slots) (fun _ => rfl) (Spun.honestAt _ _ formed.1 _ _ _) (fun _ => ⟨rfl, rfl, rfl⟩) tags shows)
  have same : plainKeyed v = ((judgeStamping j made).withLinks _).view (endRule.on hash) u := by
    rw [show v = _ from Eq.trans (by simp only [ServiceView.onRequests, tag, carrier, id, List.map_id']) e]
    simp only [plainKeyed, stamping, Recast.view, Recast.renamed, Recast.shown, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left ?_; rintro ⟨_ | _, _⟩ - <;> rfl
  erw [← same] at k
  obtain ⟨first, m, ⟨⟨r, a⟩, a'⟩, b, c, d⟩ := k; obtain ⟨r', a'⟩ := a' _ rfl
  exact ⟨first, m, ⟨⟨r, a.trans (evaluate_underRule ..).symm⟩, r', a'.trans (evaluate_underRule ..).symm⟩, b, (c · ()), Judge.Proof.onceBatches d⟩
end Seat
namespace Bench.Proof
variable {J : Bench} (tables : J.Tables) (x : J.Secrets) (made : J.Made)
theorem keptAt [Lifetime] (q k) : ∀ m l, (inner tables x).admits m l → (below tables x q).admits ((J.stamping made).mode k m) l
  | ⟨i, none⟩, l, y => (congrArg (Option.elim · (l = []) _) ((J.seat i).modeAt (made i) (k i) (J.seat i).first).choose_spec.2).mpr y
  | ⟨i, some m⟩, l, y => (congrArg (Option.elim · (l = []) _) ((J.seat i).modeAt (made i) (k i) m).choose_spec.1).mpr y
theorem framed : (fleet tables).Framed fun i : Fin J.n => (J.seat i).stampedNames (made i) := fun i c => (Seat.framedAt ..).trans ((congrArg (·.2.2.2) (J.alike i c).2.1).trans (Seat.framedAt ..).symm)
variable (room : J.HasRoom) (formed : J.FormedOnce)
include room
set_option maxHeartbeats 800000 in
theorem mastersAt (blank : J.Secrets) : ((stampedFleet tables made).sites blank).masters = J.draw := have k := Fleet.masters_named (F := fleet tables) (blank := blank) (ready tables room) (framed tables made) blank
  k.trans (masters tables room blank)
set_option maxHeartbeats 800000 in
theorem seatsAt : @Eq (Service (fleet tables).face) (stampedSeats tables x made) (((stampedFleet tables made).sites fun i : Fin J.n => (J.seat i).blank (tables i)).service x) := by
  rw [stampedSeats, ← mastersAt tables made room fun i : Fin J.n => (J.seat i).blank (tables i)]; rfl
theorem onceSmall [Lifetime] : (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (J.copies * J.copies * (J.n * 2 ^ 42) * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + (1 / 2 ^ 249 + (J.n * 2 ^ 42 : ℕ) * ((J.n * 2 ^ 42 : ℕ) * (1 / 2 ^ 256))) + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.onceError := by
  have a : ((J.copies * J.copies * (J.n * 2 ^ 42) * 2 ^ 54 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) = J.copies ^ 2 * J.n / 2 ^ 160 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast; ring
  have b : (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (1 / 2 ^ 249 + (J.n * 2 ^ 42 : ℕ) * ((J.n * 2 ^ 42 : ℕ) * (1 / 2 ^ 256))) + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.error := by
    grw [Nat.mul_le_mul_right (2 ^ 42) (few room)]; rw [error]; over_turns
  rw [a]; exact le_of_eq_of_le (by ring) (add_le_add b le_rfl)
include formed
omit room in
theorem addsAt : J.making.asExperimentStep.QueryBound (J.n * 2 ^ 42) ∧ ∀ made, (J.stamping made).Asks (J.n * 2 ^ 54) (5 * 2 ^ 47 + 4) :=
  ⟨DeterministicOracleAlgorithm.each_asks fun i => (Seat.cheapAt (fun _ => ⟨someTag, [], fun _ => [], default⟩) (formed i)).1, fun made => Recast.Asks.all (I := Ride.Linked Unit ℕ) fun i => (Seat.cheapAt (made i) (formed i)).2.1⟩
set_option maxHeartbeats 800000 in
theorem onceAsks : (onceUnruled tables x).AsksAtMost (2 ^ 72) (2 ^ 54 + 2 ^ 50) 0 := by
  have f i := (J.seat i).facts (tables i) (x i) (room.renews i).1
  have light i : ((J.seat i).tagged (tables i)).Light ((J.seat i).plans.links (J.seat i).papers.pair) ((J.seat i).blank (tables i)) (J.seat i).budget.links (2 ^ 53) := ⟨(f i).2.2.2.2, (f i).2.2.2.1.2, Seat.idleBlank _ (room.formed i)⟩
  have each made : (stampedSeats tables x made).AsksAtMost (J.n * 2 ^ 54) (2 ^ 54) 0 := by
    rw [seatsAt tables x made room]
    exact Fleet.asksNamed (F := fleet tables) (x := x) (blank := fun i : Fin J.n => (J.seat i).blank (tables i)) (a := 2 ^ 54) (ready tables room) (framed tables made) (fun i => (f i).2.2.1.some) light (by norm_num)
  have n := few room
  have asks := Recast.asks (I := J.taggedFace.also J.Made) (R := J.addingOnce) (Recast.Asks.behind (R := J.stamping) (same := J.stampingBack) (part := Beside.keyedPart) (kept := fun _ => id) (addsAt formed).2) (Service.AsksAtMost.after (I := J.taggedFace) (addsAt formed).1 each)
  exact Rooms.Proof.routed_asks (I := J.interfaceAsRun) (Guarded.asks_change asks _) (by omega) (by norm_num)
variable {tables x}
set_option maxHeartbeats 800000 in
theorem onceFound [Lifetime] (k : Tied tables x) : HoldsInEveryRun (onceUnruled tables x) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view := by
  let ids (y : Fin J.n → Commitment × List ProofFiles) := ∃ id : Fin J.masters → Commitment, ∀ i, (y i).1 = id (J.master i false) ∧ (y i).2.map (·.safeguardCommitment) = [id (J.master i true)]
  have all (made : J.Made) := Kits.holds_after (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.seat i).Tagged) (s := fun i => ((J.seat i).stampedNode (tables i) (made i)).service (x i)) (draw := J.draw) (Q := ids)
    (a := fun i drawn => Kits.outset ((J.seat i).stampedNode (tables i) (made i)) (x i) (((J.seat i).stampedTroupe (tables i) (made i)).written J.size (drawn ∘ J.master i)))
    (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.seat i).Tagged) fun i => Seat.foundAt (tables i) (x i) (made i) (formed i) Lifetime.turns (2 ^ 64) (2 ^ 64)) fun h μ d y m => by
      rw [← mastersAt tables made room fun i : Fin J.n => (J.seat i).blank (tables i)] at d
      exact Fleet.begins _ ((ready tables room).named (framed tables made)) (Fleet.Tied.named (F := fleet tables) (tied tables x k)) h μ d y m
  have added := Recast.holdsBehind (R := J.stamping) (same := J.stampingBack) (kept := fun _ => id) (first := J.making.asExperimentStep) (limits := below tables x (2 ^ 64)) (admits := (inner tables x).admits) (fun made => keptAt tables x made _) (fun _ => rfl)
    (G := fun made h m => ∀ y ∈ m.2, (J.seat m.1).TagsAt (made m.1) h y) (fun made h c p m => by simp only [stamping, Recast.all, DeterministicOracleAlgorithm.evaluate_each]; exact Seat.tagsAt _ _ _ _ _ _) all
  have := Routing.holds (I := J.interfaceAsRun) (route := route x) (admits := J.limits.admits) (back := fun m => ⟨m.1, (J.seat _).standsFor m.2⟩) (keeps tables x)
    (HoldsInEveryRun.onRequests (I := J.interfaceAsRun) (change := (scores x).tag) added fun _ _ => id)
  refine fun run h view seen finds hash e => (this run h view seen).imp_left ?_
  rintro ⟨made, m, u, ⟨⟨shows, id, one⟩, tags⟩, v⟩
  subst e
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m
  replace m := congrFun (m.trans (DeterministicOracleAlgorithm.evaluate_each ..))
  refine ⟨fun i => Seat.servedAt (tables i) (x i) (made i) (formed i) (m i) ((shows i).1 finds) (shows i).2 (fun y m => ?_) ((ServiceView.only_onRequests (I := keyedTurns Unit) (scores x).tag (asRun view) i).trans
    ((congrArg (ServiceView.only · i) v).trans (Recast.only_view (I := Ride.Linked Unit ℕ) (R := fun i => (J.seat i).stamping (made i)) (fun _ => Seat.partsAt ..) _ u i))), id, fun i => ?_⟩
  · obtain ⟨b, n, c⟩ := List.mem_filterMap.1 m
    split at c <;> cases c
    obtain ⟨⟨_, _⟩, _⟩ := b; cases ‹_ = i›; exact tags _ n
  · rw [show view.published = _ from congrArg (·.published) v]; exact ⟨(one i).1, (Seat.guardsAt ..).trans (one i).2⟩
variable {own : J.Tables} {standIn : J.Secrets} (quiet : ∀ i, (J.seat i).Quiet (standIn i)) (stands : Tied own standIn)
include quiet stands
omit formed in
attribute [local irreducible] After.Wide in
set_option maxHeartbeats 800000 in
theorem acrossAt [Lifetime] (k : Tied tables x) {q n} (fewer : q + n ≤ Lifetime.turns * 2 ^ 51) : After.Wide (I := (fleet own).face) n ((stampedFleet own made).sites standIn).simulatorFrom (stampedSeats tables x made)
    (leakOfAll fun i => leakWithLinks (((J.seat i).tagged (tables i)).tells (x i))) (below tables x q) (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (J.copies * J.copies * n * 2 ^ 54 : ℕ) * (1 / 2 ^ 256)) := by
  let C i := (J.seat i).tagged (tables i); let F := fleet own
  have f i := (J.seat i).facts (own i) (standIn i) (room.renews i).1
  rw [seatsAt tables x made room]
  exact Fleet.namedWide (F := F) (W := fun i => (C i).W) (t := fun i => (C i).tables) (v := fun i => (C i).verdict) (first := F.first) (ready own room) (ready tables room) fewer (framed own made) _ (tied tables x k) (tied own standIn stands)
    (fun | i, false => (le_max_left ..).trans (room.few.2 i) | i, true => (le_max_right ..).trans (room.few.2 i))
    (fun j => (congrArg (· + 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => (Seat.forms _ (own i) c).2.2.1)).trans_le ((room.tails j).trans_eq (congrArg Stamp.reach (Seat.forms _ (own _) _).1).symm))
    (fun i m l => ⟨Seat.met _ _ (room.formed i) m l, Seat.met _ _ (room.formed i) m [] (Seat.idle _ _ _ (quiet i) _)⟩)
    (fun i r c => show effort ((((J.seat i).troupe (own i)).room r).online c) ≤ _ from le_trans (by cases c <;> omega) ((f i).2.2.2.2 r)) (fun i => ⟨(f i).2.2.2.1.1, (room.renews i).2⟩)
    (fun i c => (Seat.forms _ (own i) c).2.2.2 (room.spares i c)) room.few.1
attribute [local irreducible] ZeroKnowledgeBy After.Wide in
set_option maxHeartbeats 800000 in
theorem onceHides [Lifetime] (k : Tied tables x) : ZeroKnowledgeBy (onceSimulator own standIn) (onceUnruled tables x) (leak x) J.limits
    (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (J.copies * J.copies * (J.n * 2 ^ 42) * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + (1 / 2 ^ 249 + (J.n * 2 ^ 42 : ℕ) * ((J.n * 2 ^ 42 : ℕ) * (1 / 2 ^ 256)))) := by
  let graded : Limits J.interface.Mode := { inner tables x with admits m l := (inner tables x).admits m (l.map ((scores x).tag m)) }
  have := Lifetime.least; have := few room
  have added := Recast.hidesBehind (R := J.stamping) (same := J.stampingBack) (part := Beside.keyedPart) (kept := fun _ => id) (limits := below tables x (2 ^ 64)) (admits := (inner tables x).admits) (fun made => keptAt tables x made _)
    (told := leakOfAll fun i => leakWithLinks (((J.seat i).troupe (tables i)).tells (x i))) (fun made k b => Seat.blindAt _ (tables b.mode.1) (x _) (made _) (k _) ⟨b.mode.2, b.members⟩) (addsAt formed).2
    (After.Wide.hides (addsAt formed).1 fun made => acrossAt made room quiet stands k (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + J.n * 2 ^ 54) (by omega))
  rw [leak_eq tables]
  exact Routing.hides (I := J.interfaceAsRun) (back := fun m => ⟨m.1, (J.seat _).standsFor m.2⟩) (limits := graded) (admits := J.limits.admits) (keeps tables x)
    (Grading.zeroKnowledge (I := J.interfaceAsRun) (scores x) (limits := inner tables x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
omit quiet stands room in
def goodOnce (own : J.Tables) (standIn : J.Secrets) : Later.Good (onceOpening own standIn) fun _ m c => (m, c.map (·.1), m.2.map fun _ => (c.map (·.2), List.range (c.map (·.2)).length)) :=
  have below : Later.Good (lateBelow own standIn) fun m _ c => m.2.map fun _ => (c, List.range c.length) := Later.Good.after fun made => Afterwards.fromTable_good (stampedFleet own made) standIn fun i : Fin J.n => Seat.few _ (own i)
  Afterwards.named_good (I := J.interfaceAsRun) (Later.Good.labelled (below.recast (R := J.addingOnce) (Once.Proof.blindBehind (R := J.stamping) fun made _ m => (Seat.cheapAt (made m.1) (formed m.1)).2.2 _ m.2)
    (join' := fun m _ c => m.2.map fun _ => (c, List.range c.length)) fun k ⟨i, m⟩ => by
      obtain _ | m := m
      exacts [funext₂ fun _ c => (congrArg (Option.map fun _ => (c, List.range c.length)) ((J.seat i).modeAt (k.1 i) (k.2 i) (J.seat i).first).choose_spec.2 :), funext₂ fun _ c => (congrArg (Option.map fun _ => (c, List.range c.length)) ((J.seat i).modeAt (k.1 i) (k.2 i) m).choose_spec.1 :)]))
end Bench.Proof
namespace Bench
variable {J : Bench} (room : J.HasRoom) (formed : J.FormedOnce) {own : J.Tables} {standIn x x' : J.Secrets} (quiet : ∀ i, (J.seat i).Quiet (standIn i)) (stands : Tied own standIn) [Lifetime]
include room formed quiet stands
/-- **4 and 5 for kits and judges in one view, under keys**, with fixed or drawn tables, by one simulator for all tables and secrets. -/
theorem onceServes :
    let Serves service error := HoldsInEveryRun service J.limits (OnceServed x) ∧ ZeroKnowledgeBy (onceSimulator own standIn) service (leak x) J.limits error
    (∀ tables, Tied tables x → Serves (onceService tables x) J.onceError) ∧
    ∀ count (tables : Fin (count + 1) → J.Tables) keys, (∀ c, Tied (tables c) x) → Serves (onceDrawn tables x keys) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨fun _ tied => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.onceFound room formed tied) (fun _ _ _ => id) run h view seen h rfl,
      ((Proof.onceHides room formed quiet stands tied).underRule endRule_rare).mono' (Proof.onceSmall room)⟩,
    fun _ _ keys tied => ⟨keyed_holds (I := J.interface) keys (fun _ _ _ => id) fun c => Proof.onceFound room formed (tied c), undrawn (keyed_hides (I := J.interface) keys
      (fun c => ⟨Proof.onceAsks _ x room formed, Proof.onceHides room formed quiet stands (tied c)⟩) (Proof.onceSmall room) (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 72) (b := 2 ^ 54 + 2 ^ 50) (by omega) (by omega)))⟩⟩
end Bench
end KL.Final
