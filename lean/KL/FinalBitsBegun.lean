-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsBegun.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for the provider that hands out bits, for kits that are begun at any turn and for further seals and ties. -/
import KL.FinalBitsHeld
import KL.FinalOnceBegun
import KL.FinalRingOnceBegun
import KL.FinalAgainLater
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof Keyed.Proof Once.Proof
/-- **The leak**: to begin tells nothing but that it happens. -/
abbrev bitsLeakBegun {M N ι : Type} (leak : VerifiableInference.Batch M → PMF ((N × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))) := bitsLeak (slotsIf (servedSlots ·.2.2)) (bitsIf bitsInTurn) (leakBegun (ι := ι) leak)
namespace Beside
variable {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets}
def bitsSimulatorBegun := (Sealed.kept (I := J.keyedInterfaceBegun) (Sealed.begun (I := keyedFace) (standIn.opens formed))).simulator
include room in
/-- **Kits begun at any turn**, as onceServeBegun. The first files under which requests are accepted are those that were shown. -/
theorem servesBegunWithBits [Lifetime] :
    let Serves service error := ServesWithBits (I := J.keyedInterfaceBegun) () Compiler.openingAt seatInTurn service (J.limits.begun _) (fun hash => Begun (I := keyedFace) (OnceServed (J := J.runBy others) x hash))
      (fun hash => Begun (I := keyedFace.withBits SlotOpening) (Accepted (J := J.runBy others) x hash)) (bitsSimulatorBegun formed standIn) (bitsLeakBegun (leak (J := J.runBy others) x)) (error + Lifetime.turns / 2 ^ 166)
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Serves routines.onceServiceBegun J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruledBegun) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := onceServeBegun (others := others) (x := x) formed room standIn
  have taken hash below view a (b : Bits.Shows (I := J.keyedInterfaceBegun) () Compiler.openingAt seatInTurn below view) := Bits.Shows.begun (I := keyedFace) b a (takenKits (J := J.runBy others) (x := x) hash)
  ⟨fun routines fit => serves _ (fineBegun (I := J.keyedInterface) (by exact fineKits (J := J.runBy others) x)) taken (k.1 routines fit) turns, fun n routines fit keys => serves _ (fineBegun (I := J.keyedInterface) (by exact fineKits (J := J.runBy others) x)) taken (k.2 n routines fit keys) turns⟩
end Beside
namespace Ring
variable {J : Ring} (formed : J.FormedOnce) (standIn : J.circle.Secrets) {other other' : J.Other} (x : (J.runBy other).circle.Secrets) {x' : (J.runBy other').circle.Secrets}
def bitsSimulatorBegun := (Sealed.kept (I := J.onceInterfaceBegun) (Sealed.coming (I := J.onceInterface) (opensOnce formed standIn) onceShows)).simulator
def ServesBegunWithBits [Lifetime] (service : Service J.onceInterfaceBegun) (error : ℝ≥0∞) : Prop :=
  ServesWithBits () Compiler.openingAt seatInTurn service J.limitsBegun (OnceServedBegun x :) (fun hash => Came (I := J.onceInterface.withBits SlotOpening) onceShows (Accepted x hash :)) (bitsSimulatorBegun formed standIn) (bitsLeakBegun (Circle.leak x :)) (error + Lifetime.turns / 2 ^ 166)
variable {standIn x} [Lifetime]
theorem OnceServesBegun.withBits {service error} (k : OnceServesBegun standIn x service error) : ServesBegunWithBits formed standIn x service error :=
  serves _ (fineBegun (fineRing x)) (fun hash _ _ a b => Bits.Shows.came (I := J.onceInterface) b a (takenRing (x := x) hash)) ⟨k.1, k.2.1⟩ turns
variable (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
include room quiet stands
/-- **Under roots, where kits, roots and twins are made at any turn**, as rulesServeOnceBegun but for files that are shown later. -/
theorem rulesServeBegunWithBits : (∀ rules : Rules x, ServesBegunWithBits formed standIn x rules.onceServiceBegun J.error) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, ServesBegunWithBits formed standIn x (onceDrawnBegunBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := rulesServeOnceBegun (x := x) formed room quiet stands
  ⟨fun rules => (k.1 rules).withBits formed, fun n rules keys => (k.2 n rules keys).withBits formed⟩
include formed in
theorem rulesLookAlikeBegunWithBits (rules : Rules x) (rules' : Rules x') : let error := J.error + Lifetime.turns / 2 ^ 166
    AlikeWithBits (I := J.onceInterfaceBegun.withBits SlotOpening) (Service.handsBitsInTurns rules.onceServiceBegun) (Service.handsBitsInTurns rules'.onceServiceBegun) (bitsLeakBegun (Circle.leak x :)) (bitsLeakBegun (Circle.leak x' :)) J.limitsBegun (error + error) :=
  alikeOf ((rulesServeBegunWithBits formed room quiet stands).1 rules).2 ((rulesServeBegunWithBits formed room quiet stands).1 rules').2
end Ring
/-- **Behind the programs' yeses**, as Group.servesBegunBesideRootsOnce. -/
theorem Group.servesBegunBesideRootsWithBits [Lifetime] {G : Group} (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets),
      let Serves := Ring.ServesBegunWithBits (J := J.taking tables) formed standIn (other := ⟨other.provider, other.tables, other.rule⟩) x
      (∀ rules : Ring.Rules x, Serves rules.onceServiceBegun J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Serves (Ring.onceDrawnBegunBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) :=
  let ⟨staff, alike, tie, same, is, a, b⟩ := Group.servesBegunBesideRootsOnce yes formed
  ⟨staff, alike, tie, same, is, a, fun some => let ⟨T, y, k⟩ := b some; ⟨T, y, fun other x => ⟨fun rules => ((k other x).1 rules).withBits _, fun n rules keys => ((k other x).2 n rules keys).withBits _⟩⟩⟩

/-! ## Further seals and ties -/
namespace Ring.Again
variable {J : Ring} (G : J.Again) (formed : J.FormedOnce) (x : J.circle.Secrets)
def opens : SealedInTurns (G.simulator x) (·.2.2) := have few t := fleetSlots (G.fleet t) x.own fun i : Fin J.n => (J.staff i).fewSlots
  ((Sealed.recast (Sealed.ahead (I := G.taggedFace) fun _ => Sealed.kept (I := G.taggedFace) ((joint _ (few _) _ _).sealed (joint_start ..))) (R := G.adding)
    (leaves (blindBehind (R := G.stamping) fun made k => Once.blind formed made k.1) (fun k => by exact spare k.1 k.2.1) partKept)).graded _).routed
def Accepted (hash : Hash) (view : ServiceView (G.interface.withBits SlotOpening)) : Prop := Ring.Accepted x hash { view with published := (view.published.1.1, view.published.2) }
omit G formed x in
def retied {R Tail X : Type} [Fintype Tail] [Nonempty Tail] {S : Kits.Sites R Tail} {most} (small : ∀ e m, ((S.life e).Q m).slots ≤ most) (n) (more : _ → RandomizedOracleAlgorithm (X × _)) :
    Sealed (Compiler.Joint.laterTies S n more).simulator () Compiler.openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  (((Bits.copies S small _).before (jointLogs S) fun s m no e => by rw [turnsNone S s m no e]; rfl).before (w := Compiler.Joint.retierOf S n X) ⟨(·.2.2.map (·.isNone)), fun _ => rfl, fun | _, .inl _ | _, .inr _ => List.map_append⟩ (by rintro _ (_ | _) _ ⟨⟩; rfl)).sealed
    (Laid.before_starts _ _ _ (fun _ => rfl) (Laid.before_starts _ _ _ (fun _ => rfl) (copies_start S small (always_then _ fun _ => always_then _ fun _ => by exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩))))
omit G x in
include formed in
theorem leavesLater (made : J.Made) : Blind (stampingLater made) ∧ Spare (stampingLater made) := by
  refine ⟨fun k m f => ?_, fun k m f => ?_⟩ <;> simp only [stampingLater] <;> split
  exacts [Once.blind formed made .., blind_then (pastesOnce (formed.1 _) ..), trivial, spare made .., always_after (fun _ => by exact fun _ => rfl) _, fun _ => rfl]
def laterAt (t : J.Tags) : SealedInTurns (M := (laterFace J).Mode) (P := (laterFace J).Published) (((fleetAt t).onTrees G.tree).laterProgram G.tries x.own (ownFiles t x)).simulator id :=
  retied (S := ((fleetAt t).onTrees G.tree).sites x.own) (fleetSlots (G.fleet t) x.own fun i : Fin J.n => (J.staff i).fewSlots) G.tries _
def opensLater : SealedInTurns (G.simulatorLater x) (·.2.2) :=
  ((Sealed.recast (Sealed.ahead (I := laterFace J) fun _ => Sealed.kept (I := laterFace J) (G.laterAt x _)) (R := addingLater J)
    (leaves (blindBehind (R := stampingLater) fun made => (leavesLater formed made).1) (fun k => by exact (leavesLater formed k.1).2 k.2) partKept)).graded _).routed
omit G in
/-- As Ring.Accepted, without the turns that tie again. -/
def AcceptedLater (hash : Hash) (view : ServiceView ((laterInterface J).withBits SlotOpening)) : Prop := let files := view.published.1.1
  VerifiableInference.Accepted (Z := Σ i, (J.site i).rooms.Places × (keyedBatches Unit).BatchFile) fileInTurn (fun ran file => (batchIn ran.2 file).map (⟨ran.1, ·⟩))
    (fun batch => (J.site _).provider.TakenBy (x.own _).2 (x.own _).1 (J.site _).rooms.outer hash (files batch.1).1 (files batch.1).2 batch.2) (fun batch => Rooms.SlotTakenBy (J.site _).rooms.outer hash (files batch.1).1 (files batch.1).2 batch.2)
    (ServiceView.untied (I := J.onceInterfaceAsRun.withBits SlotOpening) (KL.asRun (I := (laterAsRun J).withBits SlotOpening) view))
omit formed
theorem taken (hash below view) (k : G.Served x hash below) (shows : Bits.Shows () Compiler.openingAt seatInTurn below view) : G.Accepted x hash view := takenRing hash _ _ k ⟨congrArg (fun z => (z.1, z.2.1.1, z.2.2)) shows.1, shows.2⟩
omit G
theorem takenLater (hash below view) (k : ServedLater x hash below) (shows : Bits.Shows () Compiler.openingAt seatInTurn below view) : AcceptedLater x hash view := by
  rw [AcceptedLater, (Prod.mk.inj shows.1).2]
  exact Openable.accepted Openable.seatsInTurn (Openable.all (v := ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.site i).rooms.Places) { (KL.asRun below).untied with published := below.published.1 }) fun i => asRunBy (k.1.1.1 i))
    (Bits.Shows.untied (I := J.onceInterfaceAsRun) (Bits.Shows.asRun (I := laterAsRun J) shows))
theorem fineLater : ∀ b, ∀ told ∈ (leakLater x b).support, InOrder told.1.2.2
  | ⟨.inl _, _⟩, _, m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ fineRing x _ y m
  | ⟨.inr _, _⟩, _, m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun
variable {G : J.Again} (formed : J.FormedOnce) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) {other other' : J.Other} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets} [Lifetime]
include quiet stands
/-- **Further seals and ties at the start**, as serves, lookAlike and withheld. -/
theorem servesWithBits (room : G.HasRoom) :
    let Serves service error := ServesWithBits (I := G.interface) () Compiler.openingAt seatInTurn service J.circle.limits ((G.runBy other).Served x :) ((G.runBy other).Accepted x :) (G.opens formed standIn).simulator (Ring.bitsLeak x :) (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Rules x, G.Tied rules.held → Serves ((G.runBy other).service rules) G.error) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, (∀ c, G.Tied (rules c).held) → Serves ((G.runBy other).drawnBy rules keys :) (G.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := Again.serves (x := x) formed room quiet stands
  ⟨fun rules g => Bits.Proof.serves _ (fineRing x) ((G.runBy other).taken x) (k.1 rules g) turns, fun n rules keys g => Bits.Proof.serves _ (fineRing x) ((G.runBy other).taken x) (k.2 n rules keys g) turns⟩
include formed in
theorem lookAlikeWithBits (room : G.HasRoom) (rules : Rules x) (rules' : Rules x') (tied : G.Tied rules.held ∧ G.Tied rules'.held) : let error := G.error + Lifetime.turns / 2 ^ 166
    AlikeWithBits (I := G.interface.withBits SlotOpening) (Service.handsBitsInTurns ((G.runBy other).service rules)) (Service.handsBitsInTurns ((G.runBy other').service rules')) (Ring.bitsLeak x :) (Ring.bitsLeak x' :) J.circle.limits (error + error) :=
  alikeOf ((servesWithBits formed quiet stands room).1 rules tied.1).2 ((servesWithBits formed quiet stands room).1 rules' tied.2).2
theorem withheldWithBits (room : G.HasRoom) {count} (rules : Fin (count + 1) → Rules x) (tied : ∀ c, G.Tied (rules c).held) :
    WithheldWithBits (I := G.interface) (servedSlots ·.2.2) bitsInTurn (G.opens formed standIn) J.circle.limits ((G.runBy other).Served x :) ((G.runBy other).Accepted x :) (Circle.leak x :) (fun c => (G.runBy other).unruled (rules c)) G.error :=
  Bits.Proof.held _ (fineRing x) ((G.runBy other).taken x) (Again.withheld formed room quiet stands rules tied)
/-- **Further ties at any turn**, as servesLater. -/
theorem servesLaterWithBits (room : G.RoomLater) :
    let Serves service error := ServesWithBits (I := laterInterface J) () Compiler.openingAt seatInTurn service (J.circle.limits.retied _) (ServedLater x :) (AcceptedLater x :) (G.opensLater formed standIn).simulator
      (VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (leakLater x :)) (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Rules x, G.Tied rules.held → Serves (((G.runBy other).unruledLater rules).underRule endRule) G.errorLater) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, (∀ c, G.Tied (rules c).held) → Serves ((G.runBy other).drawnLater rules keys :) (G.errorLater + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := servesLater (x := x) formed room quiet stands
  ⟨fun rules g => Bits.Proof.serves _ (fineLater x) (takenLater x) (k.1 rules g) turns, fun n rules keys g => Bits.Proof.serves _ (fineLater x) (takenLater x) (k.2 n rules keys g) turns⟩
end Ring.Again
end KL.Final
