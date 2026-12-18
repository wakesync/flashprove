-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsCourtLater.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 with bits for kits and judges on common masters, and 5 beside judges where clients show their files at any later time. After KL/FinalBitsLater. -/
import KL.FinalBitsHalls
import KL.FinalBitsLater
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference Bits.Proof Keyed.Proof Once.Proof
open Compiler.Joint (Who who)
namespace Bench
variable {J : Bench} (x : J.Secrets)
def bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (leak x)
/-- Each batch at the seat that ran, by its verifier and files. -/
def Accepted (hash : Hash) (view : ServiceView (J.interface.withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn (fun _ file => (J.seat file.1.1).takings (x _) hash (view.published file.1.1) file.1.2 file.2) (·.1) (·.2) view
variable (formed : J.FormedOnce) (own : J.Tables)
def opens : SealedInTurns (onceSimulator own x) (·.2.2) :=
  (((Bits.Sealed.after (I := J.taggedFace) fun made table => have few := fleetSlots (stampedFleet own made) x fun (i : Fin J.n) room => (((Seat.steady (J.seat i) (own i)).1.1.one.small.2 room).1.1.2 :)
    ((Bits.sites _ few).sealedFrom (Bits.sites_start _ few) table).kept).recast (R := J.addingOnce)
      (leaves (blindBehind (R := J.stamping) fun made _ m => (Seat.cheapAt (made m.1) (formed m.1)).2.2 _ m.2) (fun k m => Seat.spare _ _ (k.2 m.1) m.2) partKept)).graded _).routed
/-- **The simulators**: that of the service below, which opens a slot when it is told its bits; and the one that makes a client's file when it is shown. -/
def bitsSimulator := (opens x formed own).simulator
def showing := (onceOpening own x).bitsSimulator seatInTurn (opens x formed own).opens (2 ^ 24)
end Bench
def Court.showing {J : Court} (formed : J.FormedOnce) (standIn : J.ring.circle.Secrets) := (J.onceOpening standIn).bitsSimulator seatInTurn (opens formed standIn).opens (2 ^ 24)

/-! ## Proofs -/
namespace Bits.Proof
theorem fineBench {J : Bench} (x : J.Secrets) (b) : ∀ told ∈ (Bench.leak x b).support, Bits.InOrder told.1.2.2 :=
  have each : ∀ (s : Seat) x b, ∀ told ∈ (s.leak x b).support, Bits.InOrder told.1.2.2 := fun
    | .kit _, _, b | .sealed .., _, b => fineRooms b | .judge .., _, b => fineJudge (f := fun _ => (b.mode, b.corrupted.map fun _ => none))
  fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ each _ _ _ y m
theorem takenBench {J : Bench} {x : J.Secrets} (hash below view) (k : Bench.OnceServed x hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : Bench.Accepted x hash view := by
  have one : ∀ (s : Seat) x v, s.OnceServed x hash v → Openable fileInTurn (s.takings x hash (v.commitment, v.published)) (·.1) (·.2) v := fun
    | .kit _, _, _, k | .sealed .., _, _, k => taking (asRunBy k)
    | .judge .., _, _, k => fun t _ f l e => taking (Judge.Proof.openableLinked k) t _ f l ((List.getElem?_map ..).trans (congrArg _ e))
  rw [Bench.Accepted, (Prod.mk.inj shows.1).2]
  exact Openable.accepted Openable.seatsInTurn (Openable.asRun (v := below) (each (v := asRun below) fun i => one _ _ _ (k.1.1 i))) shows
theorem fitsBench {J : Bench} (formed : J.FormedOnce) (own standIn) : Fits (Bench.Proof.goodOnce formed own standIn).Ahead (Bench.opens standIn formed own).opens := by
  unfold Bench.Proof.goodOnce Afterwards.named_good Afterwards.fromTable_good Afterwards.fleet Bench.opens Bits.Sealed.routed Bits.Sealed.graded
  dsimp only [Good.via, Good.labelled, Bits.Sealed.via]
  refine .recast (.after fun _ _ => .kept ?_)
  dsimp only [Good.begun]
  exact .sealed (.sites _)
open Court Court.Keyed Court.Once
variable {J : Court} (standIn : J.ring.circle.Secrets)
theorem fitsMember (t) : ∀ w, ∃ g : Later.Good (innerAt t standIn w) (taggedPasses J w), Later.Apart g ∧
    Fits g.Ahead (tabled (Bits.member Entry.Judge.Pairs (Ring.laidAt (t ∘ .inl) standIn _) (nodes := nodeAt t) (fun j _ => (J.provider j).fewSlots) w).opens)
  | .first => ⟨.begun (Ring.Once.goodAt _ standIn _), fun l σ τ r => ⟨r.1.2.2, fun _ => ⟨⟨r.1.1, r.1.2.1, rfl⟩, r.2⟩,
      fun y n => congrArg (List.findSome? · _) (funext fun e => (r.2.2 e).1.at' (List.forall_mem_map.2 fun m a b => n m a (Later.only_in b)))⟩, fitsAt _ standIn _⟩
  | .board => ⟨.begun Later.board_good, fun _ _ _ r => by cases r; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ _ _ => .none⟩
  | .other j => ⟨.begun (Later.program_good _ (Afterwards.both (nodeAt t j) fun r m =>
      have k := Afterwards.spun ((J.judge j).kernelAt fun g => t (.inr (j, g))) (J.provider j).planned (((J.provider j).tables.named _).tagged _) ((), someTag) (J.provider j).trees (le_max_left ..); ⟨k r m, fun _ => k _ m⟩)),
      fun _ _ _ r => ⟨r.1, fun _ => ⟨rfl, r.2⟩, fun _ => r.2.1.at'⟩, .begun (Fits.program (nodeAt t j) (small := fun _ => (J.provider j).fewSlots))⟩
set_option maxHeartbeats 1000000 in
theorem fitsCourt (formed : J.FormedOnce) : ∃ g : Later.Good (J.onceOpening standIn) fun _ m c => (m, c.map (·.1), Afterwards.passes J (who m.1) m.2 () (c.map (·.2))), Fits g.Ahead (opens formed standIn).opens := by
  choose each apart fits using fitsMember standIn
  let g t : Later.Good (wholeAt t standIn) fun m => taggedPasses J (who m.1) m.2 := .begun (.all (fun i => each t (who i)) fun i => apart t (who i))
  have same : ∀ made w k m, taggedPasses J w ((stampingAt made w).mode k m) = Afterwards.passes J w m := fun
    | _, .first, _, ⟨_, none⟩ | _, .first, _, ⟨_, some _⟩ | _, .board, _, _ | _, .other _, _, none | _, .other _, _, some _ => rfl
  refine ⟨Afterwards.named_good (I := J.onceInterfaceAsRun) ((Later.Good.ahead (I := J.taggedFace) (join := fun m => taggedPasses J (who m.1) m.2) fun _ => (g _).kept).recast (R := J.addingOnce) (blindBehind (R := stamping) (Court.Once.blind formed))
    (join' := fun m => Afterwards.passes J (who m.1) m.2) fun k m => same k.1 _ (k.2.1 _) m.2).labelled, ?_⟩
  unfold Afterwards.named_good Court.opens Bits.Sealed.routed Bits.Sealed.graded Bits.Laid.sealed
  dsimp only [Good.via, Good.labelled, Bits.Sealed.via]
  refine .recast (.ahead fun _ => .kept ?_)
  exact .sealed (.begun (Fits.all (I := J.face) fun i => fits _ (who i)))
end Bits.Proof

/-! ## The statements -/
namespace Bench
variable {J : Bench} (room : J.HasRoom) (formed : J.FormedOnce) {own : J.Tables} {standIn x x' : J.Secrets} (quiet : ∀ i, (J.seat i).Quiet (standIn i)) (stands : Tied own standIn) [Lifetime]
include room quiet stands
/-- **4 and 5 with bits for kits and judges in one view**, with fixed or drawn tables, by one simulator for all tables and secrets; also where clients show their files later. -/
theorem servesWithBits :
    let there (batch : VerifiableInference.Batch J.interface.Mode) : VerifiableInference.Batch (Option (J.seat batch.mode.1).Places) := ⟨batch.mode.2, batch.members⟩
    let Serves (service : Service J.interface) error := ServesWithBits () openingAt seatInTurn service J.limits (OnceServed x) (Accepted x) (bitsSimulator standIn formed own) (bitsLeak x) (error + Lifetime.turns / 2 ^ 166) ∧
      ZeroKnowledgeLaterWithBits (showing standIn formed own) (Service.handsBitsInTurns service) (fun batch => ⟨_, (J.seat _).picked (x _) (there batch)⟩) (fun batch => bitsInTurn ((J.seat _).verdictsIn (x _) (there batch)))
        (fun batch => (J.seat _).ownIn (x _) (there batch)) (·.2) J.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ tables, Tied tables x → Serves (onceService tables x) J.onceError) ∧
    ∀ count (tables : Fin (count + 1) → J.Tables) keys, (∀ c, Tied (tables c) x) → Serves (onceDrawn tables x keys) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  intro there Serves
  have told (b : VerifiableInference.Batch J.interface.Mode) (a : J.limits.admits b.mode (b.members.map Prod.fst)) := ((J.seat b.mode.1).told (x _) ⟨b.mode.2, b.members⟩ a).imp_right fun e =>
    Eq.trans (a := leak x (Later.everyone b)) (congrArg (PMF.map _) e) (PMF.pure_map ..)
  have k := onceServes (x := x) room formed quiet stands
  have both {s e} (u : HoldsInEveryRun s J.limits (OnceServed x) ∧ ZeroKnowledgeBy (onceSimulator own standIn) s (leak x) J.limits e) : Serves s e :=
    ⟨Bits.Proof.serves _ (fineBench x) takenBench u turns, Bits.Proof.later _ _ (fitsBench formed own standIn) (none, false) rfl (fun _ m => rangedIn _ m.2) u.2 told turnsLater⟩
  exact ⟨fun tables tied => both (k.1 tables tied), fun n tables keys tied => both (k.2 n tables keys tied)⟩
include formed in
/-- **They look alike** at equal leaks. -/
theorem lookAlikeWithBits {tables tables'} (tied : Tied tables x) (tied' : Tied tables' x') : let error := J.onceError + Lifetime.turns / 2 ^ 166
    AlikeWithBits (Service.handsBitsInTurns (onceService tables x)) (Service.handsBitsInTurns (onceService tables' x')) (bitsLeak x) (bitsLeak x') J.limits (error + error) :=
  alikeOf ((servesWithBits room formed quiet stands).1 _ tied).1.2 ((servesWithBits room formed quiet stands).1 _ tied').1.2
end Bench
/-- **5 with bits beside judges, shown later.** -/
theorem Court.zeroKnowledgeLaterWithBits {J : Court} [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).Secrets} :
    let there (batch : VerifiableInference.Batch J.interface.Mode) : VerifiableInference.Batch ((J.runBy other).Turn (who batch.mode.1)) := ⟨batch.mode.2, batch.members⟩
    let Hides (service : Service J.onceInterface) error := ZeroKnowledgeLaterWithBits (showing formed standIn) (Service.handsBitsInTurns service) (fun batch => ⟨batch.mode.1, (pickedAt x _ (there batch) :)⟩)
      (fun batch => bitsInTurn (verdictsAt x _ (there batch))) (fun batch => ownAt x _ (there batch)) (·.2) J.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ rules : Rules x, Hides rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Hides (onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  intro there Hides
  have told (b : VerifiableInference.Batch J.interface.Mode) (a : J.limits.admits b.mode (b.members.map Prod.fst)) := (Afterwards.toldCourt x _ ⟨b.mode.2, b.members⟩ a).imp_right fun e => Eq.trans (a := leak x (Later.everyone b)) (congrArg (PMF.map _) e) (PMF.pure_map ..)
  rw [← show Afterwards.passes J = Afterwards.passes (J.runBy other) from funext fun w => by cases w <;> rfl] at told
  obtain ⟨g, fits⟩ := fitsCourt standIn formed
  have numbered : ∀ w m (l : List (Option ℕ × Bool)), let now := Afterwards.passes J w m () (l.map (·.2)); Bits.InOrder now ∧ ∀ s ∈ servedSlots now, ∃ d ∈ l[s]?, d.2 := fun
    | .first, m => rangedIn _ m.2 | .board, _ => fun _ => ⟨nofun, nofun⟩ | .other _, m => rangedIn _ m
  have k := onceRulesServe (x := x) formed room quiet stands
  have one {s e} (u : ZeroKnowledgeBy (J.onceSimulator standIn) s (leak x :) J.limits e) : Hides s e := Bits.Proof.later g _ fits (none, false) rfl (fun _ m => numbered _ m.2) u told turnsLater
  exact ⟨fun rules => one (k.1 rules).2.1, fun n rules keys => one (k.2 n rules keys).2.1⟩
end KL.Final
