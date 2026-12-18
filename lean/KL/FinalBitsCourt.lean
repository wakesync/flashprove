-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsCourt.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 with bits for kits under roots, with judges beside them, in one view. After KL/FinalBits. -/
import KL.FinalBitsJudge
import KL.BitsCourt
import KL.FinalOnceCourt
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof Keyed.Proof Once.Proof
open Compiler.Joint (Who who)
/-- What a batch's verifier takes: a request with its file and opening, and an asked slot. -/
abbrev Takings : Type := (ClientRequest → (client : Bytes) → SlotOpening → Prop) × (ℕ → Option Bytes → Prop)
section
variable (hash : Hash) (files : Commitment × List ProofFiles)
def Rooms.Provider.takings {kinds} {rooms : Rooms kinds} (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights) {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} (Y : Outer modes)
    (mode : Option rooms.Places) (file : (keyedTurns Unit).BatchFile) : Option Takings := (batchIn mode file).map fun batch => (provider.TakenBy safeguard weights Y hash files.1 files.2 batch, Rooms.SlotTakenBy Y hash files.1 files.2 batch)
def Judge.takings {judge : Judge} (safeguard : judge.Safeguard) (weights : judge.Weights) (mode : Option Unit) (file : (keyedTurns Unit).BatchFile) : Option Takings :=
  (batchIn mode file).map fun batch => (Judge.Takes safeguard weights hash files.1 files.2 batch, judge.TakesSlot hash files.1 files.2 batch)
end
namespace Court
variable {J : Court} (x : J.Secrets)
def bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (leak x)
def takingsAt (hash : Hash) (own : Commitment × J.face.Published) : ∀ w, J.Turn w → (keyedTurns Unit).BatchFile → Option Takings
  | .first, mode => (J.ring.site mode.1).provider.takings hash ((own.2.elim id default).1 mode.1) (x.kits.own _).2 (x.kits.own _).1 (J.ring.site _).rooms.outer mode.2
  | .board, _ => fun _ => none
  | .other j, mode => Judge.takings hash (own.1, own.2.elim default id) (x.judge j).2 (x.judge j).1 mode
/-- Each batch at the kit and room or the judge that ran, by its verifier and files. -/
def Accepted (hash : Hash) (view : ServiceView (J.onceInterface.withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn (fun _ file => takingsAt x hash (view.published.1.1 file.1.1) _ file.1.2 file.2) (·.1) (·.2) view
theorem spare (made : J.Made) : ∀ w, Spare (stampingAt made w)
  | .first => Ring.spare _ | .board => fun _ _ _ _ => rfl | .other _ => (spareStamped _ _ _ _).withLinks _
def opens (formed : J.FormedOnce) (standIn : J.ring.circle.Secrets) : SealedInTurns (J.onceSimulator standIn) (·.2.2) :=
  (((Sealed.ahead (I := J.taggedFace) fun _ => ((court _ (Ring.laidAt _ standIn _) _ (nodes := nodeAt _) fun j _ => (J.provider j).fewSlots).sealed (court_starts _ _ _ _ (Ring.laidAt_starts ..))).kept).recast (R := J.addingOnce)
    (leaves (blindBehind (R := stamping) (Once.blind formed)) (fun k m => spare k.1 _ (k.2.1 m.1) m.2) partKept)).graded _).routed
/-- **The simulator**: that of the service below, which opens a slot of a kit or a judge when it is told its bits. -/
def bitsSimulator (formed : J.FormedOnce) (standIn : J.ring.circle.Secrets) := (opens formed standIn).simulator
end Court

/-! ## Proofs -/
namespace Bits.Proof
variable {M P F K Z : Type} {file : K → Option (ℕ × Bytes)}
theorem taking {pick : M → F → Option Z} {T S} {v : ServiceView (proving M P F K)} (k : Openable file pick T S v) : Openable (Z := Takings) file (fun m f => (pick m f).map fun z => (T z, S z)) (·.1) (·.2) v := by
  rintro turn m f l e _ z; obtain ⟨b, u, rfl⟩ := Option.map_eq_some_iff.1 z; exact k turn m f l e b u
theorem each {n} {M : Fin n → Type} {pick : ∀ i, M i → F → Option Z} {T S} {v : ServiceView ((proving Unit P F K).all M)} (k : ∀ i, Openable (P := P) file (pick i) T S (v.only i)) :
    Openable (M := Σ i, M i) file (fun m => pick m.1 m.2) T S v := fun _ ⟨i, m⟩ f l e b z all p => let ⟨j, u, w⟩ := Openable.only_at e; k i j m f l u b z all (w _ _ p)
theorem fineJudge {judge : Judge} {s : judge.Safeguard} {w b} {X : Type} {f : _ → X × List (Option ℕ)} : ∀ told ∈ ((leakWithLinks (Judge.Provider.leakWithBits s w) b).map fun told => (((f told).1, (f told).2, told.1), told.2)).support, InOrder told.1.2.2 :=
  fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ Judge.Proof.fineLinked _ _ _ y m
end Bits.Proof
namespace Court
variable {J : Court}
theorem fine (x : J.Secrets) (b) : ∀ told ∈ (leak x b).support, InOrder told.1.2.2 :=
  have each : ∀ w b, ∀ told ∈ (leakAt x w b).support, InOrder told.1.2.2 := fun
    | .first, b => fineRing x.kits b | .board, _ => fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun | .other _, b => fineJudge (f := fun _ => (b.mode, b.corrupted.map fun _ => none))
  fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ each _ _ y m
theorem taken {x : J.Secrets} (hash below view) (k : OnceServed x hash below) (shows : Compiler.Bits.Shows () Compiler.openingAt seatInTurn below view) : Accepted x hash view := by
  have one {stamps} : ∀ w v, OnceServedAt x hash stamps w v → Openable fileInTurn (takingsAt x hash (v.commitment, v.published) w) (·.1) (·.2) v := fun
    | .first, _, ⟨own, rfl, k⟩ => each (v := own.without) fun i => Bits.Proof.taking (asRunBy (k.1.1 i))
    | .board, _, _ => fun _ _ _ _ _ => nofun
    | .other _, _, ⟨_, rfl, k⟩ => Bits.Proof.taking (Judge.Proof.openableLinked k)
  rw [Accepted, (Prod.mk.inj shows.1).2]
  exact Openable.accepted Openable.seatsInTurn (Openable.asRun (v := below) (each (v := ServiceView.without (I := J.keyedFace.all fun i => J.Turn (who i)) { KL.asRun below with published := below.published.1 }) fun i => one _ _ (k.1 i))) shows
variable [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other other' : J.Other} {x : (J.runBy other).Secrets} {x' : (J.runBy other').Secrets}
include room quiet stands
/-- **4 and 5 with bits beside judges**, with rules of one's own, fixed or drawn, by one simulator for all providers on these plans. -/
theorem rulesServeWithBits :
    let Serves service error := ServesWithBits (I := J.onceInterface) () Compiler.openingAt seatInTurn service J.limits (OnceServed x :) (Accepted x :) (bitsSimulator formed standIn) (bitsLeak x :) (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Rules x, Serves rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := onceRulesServe (x := x) formed room quiet stands
  ⟨fun rules => serves _ (fine x) (taken (x := x)) ((k.1 rules).imp_right And.left) turns, fun n rules keys => serves _ (fine x) (taken (x := x)) ((k.2 n rules keys).imp_right And.left) turns⟩
include formed in
/-- Any two of them look alike at equal leaks. -/
theorem rulesLookAlikeWithBits (rules : Rules x) (rules' : Rules x') : let error := J.error + Lifetime.turns / 2 ^ 166
    AlikeWithBits (I := J.onceInterface.withBits SlotOpening) rules.onceService.handsBitsInTurns rules'.onceService.handsBitsInTurns (bitsLeak x :) (bitsLeak x' :) J.limits (error + error) :=
  alikeOf ((rulesServeWithBits formed room quiet stands).1 rules).2 ((rulesServeWithBits formed room quiet stands).1 rules').2
end Court
end KL.Final
