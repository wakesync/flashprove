-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedBench.lean: statements 4 and 5 under keys for kits and judges in one view, on masters that are common or their own. After KL/FinalJointHall, without roots, twins and bonds. -/
import KL.FinalKeyedKits
import KL.FinalKeyedJudgeServe
import KL.FinalKeyedSealedRooms
import KL.JointSeat
noncomputable section
namespace VerifiableInference.Recast
variable {I : Interface} {M M' P F : Type} (R : Recast I M P F) (there : M' → M) (back : M → M') (same : ∀ m, back (there m) = m)
/-- Under other names of the modes. -/
def renamed : Recast I M' P F := { R with mode k m := R.mode k (there m), back m := back (R.back m), back_mode _ _ := (congrArg back (R.back_mode ..)).trans (same _) }
end VerifiableInference.Recast
namespace KL.Final
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
namespace Seat
/-- The form that keys ask. -/
def Formed : Seat → Prop | kit s | sealed s _ => s.rooms.Formed | judge j .. => j.Formed
def front : (s : Seat) → s.Room → ℕ | kit s => s.rooms.fronts | sealed _ b => fun room => (b.batch room).length | judge j .. => fun _ => j.schedules.describe.length
def roomPlans : (s : Seat) → s.Room → PairPlans | kit s | sealed s _ => s.provider.troupe.plans | judge _ P .. => P.troupe.plans
abbrev Tagged (s : Seat) : Type := Σ room, (s.cast.shift room).Mode × Tag
def taggedTables : (s : Seat) → s.Tables → List Bytes → s.Tagged → s.Secrets → Texts → Leaves (ZMod p128)
  | kit s, T => (s.provider.taking T).toStaff.tagged.best.tables | s, T => fun string m => (s.troupe T).tables string ⟨m.1, m.2.1⟩
/-- The seat's provers, which hash the tag of the index. -/
def tagged (s : Seat) (T : s.Tables) : Troupe p128 s.Room := { (s.troupe T).tagged s.front with plans := s.roomPlans, tables := s.taggedTables T }
def someTagged (s : Seat) : s.Tagged := ⟨s.first.1, s.first.2, someTag⟩
def judgeNamed : (Σ _ : Unit, Unit × Tag) ≃ Unit × Tag := ⟨(·.2), (⟨(), ·⟩), fun _ => rfl, fun _ => rfl⟩
/-- What the provider adds: seals at the start, tags and the indexes' openings with each batch. -/
def adding : (s : Seat) → Recast ((Ride.Linked Unit ℕ).moded (Option s.Tagged)) (Option s.Places) (List ProofFiles) (keyedTurns Unit).BatchFile
  | kit s => s.rooms.adding.withLinks _
  | sealed s b => (s.rooms.addingUnder b).withLinks _
  | judge j .. => ((j.sealing.recast j.indexing judgeNamed ℕ).withLinks _).renamed (Option.map fun _ => ()) (Option.map fun _ => ⟨(), ()⟩) fun | none | some _ => rfl
def plainKeyed {Mode : Type} (view : ServiceView (keyedTurns Mode)) : ServiceView (keyedTurns Unit) := { view with batches := view.batches.map fun shown => (shown.1.map fun _ => (), shown.2) }
def KeyedServed : (s : Seat) → s.Secrets → Hash → ServiceView (keyedTurns s.Places) → Prop
  | kit s, x => s.provider.KeyedServedAsRun s.budget x.2 x.1
  | sealed s b, x => s.provider.KeyedAsRunUnder b s.budget x.2 x.1
  | judge _ _ b _, x => fun hash view => Judge.Provider.KeyedServed b x.2 x.1 hash (plainKeyed view)
abbrev taggedNode (s : Seat) (T : s.Tables) : Star.Node ℕ := (s.tagged T).node (s.plans.links s.papers.pair) s.someTagged (s.blank T) (2 ^ 26) s.budget
end Seat
/-- **Kits and judges on masters.** A master holds weights or a safeguard; its owner is a seat on it. -/
structure Bench where
  (n masters size : ℕ)
  seat : Fin n → Seat
  master : Fin n → Bool → Fin masters
  owner : Fin masters → Fin n × Bool
  owns : ∀ j, master (owner j).1 (owner j).2 = j
  alike : ∀ i guard, let other := owner (master i guard); other.2 = guard ∧ (seat i).stamp guard = (seat other.1).stamp guard ∧ (guard → (seat i).papers.index.onWord = (seat other.1).papers.index.onWord)
namespace Bench
variable (J : Bench)
abbrev Tables : Type := ∀ i, (J.seat i).Tables
abbrev Secrets : Type := ∀ i, (J.seat i).Secrets
def copies : ℕ := ∑ i, ((J.seat i).budget.links + 1)
/-- As Beside.HasRoom, over all seats. -/
structure HasRoom : Prop where
  formed : ∀ i, (J.seat i).Formed
  renews : ∀ i, (J.seat i).Renews ∧ (J.seat i).budget.batches ≤ 2 ^ 15
  few : J.copies ≤ 2 ^ 16 ∧ ∀ i, max (J.seat i).planned.size (J.seat i).planned.guard.size ≤ J.size
  spares : ∀ i guard, (J.seat i).Spares guard
  tails : ∀ j, ∑ i, ∑ guard with J.master i guard = j, (J.seat i).points guard + 2 ≤ ((J.seat (J.owner j).1).half (J.owner j).2).reach
abbrev interfaceAsRun : Interface := (keyedTurns Unit).all fun i => Option (J.seat i).Places
abbrev interface : Interface := naming J.interfaceAsRun
def limits [Lifetime] : Limits J.interface.Mode := .all (fun i => (J.seat i).admits) Lifetime.turns (2 ^ 64) (2 ^ 64)
def error [Lifetime] : ℝ≥0∞ := (J.copies + 1) * (9 * Lifetime.turns) / 2 ^ 160
/-- Tails and salts of all masters. -/
def draw := RandomizedOracleAlgorithm.each fun j => Kits.master (Slot p128 J.size) ((J.seat (J.owner j).1).half (J.owner j).2).code.n
def adding : Recast ((Ride.Linked Unit ℕ).all fun i => Option (J.seat i).Tagged) J.interface.Mode J.interface.Published J.interfaceAsRun.BatchFile := Recast.all (I := Ride.Linked Unit ℕ) (fun i => (J.seat i).adding) Beside.keyedPart
def classes : Carrier J.interface.Mode (Option ℕ) :=
  { write m := (Seat.carrier (J.seat m.1)).write (), unwrite m := (Seat.carrier (J.seat m.1)).unwrite (), Clean _ _ := True, unwrite_write m _ _ _ _ := by cases J.seat m.1 <;> rfl }
variable {J} (tables : J.Tables) (x : J.Secrets)
def fleet : Fleet p128 := ⟨_, _, J.size, _, fun i => (J.seat i).tagged (tables i), fun i => (J.seat i).plans.links (J.seat i).papers.pair, fun i => (J.seat i).linksAt, fun i => (J.seat i).someTagged, fun i => (J.seat i).budget, J.master, J.owner⟩
/-- Seats on one master hold the same weights, or the same rows and index. -/
def Tied : Prop := ∀ i, let other guard := (J.owner (J.master i guard)).1; let rows i string := (((J.seat i).troupe (tables i)).W.load string (x i)).2.1
  (x i).1.1 = (x (other false)).1.1 ∧ rows i = rows (other true)
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, (J.seat _).route (x _) asked.2 requests⟩
def scores : Labels J.interface.Mode (Option ℕ) := { J.classes with label m := (J.seat m.1).score (x _) m.2 }
/-- Each seat's own leak, as without keys. -/
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  ((J.seat batch.mode.1).leak (x _) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
end Bench

/-! ## Proofs -/

namespace Seat
theorem metTagged {p I} [Big p] {C : Troupe p I} {front} (free : ∀ i, (C.room i).toPair.unkeyed) (free' : ∀ i, (C.plans i).unkeyed) {x i m tag l} (k : C.Met x ⟨i, m⟩ l) : (C.tagged front).Met x ⟨i, m, tag⟩ l := fun s =>
  (Guarded.met_through (S := (C.crew s x).at i) (f := Prod.fst) (free i) (fun _ => (C.room i).feed_off fun _ h => Function.update_of_ne (off_points h) ..) (free' i) rfl rfl rfl).2 (k s)
theorem steadyBoth {p I} [Big p] {C : Troupe p I} (front) (free : ∀ i, (C.room i).toPair.unkeyed) (none : ∀ i, (C.room i).Unfilled) {w b n g ε L K} (k : C.Steady w b n g ε ∧ (C.atLink L K).Steady w b n g ε) :
    (C.tagged front).Steady w b n g ε ∧ ((C.tagged front).atLink L K).Steady w b n g ε :=
  ⟨Troupe.Steady.tagged free k.1 none _, Troupe.Steady.tagged (C := C.atLink L K) (front := front) free k.2 none (C.tagged front).tables⟩
theorem named {p I} [Big p] {C : Troupe p I} (N front) (free : ∀ i, (C.room i).toPair.unkeyed ∧ (C.room i).Unfilled) : let D := (C.named N).tagged front
    (∀ {w b n g ε L K}, C.Steady w b n g ε ∧ (C.atLink L K).Steady w b n g ε → D.Steady w b n g ε ∧ (D.atLink L K).Steady w b n g ε) ∧ ∀ {x i m tag l}, (∀ i, (C.plans i).unkeyed) → C.Met x ⟨i, m⟩ l → D.Met x ⟨i, m, tag⟩ l := by
  have pair (S : Pair) (a b) (k : S.unkeyed) : (S.named a b).unkeyed := k
  have f i : ((C.named N).room i).toPair.unkeyed := pair (C.room i).toPair N.bound N.guardBound (free i).1
  have g i : ((C.named N).room i).Unfilled := (free i).2
  have both {w b n g ε L K} (k : C.Steady w b n g ε ∧ (C.atLink L K).Steady w b n g ε) := And.intro (k.1.named N) (k.2.namedLink N)
  have met {x m l} (k : C.Met x m l) : (C.named N).Met x m l := (congrFun₃ (Troupe.same_named N).1 ..).mpr k
  exact ⟨fun k => steadyBoth front f g (both k), fun free' k => metTagged (C := C.named N) f free' (met k)⟩
variable (s : Seat) (T : s.Tables) (x : s.Secrets)
theorem idle (quiet : s.Quiet x) (m) : s.Fits T x m [] := by
  have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; exacts [Rooms.Proof.fitted (s.provider.taking T).toStaff m _ [] (quiet _) (idle _), Rooms.Proof.fitted (s.provider.taking T).toStaff m _ [] (quiet _) (idle _), Nat.zero_le _]
variable {s} (formed : s.Formed)
include formed
theorem steadyTagged : let C := s.tagged T; let L := s.plans.links s.papers.pair; (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink L s.linksAt).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
    L.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48 := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; exacts [⟨Keyed.Proof.steady formed (s.provider.taking T).toStaff, (Rooms.Proof.steady (s.provider.taking T).toStaff).2⟩,
    let P := (s.provider.taking T).toStaff; let k := Rooms.Proof.steady P; ⟨(named (C := P.troupe.best) (s.rooms.names y) (fun room => (y.batch room).length) (Keyed.Proof.roomsFree formed P)).1 k.1, (steady (sealed s y) T).2⟩, let C := (P.taking T).troupe; let k := (P.taking T).steady r
    ⟨⟨Troupe.Steady.tagged (C := C) (fun _ => formed.free) k.1.1 (fun _ => formed.none) _, Troupe.Steady.tagged (C := C.atLink P.links fun _ => P.links) (front := fun _ => j.schedules.describe.length) (fun _ => formed.free) k.1.2 (fun _ => formed.none) _⟩, k.2⟩]
theorem met (m : s.Tagged) (l) (k : s.Fits T x ⟨m.1, m.2.1⟩ l) : (s.tagged T).Met x m l := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s
  exacts [((Keyed.Proof.fits formed (s.provider.taking T).toStaff ..).2 k).met, let P := (s.provider.taking T).toStaff
    (named (C := P.troupe.best) (s.rooms.names y) (fun room => (y.batch room).length) (Keyed.Proof.roomsFree formed P)).2 (Keyed.Proof.roomPlansFree P) k.met, metTagged (C := (P.taking T).troupe) (fun _ => formed.free) (fun _ => Judge.Proof.plansFree P) ((P.taking T).met x _ l k)]
theorem idleBlank (m) : (s.tagged T).Met (s.blank T) m [] := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; exacts [(Keyed.Proof.idle formed (s.provider.taking T).toStaff m).met, met (s := sealed s y) T _ formed m [] (Rooms.Proof.idle (s.provider.taking T).toStaff _), met (s := judge j P b r) T _ formed m [] (Nat.zero_le _)]
end Seat
namespace Bench.Proof
variable {J : Bench} (tables : J.Tables) (x : J.Secrets)
theorem tied (k : Tied tables x) : (fleet tables).Tied x := fun i => fun | false, _ => (k i).1 | true, s => congrFun (k i).2 s
abbrev inner [Lifetime] : Limits J.interface.Mode := .all (fun i => (J.seat i).takes (tables i) (x i)) Lifetime.turns (2 ^ 64) (2 ^ 64)
abbrev below [Lifetime] (q : ℕ) : Limits (Σ i, Option (J.seat i).Tagged) := .all (fun i move requests => move.elim (requests = []) fun m => (J.seat i).Fits (tables i) (x i) ⟨m.1, m.2.1⟩ requests) Lifetime.turns q (2 ^ 64)
theorem keeps [Lifetime] (m l) (y : J.limits.admits m l) : (inner tables x).admits (route x m l) (l.map ((scores x).tag (route x m l))) ∧ (⟨(route x m l).1, (J.seat _).standsFor (route x m l).2⟩ : J.interface.Mode) = m :=
  ((J.seat _).keeps (tables _) _ m.2 l y).imp_right (congrArg (Sigma.mk m.1))
theorem leak_eq : leak x = routedLeak (I := J.interfaceAsRun) (route x) ((scores x).leak (leakOfAll fun i => leakWithLinks (((J.seat i).troupe (tables i)).tells (x i)))) := funext fun b => by
  have k {I} (C : Troupe p128 I) (L first a t n x u) : PMF.pure ((C.node L first a t n).tells x u) = leakWithLinks (C.tells x) u := (congrFun (Star.Node.leak_eq ..) u).symm
  rw [leak, Seat.leak_eq _ (tables _) _ (x _)]
  exact (PMF.pure_map ..).trans (Eq.symm ((congrArg _ ((congrArg _ (k ((J.seat b.mode.1).troupe (tables _)) _ _ (x _) _ _ (x _) _).symm).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)))
variable (room : J.HasRoom)
include room
theorem ready : (fleet tables).Ready := ⟨fun i => Seat.steadyTagged (tables i) (room.formed i), J.owns, fun i c => have k := J.alike i c
  ⟨k.1, (Seat.forms _ (tables _) _).1.trans (Eq.trans (by rw [k.2.1]; rfl) (Seat.forms _ (tables _) _).1.symm), fun y => (congrArg Index.pieces (Seat.forms _ (tables _) c).2.1).trans (.trans (congrArg (·.pieces) (k.2.2 y)) (congrArg (·.onWord.pieces) (Seat.forms _ (tables _) c).2.1.symm))⟩⟩
theorem masters (blank) : ((fleet tables).sites blank).masters = J.draw := (Fleet.masters_eq _ (ready tables room)).trans (congrArg _ (funext fun _ => congrArg (Kits.master _ <| Stamp.n ·) (Seat.forms _ (tables _) _).1))
theorem few : J.n ≤ 2 ^ 16 := le_trans (le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum Finset.univ _ 1 fun _ _ => Nat.succ_pos _)) room.few.1
end Bench.Proof
end KL.Final
