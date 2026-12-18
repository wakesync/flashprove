-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointHall.lean: kits and judges on common masters, with roots, twins, bonds and pairs: the service and its simulator at fixed texts. -/
import KL.JointSeat
import KL.FinalJoint
import KL.JointCourt
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint (Who who)
/-- What is drawn and made ahead: masters with their numbers of leaves. -/
structure Floor where
  (masters size : ℕ)
  leaves : Fin masters → ℕ
/-- Tails and salts of all masters. -/
def Floor.draw (G : Floor) := RandomizedOracleAlgorithm.each fun j => Kits.master (Slot p128 G.size) (G.leaves j)
def noNode : Fin 0 → Star.Node ℕ := Fin.elim0
/-- **A ring whose seats are kits or judges.** -/
structure Hall (G : Floor) where
  (n m k : ℕ)
  seat : Fin n → Seat
  master : Fin n → Bool → Fin G.masters
  owner : Fin G.masters → Fin n × Bool
  owns : ∀ j, master (owner j).1 (owner j).2 = j ∧ ((seat (owner j).1).half (owner j).2).code.n = G.leaves j
  alike : ∀ i guard, let other := owner (master i guard); other.2 = guard ∧ (seat i).stamp guard = (seat other.1).stamp guard ∧ (guard → (seat i).papers.index.onWord = (seat other.1).papers.index.onWord)
  tables : ∀ i, (seat i).Tables
  memberOf : Fin k → Fin n
  rootOf : Fin k → Fin m
  guard : Fin k → Bool
  tie : ∀ e, (seat (memberOf e)).Tie (tables _) (guard e)
  maker : Fin m → Fin k
  makes : ∀ j, rootOf (maker j) = j
  same : ∀ e, guard e = guard (maker (rootOf e)) ∧ (tie e).joined.told = (tie (maker (rootOf e))).joined.told
namespace Hall
variable {G : Floor} (J : Hall G)
abbrev joined (e) := (J.tie e).joined
structure Secrets where
  own : ∀ i, (J.seat i).Secrets
  rows : Fin J.m → Rows
  tied : ∀ e, (J.joined e).Matches ((J.tie e).own (own _)) (rows (J.rootOf e))
def copies : ℕ := ∑ i, ((J.seat i).budget.links + 1)
def Renews : Prop := ∀ i, (J.seat i).Renews
/-- As Ring.HasRoom, over all seats. -/
structure HasRoom : Prop where
  renews : J.Renews
  few : (J.n ≤ 16 ∧ J.k ≤ 32) ∧ J.copies ≤ 2 ^ 16 ∧ ∀ i, (J.seat i).budget.batches ≤ 2 ^ 15 ∧ max (J.seat i).planned.size (J.seat i).planned.guard.size ≤ G.size
  spares : ∀ i guard, (J.seat i).Spares guard
  tails : ∀ j, ∑ i, ∑ guard with J.master i guard = j, (J.seat i).points guard + 2 ≤ ((J.seat (J.owner j).1).half (J.owner j).2).reach
  apart : ∀ e i, (J.seat i).Apart (J.joined e).root.papers.describe
  members : ∀ i, let s := J.seat i; let opens := Scrolls.opens s.papers.pair; ∃ places more, (opens ≤ places ∧ places * (s.budget.batches + more) ≤ opens * s.plans.serves s.papers.pair) ∧
    (more ≤ 64 ∧ ∀ e, J.memberOf e = i → more ≠ 0) ∧ ∀ g, ∑ e with J.memberOf e = i ∧ J.guard e = g, (J.joined e).places ≤ more * places
  roots : ∀ j, let t := J.joined (J.maker j); ∑ e with J.rootOf e = j, (J.joined e).places ≤ t.places * t.plansOf.serves
def star : Compiler.Star ℕ := ⟨J.n, J.m, J.k, fun i => (J.seat i).node (J.tables i), fun j => (J.joined (J.maker j)).free.stock (J.joined (J.maker j)).blank,
  fun e => (J.joined e).free.bond ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0), J.memberOf, J.rootOf⟩
def fleet : Fleet p128 := ⟨_, _, G.size, _, fun i => (J.seat i).troupe (J.tables i), fun i => (J.seat i).plans.links (J.seat i).papers.pair, fun i => (J.seat i).linksAt, fun i => (J.seat i).first, fun i => (J.seat i).budget, J.master, J.owner⟩
abbrev seated : Interface := ((Ride.Linked Unit ℕ).all fun i => Option (J.seat i).Places).also ((Fin J.m → Star.Posted) × (Fin J.k → List Bytes))
/-- A turn is a seat's, or the board's, which shows any pairs that the scheduler names. -/
abbrev Turn (w : Who 0) : Type := w.Turn J.seated.Mode Entry.Judge.Pairs fun j => (noNode j).T.Mode
abbrev face : Interface := Compiler.Joint.anyFace J.seated.Published ℕ
abbrev interfaceAsRun : Interface := (J.face.all fun i => J.Turn (who i)).also (Fin 0 → Star.Posted)
abbrev interface : Interface := naming J.interfaceAsRun
def limits [Lifetime] : Limits J.interface.Mode := .all (fun i => (who i).admits (fun m => (J.seat m.1).admits m.2) fun j => (noNode j).takes) Lifetime.turns (2 ^ 64) (2 ^ 64)
abbrev Tables : Type := ∀ i, (J.seat i).Tables
def seatAt : ∀ w, J.Turn w → Option Seat | .first, m => J.seat m.1 | .board, _ => none
def classes : Carrier J.interface.Mode (Option ℕ) :=
  { write m := (Seat.carrier (J.seatAt _ m.2)).write (), unwrite m := (Seat.carrier (J.seatAt _ m.2)).unwrite (), Clean _ _ := True, unwrite_write m _ _ _ _ := by rcases J.seatAt _ m.2 with _ | _ | _ | _ <;> rfl }
/-- Each bond or twin passes, and each master has one ID. -/
def Begun (hash : Hash) (published : J.seated.Published) : Prop := (∀ e, let own := published.1 (J.memberOf e); ∃ files, own.2 = [files] ∧ Member.Takes _ (J.joined e) hash (Star.filed (J.guard e) own.1 files (published.2.1 (J.rootOf e)) (published.2.2 e))) ∧
  ∃ id : Fin G.masters → Commitment, ∀ i, (published.1 i).1 = id (J.master i false) ∧ (published.1 i).2.map (·.safeguardCommitment) = [id (J.master i true)]
variable {J} (x : J.Secrets)
def Secrets.hands : J.star.Secrets := ⟨x.own, fun j => (J.joined (J.maker j)).secret (x.tied _), fun e r d => ((J.joined e).secret (x.tied e), (J.tie e).draws r.1, Tied.retape [(J.joined e).told.1.tail - 1, (J.joined e).told.1.rows - 1] d)⟩
def Secrets.Quiet : Prop := ∀ i, (J.seat i).Quiet (x.own i)
/-- Seats on one master hold the same weights, or the same rows and index. -/
def Tied : Prop := ∀ i, let other guard := (J.owner (J.master i guard)).1; let rows i string := (((J.seat i).troupe (J.tables i)).W.load string (x.own i)).2.1
  (x.own i).1.1 = (x.own (other false)).1.1 ∧ rows i = rows (other true)
def outset (i drawn) := Kits.outset ((J.seat i).node (J.tables i)) (x.own i) (((J.seat i).troupe (J.tables i)).written G.size (drawn ∘ J.master i))
/-- As Ring.asRun. -/
def seats : Service J.seated := (Kits.together (I := Ride.Linked Unit ℕ) G.draw (fun i => (J.seat i).unruled (J.tables i) (x.own i)) (outset x)).also fun state => J.star.files x.hands fun i => (state.1 i).2.2.1
def asRun : Service J.interfaceAsRun := Compiler.Joint.court _ Compiler.Joint.noStock (Compiler.Joint.member _ (seats x) fun j => (noNode j).service j.elim0) Compiler.Joint.noRoot
def routeAt : ∀ w, J.Turn w → List ClientRequest → J.Turn w | .first, m, l => ⟨m.1, (J.seat _).route (x.own _) m.2 l⟩ | .board, m, _ => m
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, routeAt x _ asked.2 requests⟩
def leakAt : ∀ w, VerifiableInference.Batch (J.Turn w) → PMF ((J.Turn w × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))
  | .first, batch => ((J.seat batch.mode.1).leak (x.own _) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
  | .board, batch => PMF.pure ((batch.mode, batch.corrupted.map fun _ => none, none), none)
/-- Each seat's own leak. -/
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  (leakAt x _ ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
def seatsProgram := Compiler.Joint.program (J.fleet.sites x.own) (J.fleet.firsts x.own) (J.star.files x.hands)
/-- Copies, roots, twins and bonds at these stand-in secrets. -/
def program := Compiler.Joint.courtProgram Entry.Judge.Pairs Compiler.Joint.noStock (seatsProgram x) noNode
namespace Proof
open _root_.KL.Final.Joined Compiler.Joint
theorem ready : J.fleet.Ready := ⟨fun i => (J.seat i).steady (J.tables i), fun j => (J.owns j).1, fun i c => have k := J.alike i c
  ⟨k.1, (Seat.forms ..).1.trans (Eq.trans (by rw [k.2.1]; rfl) (Seat.forms ..).1.symm), fun y => (congrArg Index.pieces (Seat.forms _ _ c).2.1).trans (.trans (congrArg (·.pieces) (k.2.2 y)) (congrArg (·.onWord.pieces) (Seat.forms _ _ c).2.1.symm))⟩⟩
theorem masters (blank) : (J.fleet.sites blank).masters = G.draw := (Fleet.masters_eq _ ready).trans (congrArg _ (funext fun j => congrArg (Kits.master _) ((congrArg Stamp.n (Seat.forms ..).1).trans (J.owns j).2)))
variable {x}
variable (x) (standIn : J.Secrets)
abbrev sites := J.fleet.narrowed standIn.own x.own fun i => (J.seat i).Fits (J.tables i) (x.own i)
/-- Below classes and routes. -/
abbrev bareSeats : Service J.seated := service (sites x standIn) (J.star.files x.hands) x.own
abbrev bare : Service J.interfaceAsRun := court _ Compiler.Joint.noStock (member _ (bareSeats x standIn) fun j => (noNode j).service j.elim0) Compiler.Joint.noRoot
def labelAt : ∀ w, J.Turn w → ClientRequest → Option ℕ | .first, m => (J.seat _).score (x.own _) m.2 | .board, _ => fun _ => none
def labels : Labels J.interface.Mode (Option ℕ) := { J.classes with label m := labelAt x _ m.2 }
abbrev tellsAt (w : Who 0) : VerifiableInference.Batch (J.Turn w) → Option (List Bool × List ℕ) × Option (List ℕ) := w.told (leakOfAll fun i => ((sites x standIn).node i).tells (x.own i)) (none, none) fun j => (noNode j).tells j.elim0
abbrev tells := leakOfAll fun i => tellsAt x standIn (who i)
abbrev takesAt (w : Who 0) : J.Turn w → List ClientRequest → Prop := w.admits (fun m => ((sites x standIn).node m.1).takes m.2) fun j => (noNode j).takes
abbrev inner [Lifetime] : Limits J.interface.Mode := .all (fun i => takesAt x standIn (who i)) Lifetime.turns (2 ^ 64) (2 ^ 64)
end Proof
end Hall
end KL.Final
