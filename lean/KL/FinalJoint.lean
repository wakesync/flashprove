-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoint.lean: definitions and steps under 4 and 5 for kits on common commitments, with roots, twins and bonds, in one view. -/
import KL.FinalKits
import KL.JointFleet
import KL.JointCount
import KL.JointRing
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
/-- Roots, and twins or bonds between them and these members, as in a Circle. -/
structure Ties {n} (member : Fin n → Member) (tables : ∀ i, (member i).Tables) where
  (m k : ℕ)
  memberOf : Fin k → Fin n
  rootOf : Fin k → Fin m
  guard : Fin k → Bool
  tie : ∀ e, Joined ((member (memberOf e)).footing (tables _)) (guard e)
  maker : Fin m → Fin k
  makes : ∀ j, rootOf (maker j) = j
  same : ∀ e, guard e = guard (maker (rootOf e)) ∧ (tie e).told = (tie (maker (rootOf e))).told
/-- **Kits on masters that are shared or their own, under roots.** A master holds weights or a safeguard; its owner is a kit on it. -/
structure Ring where
  (n masters : ℕ)
  site : Fin n → Site
  master : Fin n → Bool → Fin masters
  owner : Fin masters → Fin n × Bool
  owns : ∀ j, master (owner j).1 (owner j).2 = j
  alike : ∀ i guard, let other := owner (master i guard); other.2 = guard ∧ (site i).stamp guard = (site other.1).stamp guard ∧ (guard → (site i).papers.index.onWord = (site other.1).papers.index.onWord)
  tables : ∀ i, (site i).member.Tables
  ties : Ties (fun i => (site i).member) tables
namespace Ring
variable (J : Ring)
abbrev circle : Circle := { J.ties with n := J.n, member i := (J.site i).member, tables := J.tables }
def copies : ℕ := ∑ i, ((J.site i).budget.links + 1)
/-- As Circle.HasRoom, but a kit's twins and bonds may count as several batches on its copies, and a kit without them loses none. -/
structure Rooted : Prop where
  few : J.n ≤ 16 ∧ J.ties.k ≤ 32
  apart : ∀ e i, (J.site i).member.Apart (J.ties.tie e).root.papers.describe
  members : ∀ i, let opens := Scrolls.opens (J.site i).papers.pair; ∃ places more, (opens ≤ places ∧ places * ((J.site i).budget.batches + more) ≤ opens * (J.site i).provider.serves) ∧
    (more ≤ 64 ∧ ∀ e, J.ties.memberOf e = i → more ≠ 0) ∧ ∀ g, ∑ e with J.ties.memberOf e = i ∧ J.ties.guard e = g, (J.ties.tie e).places ≤ more * places
  roots : ∀ j, let t := J.ties.tie (J.ties.maker j); ∑ e with J.ties.rootOf e = j, (J.ties.tie e).places ≤ t.places * t.plansOf.serves
/-- With the premises of Beside.HasRoom. -/
structure HasRoom : Prop where
  renews : ∀ i, (J.site i).member.Renews ∧ (J.site i).budget.batches ≤ 2 ^ 15
  few : J.copies ≤ 2 ^ 16
  spares : ∀ i guard, (J.site i).Spares guard
  tails : ∀ j, ∑ i, ∑ guard with J.master i guard = j, (J.site i).points guard + 2 ≤ ((J.site (J.owner j).1).half (J.owner j).2).reach
  roots : J.Rooted
def size : ℕ := Finset.univ.sup fun i => let plans := (J.site i).provider.planned 0; max plans.size plans.guard.size
/-- Tails and salts of all masters. -/
def draw := RandomizedOracleAlgorithm.each fun j => Kits.master (Slot p128 J.size) ((J.site (J.owner j).1).half (J.owner j).2).code.n
def fleet : Fleet p128 := ⟨_, _, J.size, _, fun i => (J.site i).troupe (J.tables i), fun i => (J.site i).provider.links, fun i room => ((J.site i).provider.plans room).links ((J.site i).rooms.files room).schedules.pair,
  fun i => (J.site i).provider.somePlaces, fun i => (J.site i).budget, J.master, J.owner⟩
/-- The same beside other tables. -/
def taking (tables : ∀ i, (J.site i).member.Tables) : Ring := { J with tables, ties := { J.circle.taking tables with } }
def error [Lifetime] : ℝ≥0∞ := (J.copies + 1) * Lifetime.turns / 2 ^ 156
variable {J} (x : J.circle.Secrets)
/-- Kits on one master hold the same weights, or the same rows and index. -/
def Tied : Prop := ∀ i, let other guard := (J.owner (J.master i guard)).1
  (x.own i).1.1 = (x.own (other false)).1.1 ∧ ∀ string, ((J.tables i).1.1.load string (x.own i)).2.1 = ((J.tables (other true)).1.1.load string (x.own _)).2.1
def outset (i drawn) := Kits.outset ((J.site i).member.node (J.tables i)) (x.own i) (((J.site i).troupe (J.tables i)).written J.size (drawn ∘ J.master i))
def asRun : Service J.circle.interfaceAsRun := (Kits.together (I := Ride.Linked Unit ℕ) J.draw (fun i => (J.site i).member.unruled (J.tables i) (x.own i)) (outset x)).also fun state =>
  J.circle.star.files x.hands fun i => (state.1 i).2.2.1
def unruled : Service J.circle.interface := routed (Circle.route x) (asRun x)
/-- **The service**: as Beside.service. At the start it also makes and shows roots, bonds and twins on the first copies, as Circle.service does. -/
def service : Service J.circle.interface := (unruled x).underRule endRule
def program := Compiler.Joint.program (J.fleet.sites x.own) (J.fleet.firsts x.own) (J.circle.star.files x.hands)
/-- **The simulator**: Beside's, which also makes roots, bonds and twins at these stand-in secrets. -/
def simulator : ServiceSimulator J.circle.interface (J.circle.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (ServiceSimulator.grading (I := J.circle.interfaceAsRun) ((program x).simulator.extend (Star.same _).remembering) Member.classes)
/-- One ID for each master. -/
def OneId (published : J.circle.interface.Published) : Prop := ∃ id : Fin J.masters → Commitment, ∀ i, (published.1 i).1 = id (J.master i false) ∧ (published.1 i).2.map (·.safeguardCommitment) = [id (J.master i true)]
/-- Each kit serves its clients and its bit check, and each bond or twin passes, under these IDs. -/
def Served (hash : Hash) (view : ServiceView J.circle.interface) : Prop := Circle.Served x hash view ∧ OneId view.published
namespace Proof
open _root_.KL.Final.Joined
theorem ready : J.fleet.Ready := ⟨fun i => Rooms.Proof.steady ((J.site i).provider.taking (J.tables i)).toStaff, J.owns, fun i c => have k := J.alike i c
  ⟨k.1, (Beside.Proof.stamp ..).trans (Eq.trans (by rw [k.2.1]; rfl) (Beside.Proof.stamp ..).symm), fun y => (congrArg Index.pieces (k.2.2 y) :)⟩⟩
theorem masters (blank) : (J.fleet.sites blank).masters = J.draw := (Fleet.masters_eq _ ready).trans (congrArg _ (funext fun _ => congrArg (Kits.master _ <| Stamp.n ·) (Beside.Proof.stamp ..)))
variable {x}
theorem tied (k : Tied x) : J.fleet.Tied x.own := fun i => fun | false, _ => (k i).1 | true, s => (k i).2 s
variable (x) (standIn : J.circle.Secrets)
abbrev sites := J.fleet.narrowed standIn.own x.own fun i => ((J.site i).provider.taking (J.tables i)).troupe.Fits (x.own i)
def labels : Labels J.circle.interface.Mode (Option ℕ) := { Member.classes with label m := (J.site m.1).member.score (x.own _) m.2 }
theorem leak_eq : Circle.leak x = routedLeak (I := J.circle.interfaceAsRun) (Circle.route x) ((labels x).leak (leakOfAll fun i => ((sites x standIn).node i).leak (x.own i))) := funext fun b => by
  rw [Circle.leak, Member.leak_eq _ (J.tables _)]; exact PMF.map_comp ..
theorem keeps [Lifetime] : ∀ m l, J.circle.limits.admits m l → let m' := Circle.route x m l; ((sites x standIn).node m'.1).takes m'.2 (l.map ((labels x).tag m')) ∧ ⟨m'.1, (J.site _).member.standsFor m'.2⟩ = m
  | ⟨_, none⟩, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | ⟨i, some u⟩, l, y => let P := (J.site i).provider.taking (J.tables i); let m := P.pick (x.own i).1 (x.own i).2 u l
    (Rooms.Proof.picks P (x.own i).2 (x.own i).1 u l y).imp (congrArg (P.troupe.Fits (x.own i) m <| l.map ·) (Rooms.Proof.tag_eq _ (x.own i).1 _ m.2)).mpr fun e => congrArg (Sigma.mk i) (congrArg some e)
variable {x standIn}
theorem apart (room : J.Rooted) (e y) (b : (J.circle.star.bond e).Begins y) : ¬ Compiler.Joint.First (J.fleet.sites standIn.own).toKits y ∧ ∀ j, ¬ Star.Begins (J.circle.star.stock j).part y := by
  obtain ⟨d, rfl⟩ : ∃ d, y = chainInput Ride.zeros "batch" ((J.ties.tie e).root.papers.describe ++ d) := (freeFacts (J.ties.tie e)).2.2.2.2.1 ▸ b
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  have no {l u v} (m : l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"]) (e : chainInput Ride.zeros "batch" u = chainInput Ride.zeros l v) : False := by
    obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) e).2.1; simp at m
  refine ⟨fun f => (Fleet.first_form _ f).elim (fun ⟨i, m, d, u⟩ => (Member.begins (J.site i).member (J.tables i) ⟨m, .inl ⟨d, u⟩⟩).elim (fun ⟨_, u, v⟩ => v _ _ (room.apart e i) (clash u).2) fun ⟨_, m, _, u⟩ => no m u) fun ⟨_, m, _, u⟩ => no m u, fun j ⟨_, b⟩ => ?_⟩
  let f := (J.ties.tie (J.ties.maker j)).free.front
  exact b.elim (no (l := bif f then "weights" else "safeguard") (by cases f <;> simp)) (no (l := bif f then "sample" else "sample2") (by cases f <;> simp) ·.2)
theorem ruled [Lifetime] : (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.error := by
  rw [error]; over_turns
end Proof
end Ring
end KL.Final
