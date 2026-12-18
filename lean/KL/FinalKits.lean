-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKits.lean: statements 4 and 5 for several kits on one commitment to the weights, in one view. -/
import KL.FinalStarRoomsServe
import KL.KitsFleet
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- Rooms with their provider and its budget. A lone setup is one room. -/
structure Site where
  {kinds : ℕ → Bool}
  rooms : Rooms kinds
  provider : rooms.Provider
  budget : LinkBudget
namespace Site
variable (site : Site) (guard : Bool)
abbrev member : Member := .rooms site.rooms site.provider site.budget
abbrev papers := (site.rooms.files 0).schedules
/-- The one-time texts of the weights or the safeguard, and what they fix of the master. -/
def half := bif guard then site.papers.guard else site.papers.model
def stamp := let half := site.half guard; (half.code, half.rows, half.tail, half.frame)
/-- The places of the master that its first proof and all its renewals open. -/
def points : ℕ := let side := site.papers.pair.side guard; asked (side.offline false).moves given + site.budget.links * asked (side.link false).moves given
/-- The first proof shows no value of the master but the answer under the seal. -/
def Spares : Prop := ∀ q ∈ (bif guard then (site.provider.plans 0).guard else (site.provider.plans 0).model).1.view.answers, q.2.1 = given → q.1 = givenAns
abbrev troupe (tables : site.member.Tables) := (site.provider.taking tables).troupe.best
end Site
/-- **Kits beside one another.** All stand on one master of the weights; a safeguard's master is a kit's own or shared. -/
structure Beside where
  (last guards : ℕ)
  site : Fin (last + 1) → Site
  guardOf : Fin (last + 1) → Fin guards
  keeper : Fin guards → Fin (last + 1)
  keeps : ∀ j, guardOf (keeper j) = j
  alike : ∀ i, let other := site (keeper (guardOf i)); (site i).stamp false = (site 0).stamp false ∧ (site i).stamp true = other.stamp true ∧ (site i).papers.index.onWord = other.papers.index.onWord
namespace Beside
variable (J : Beside)
abbrev member (i) := (J.site i).member
abbrev Secrets : Type := ∀ i, (J.member i).Secrets
abbrev Tables : Type := ∀ i, (J.member i).Tables
def master (i : Fin (J.last + 1)) (guard : Bool) : Fin (J.guards + 1) := bif guard then (J.guardOf i).succ else 0
def owner : Fin (J.guards + 1) → Fin (J.last + 1) × Bool := Fin.cases (0, false) fun j => (J.keeper j, true)
/-- First copies and renewed ones. -/
def copies : ℕ := ∑ i, ((J.site i).budget.links + 1)
/-- Each kit renews as alone, and a master's tail covers the places of all kits on it. -/
structure HasRoom : Prop where
  renews : ∀ i, (J.member i).Renews ∧ (J.site i).budget.batches ≤ 2 ^ 15
  few : J.copies ≤ 2 ^ 16
  spares : ∀ i guard, (J.site i).Spares guard
  tails : ∀ j, ∑ i, ∑ guard with J.master i guard = j, (J.site i).points guard + 2 ≤ ((J.site (J.owner j).1).half (J.owner j).2).reach
abbrev interfaceAsRun : Interface := (Ride.Linked Unit ℕ).all fun i => Option (J.member i).Places
/-- A turn names its kit, and a batch's file the places that proved it. -/
abbrev interface : Interface := naming J.interfaceAsRun
def limits [Lifetime] : Limits J.interface.Mode := .all (fun i => (J.member i).admits) Lifetime.turns (2 ^ 64) (2 ^ 64)
def size : ℕ := Finset.univ.sup fun i => let plans := (J.site i).provider.planned 0; max plans.size plans.guard.size
/-- Tails and salts of all masters. -/
def masters := RandomizedOracleAlgorithm.each fun j => Kits.master (Slot p128 J.size) ((J.site (J.owner j).1).half (J.owner j).2).code.n
variable {J} (tables : J.Tables) (x : J.Secrets)
/-- One vector of weights; kits on one safeguard's master hold the same rows and index. -/
def Tied : Prop := ∀ i, let other := J.keeper (J.guardOf i); (x i).1.1 = (x 0).1.1 ∧ ∀ string, ((tables i).1.1.load string (x i)).2.1 = ((tables other).1.1.load string (x other)).2.1
def Quiet : Prop := ∀ i, (J.member i).Quiet (x i)
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, (J.member asked.1).route (x _) asked.2 requests⟩
def unruled : Service J.interface := routed (I := J.interfaceAsRun) (route x) <| Kits.together (I := Ride.Linked Unit ℕ) J.masters (fun i => (J.member i).unruled (tables i) (x i)) fun i drawn =>
  Kits.outset ((J.member i).node (tables i)) (x i) (((J.site i).troupe (tables i)).written J.size (drawn ∘ J.master i))
/-- **The service**: the masters are drawn once. Each kit commits with them in the place of its own draws, proves its copies, and serves and renews as alone. -/
def service : Service J.interface := (unruled tables x).underRule endRule
/-- The service that first draws all tables. With keys all draws are hashed. -/
def drawn {count} (tables : Fin (count + 1) → J.Tables) (x : J.Secrets) (keys : Option (KeyPlan J.interface.Call)) : Service J.interface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c) x
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  ((J.member batch.mode.1).leak (x _) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
def fleet : Fleet p128 := ⟨_, _, J.size, _, fun i => (J.site i).troupe (tables i), fun i => (J.site i).provider.links, fun i room => ((J.site i).provider.plans room).links ((J.site i).rooms.files room).schedules.pair,
  fun i => (J.site i).provider.somePlaces, fun i => (J.site i).budget, J.master, J.owner⟩
/-- **The simulator** makes all copies at these stand-in secrets, on masters of its own, and is the compiler's on each copy. -/
def simulator : ServiceSimulator J.interface (J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (ServiceSimulator.grading (I := J.interfaceAsRun) ((fleet tables).sites x).simulator Member.classes)
/-- One ID of the weights, and one for each master of a safeguard. -/
def OneId (published : J.interface.Published) : Prop := ∃ id : Fin (J.guards + 1) → Commitment, ∀ i, (published i).1 = id 0 ∧ (published i).2.map (·.safeguardCommitment) = [id (J.guardOf i).succ]
/-- Each kit serves its clients and its bit check in what the view shows of it, under these IDs; a batch runs at the kit that was asked, at places that stand for those asked. -/
def Served (hash : Hash) (view : ServiceView J.interface) : Prop :=
  ((∀ i, (J.member i).Served (x i) hash (ServiceView.only (I := Ride.Linked Unit ℕ) (asRun view) i)) ∧ OneId view.published) ∧ ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1
def error [Lifetime] (J : Beside) : ℝ≥0∞ := (J.copies + 1) * Lifetime.turns / 2 ^ 157
namespace Proof
theorem stamp (site : Site) (T c) : (site.troupe T).stamp c = let s := site.stamp c; ⟨s.1.n, s.1.len, s.2.1, s.2.2.1, s.2.2.2, clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0), s.1.skip⟩ := by cases c <;> rfl
theorem ready : (fleet tables).Ready := ⟨fun i => Rooms.Proof.steady ((J.site i).provider.taking (tables i)).toStaff, Fin.cases rfl fun j => congrArg Fin.succ (J.keeps j), fun i => fun
  | false => ⟨rfl, (stamp ..).trans (Eq.trans (by rw [(J.alike i).1]; rfl) (stamp ..).symm), nofun⟩
  | true => ⟨rfl, (stamp ..).trans (Eq.trans (by rw [(J.alike i).2.1]; rfl) (stamp ..).symm), fun _ => (congrArg Index.pieces (J.alike i).2.2 :)⟩⟩
theorem masters (blank) : ((fleet tables).sites blank).masters = J.masters := (Fleet.masters_eq _ (ready tables)).trans (congrArg _ (funext fun _ => congrArg (Kits.master _ <| Stamp.n ·) (stamp ..)))
variable {tables x}
theorem tied (k : Tied tables x) : (fleet tables).Tied x := fun i => fun | false, _ => (k i).1 | true, s => (k i).2 s
set_option maxHeartbeats 800000 in
theorem found [Lifetime] (renews : ∀ i, (J.member i).Renews) (k : Tied tables x) : HoldsInEveryRun (unruled tables x) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served x hash view := by
  choose fits keeps each using fun i => (J.member i).found (renews i) (tables i) (x i)
  have := Routing.holds (I := J.interfaceAsRun) (route := route x) (admits := J.limits.admits) (back := fun m => ⟨m.1, (J.member _).standsFor m.2⟩) (fun m l a => (keeps m.1 m.2 l a).imp_right (congrArg (Sigma.mk m.1)))
    (Kits.holds_after (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.member i).Places) (s := fun i => (J.member i).unruled (tables i) (x i)) (draw := J.masters) (Q := OneId) (a := fun i drawn => Kits.outset ((J.member i).node (tables i)) (x i) (((J.site i).troupe (tables i)).written J.size (drawn ∘ J.master i)))
      (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.member i).Places) each) fun h μ d y m => by
        rw [← masters tables fun i : Fin (J.last + 1) => ((J.site i).provider.taking (tables i)).blank] at d
        exact Fleet.begins _ (ready tables) (tied k) h μ d y m)
  exact fun run h view seen finds hash e => (this run h view seen).imp_left (·.imp_left fun y i => y i finds hash e)
theorem ruled [Lifetime] : (J.copies * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.error := by
  rw [error]; over_turns
end Proof
variable {tables x} (tied : Tied tables x)
include tied in
/-- **4 for kits on one commitment to the weights.** -/
theorem completeness [Lifetime] (renews : ∀ i, (J.member i).Renews) : HoldsInEveryRun (service tables x) J.limits (Served x) :=
  fun run h view seen => Compiler.Proof.underRule_of_found (Proof.found renews tied) (fun _ _ _ => id) run h view seen h rfl
variable (room : J.HasRoom) {standIn : J.Secrets} (quiet : Quiet standIn)
include room quiet
omit room quiet in
/-- With nothing written over, a kit begins as alone. -/
theorem outset_own (A : Star.Node ℕ) (secrets) : Kits.outset A secrets id = (A.service secrets).start := by
  simp only [Kits.outset, Star.Node.service, LinkingService.within, Honest.linkingService, Service.linking, Honest.service, bind, pure, Ride.assoc]; rfl
end Beside
end KL.Final
