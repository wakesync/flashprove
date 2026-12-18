-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnKitsRoutine.lean: statements 4 to 6 for kits where each model has its own routines to fill the tables. -/
import KL.FinalOwnWhole
import KL.FinalOwnRoomsRoutine
import KL.GlueKitsActs
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {J : Beside}
/-- For each kit a routine that meets the rules at its own secrets alone. -/
abbrev Routines (x : J.Secrets) : Type := ∀ kit, Rooms.Routine (J.site kit).provider.toStaff (x kit).2 (x kit).1
namespace Routines
variable {x : J.Secrets} (routines : Routines x)
/-- The picked rooms fit, and the kits are tied. -/
def Fit : Prop := ∀ kit, (J.site kit).provider.PicksBy (routines kit) ∧ let other := J.keeper (J.guardOf kit)
  (x kit).1.1 = (x 0).1.1 ∧ ∀ string, ((routines kit).tables.load string (x kit)).2.1 = ((routines other).tables.load string (x other)).2.1
def parts (kit) : type_of% ((J.member kit).parts (J.member kit).ownTables) := let provider := (J.site kit).provider
  ((routines kit).troupe.best.node provider.links provider.somePlaces (x kit) (2 ^ 26) (J.site kit).budget).parts
abbrev provers (kit) := (routines.parts kit).node (J.site kit).budget
def written (kit) (drawn : Fin (J.guards + 1) → _) := (routines kit).troupe.best.written J.size (drawn ∘ J.master kit)
/-- As service_isBeside, unruledBegun and argumentFor, with these provers. -/
def unruled : Service J.interface := routed (I := J.interfaceAsRun) (route x) (Service.grading (I := J.interfaceAsRun) (Whole.beside routines.provers J.masters routines.written x) (scores x))
def unruledBegun : Service J.interfaceBegun := Whole.begun routines.provers x J.masters routines.written (route x) fun kit => { Member.classes with label := (J.member kit).score (x kit) }
def argument (seating : J.Seating) (safeguards : J.Safeguards) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) : Argument 256 J.Weights X Unit Commitment J.Keys (Sets.Proof J.sets) :=
  Whole.argument routines.provers J.masters routines.written seating.of named ask copy endRule (secrets safeguards) (verifierFor ask)
def service : Service J.interface := routines.unruled.underRule endRule
def serviceBegun : Service J.interfaceBegun := routines.unruledBegun.underRule endRule
end Routines
variable (J) in
/-- Who serves these weights, by routines. -/
structure Team (weights : J.Weights) where
  others : J.Others
  safeguards : J.Safeguards
  routines : Routines (secrets (J := J.runBy others) safeguards weights)
  fit : routines.Fit
def argumentByRoutines (team : ∀ weights, J.Team weights) (seating : J.Seating) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) :=
  byIndex (I := J.Weights) (K := fun _ => J.Keys) (Pf := Sets.Proof J.sets) (fun w => (team w).routines.argument seating (team w).safeguards ask copy) (verifierFor ask)
namespace Proof
variable {x : J.Secrets} (routines : Routines x)
def adopting (fit : routines.Fit) : J.Tables := fun kit => ⟨((Rooms.Proof.adopting (routines kit)).tables, (routines kit).fill), (Rooms.Proof.adopting (routines kit)).meets, fun w s i l h => by
  have := Rooms.Proof.fits_adopting (routines kit) (w, s); by_cases e : (w, s) = ((x kit).1, (x kit).2) <;> [erw [if_pos e] at this; erw [if_neg e] at this]
  · cases e; exact ((fit kit).1 i l h).imp_right (congrFun₂ this ..).mpr
  · exact ((J.site kit).provider.picks w s i l h).2.imp_right (congrFun₂ this ..).mpr⟩
theorem tiedAdopting (fit : routines.Fit) : Tied (adopting routines fit) x := fun i =>
  have e j s : (adopting routines fit j).1.1.load s (x j) = (routines j).tables.load s (x j) := (Spun.adopt_load ..).trans (by erw [if_pos rfl])
  ⟨(fit i).2.1, fun s => by rw [e, e]; exact (fit i).2.2 s⟩
abbrev marks (x : J.Secrets) (kit) : Labels (Option (J.member kit).Places) (Option ℕ) := { Member.classes with label := (J.member kit).score (x kit) }
abbrev doings (x : J.Secrets) (W t blank) := let C kit := (J.site kit).provider.troupe
  Troupe.doings C x (J.site · |>.budget) J.masters (fun kit drawn => (C kit).written J.size (drawn ∘ J.master kit)) (route x) (marks x) named (Troupe.sides C (J.site · |>.provider.links) (J.site · |>.provider.somePlaces) W t blank)
set_option maxHeartbeats 800000 in
theorem doingsBy : let D := doings x (fun i => (routines i).tables) (fun i => (routines i).troupe.best.tables) x
    @Eq (Service J.interfaceAsRun) (Whole.beside routines.provers J.masters routines.written x) D.1 ∧ routines.unruledBegun = D.2.1 ∧ @Eq (RandomizedOracleAlgorithm (_ × J.Keys)) (Whole.commitAll routines.provers J.masters routines.written x) D.2.2.1 ∧
    ∀ seat (key : J.Keys), Whole.proveAt routines.provers seat named (fun i => (x i, (key i).2)) = D.2.2.2 seat key := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
theorem begun_eq (tables : J.Tables) : unruledBegun tables x = Whole.begun (provers tables) x J.masters (written tables) (route x) (marks x) := rfl
set_option maxHeartbeats 1600000 in
theorem doingsOf (tables : J.Tables) : let P i := (J.site i).provider.taking (tables i); let D := doings x (fun i => (P i).tables) (fun i => (P i).troupe.best.tables) fun i => (P i).blank
    @Eq (Service J.interfaceAsRun) (Whole.beside (provers tables) J.masters (written tables) x) D.1 ∧ unruledBegun tables x = D.2.1 ∧ @Eq (RandomizedOracleAlgorithm (_ × J.Keys)) (Whole.commitAll (provers tables) J.masters (written tables) x) D.2.2.1 ∧
    ∀ seat (key : J.Keys), Whole.proveAt (provers tables) seat named (fun i => (x i, (key i).2)) = D.2.2.2 seat key := by
  refine ⟨?_, (begun_eq tables).trans ?_, ?_, fun _ _ => ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
theorem adopted (fit : routines.Fit) : let P i := (J.site i).provider.taking (adopting routines fit i)
    doings x (fun i => (routines i).tables) (fun i => (routines i).troupe.best.tables) x = doings x (fun i => (P i).tables) (fun i => (P i).troupe.best.tables) fun i => (P i).blank :=
  Troupe.doings_eq _ _ _ _ _ _ _ _ _ _ _ _ fun kit => let P := (J.site kit).provider; (P.troupe.acts_adopt (x kit) P.links P.somePlaces (2 ^ 26) (routines kit).tables P.tables (routines kit).fill P.troupe.verdict).symm
end Proof
/-- **Routines serve as tables that meet the rules everywhere**, so all statements on these two services hold of them; and tied tables are routines. -/
theorem routines_areTables (x : J.Secrets) : (∀ routines : Routines x, routines.Fit → ∃ tables : J.Tables, Tied tables x ∧ routines.unruled = unruled tables x ∧ routines.unruledBegun = unruledBegun tables x) ∧
    ∀ tables : J.Tables, Tied tables x → ∃ routines : Routines x, routines.Fit ∧ routines.unruled = unruled tables x ∧ routines.unruledBegun = unruledBegun tables x := by
  have k (routines : Routines x) (tables : J.Tables) (e : let P i := (J.site i).provider.taking (tables i)
      Proof.doings x (fun i => (routines i).tables) (fun i => (routines i).troupe.best.tables) x = Proof.doings x (fun i => (P i).tables) (fun i => (P i).troupe.best.tables) fun i => (P i).blank) :
      routines.unruled = unruled tables x ∧ routines.unruledBegun = unruledBegun tables x := by
    have a := Proof.doingsBy routines; have b := Proof.doingsOf (x := x) tables; dsimp only at a b e; rw [e] at a
    exact ⟨by rw [Routines.unruled, a.1, service_isBeside, b.1]; rfl, a.2.1.trans b.2.1.symm⟩
  exact ⟨fun routines fit => ⟨_, Proof.tiedAdopting routines fit, k _ _ (Proof.adopted routines fit)⟩, fun tables tied =>
    ⟨fun i => ⟨(tables i).1.1, (Spun.Meets.at (tables i).2.1 _).less nofun, (tables i).1.2⟩, fun i => ⟨(tables i).2.2 _ _, tied i⟩, k _ _ (Troupe.doings_eq _ _ _ _ _ _ _ _ _ _ _ _ fun _ => rfl)⟩⟩
variable (room : J.HasRoom) (standIn : J.StandIn) {others others' : J.Others} {x x' : J.Secrets}
include room
/-- **4 and 5 for kits with routines**, fixed or drawn, begun at once or at any turn, by one simulator. -/
theorem routinesServe [Lifetime] : let leak := leak (J := J.runBy others) x; let Served := Served (J := J.runBy others) x
    let Serves service error := HoldsInEveryRun (I := J.interface) service J.limits Served ∧ ZeroKnowledgeBy (simulator standIn.tables standIn.secrets) service leak J.limits error
    let Begins service error := HoldsInEveryRun (I := J.interfaceBegun) service (J.limits.begun _) (fun hash => Begun (I := Ride.Linked Unit ℕ) (Served hash)) ∧ ZeroKnowledgeBy (simulatorBegun standIn.tables standIn.secrets) service (leakBegun leak) (J.limits.begun _) error
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Serves routines.service J.error ∧ Begins routines.serviceBegun J.error) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) →
      (∀ keys, Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).unruled) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) ∧
      ∀ keys, Begins (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).unruledBegun) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have a := zeroKnowledge_oneSimulator (others := others) (x := x) room standIn; have b := zeroKnowledgeBegun_oneSimulator (others := others) (x := x) room standIn
  have renews i := ((Proof.roomBy room others).renews i).1
  refine ⟨fun routines fit => ?_, fun n routines fit => ?_⟩
  · obtain ⟨T, tied, e, e'⟩ := (routines_areTables (J := J.runBy others) x).1 routines fit
    rw [Routines.service, Routines.serviceBegun, e, e']
    exact ⟨⟨completeness tied renews, a.1 T tied⟩, completenessBegun tied renews, b.1 T tied⟩
  choose T tied e e' using fun c => (routines_areTables (J := J.runBy others) x).1 (routines c) (fit c)
  simp only [e, e']
  exact ⟨fun keys => ⟨keyed_holds (I := J.interface) keys (fun _ _ _ => id) fun c => Proof.found renews (tied c), a.2 n T keys tied⟩,
    fun keys => ⟨keyed_holds (I := J.interfaceBegun) keys (fun _ _ _ => id) fun c => Proof.foundBegun renews (tied c), b.2 n T keys tied⟩⟩
include standIn in
/-- **Kits with routines look alike** where the leaks agree. -/
theorem routinesLookAlike [Lifetime] {routines : Routines (J := J.runBy others) x} {routines' : Routines (J := J.runBy others') x'} (fit : routines.Fit ∧ routines'.Fit) :
    LookAlike (I := J.interface) routines.service routines'.service (leak (J := J.runBy others) x) (leak (J := J.runBy others') x') J.limits (J.error + J.error) :=
  ((routinesServe room standIn).1 _ fit.1).1.2.lookAlike ((routinesServe room standIn).1 _ fit.2).1.2
end KL.Final.Beside
