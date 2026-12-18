-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceShown.lean: statement 5 under keys for batches and one-time files, where a client's files are shown later. -/
import KL.FinalOnceRooms
import KL.FinalOnceKits
import KL.FinalKeyedSealedLater
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open scoped ENNReal Classical
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside} {P : Type}

/-! ## The simulators: those of 5, which make a client's file when it is shown -/
section
variable (provider : Provider setup) (step : Stamping Seal setup.Places) (kept : step.Made → List ProofFiles → P)
def Provider.openingBehind : Opening (provider.simulatorBehind step kept) Unit (Option ℕ) :=
  Afterwards.scored (Later.recast (Later.after fun made _ => Later.begun (Later.alone (provider.taggedUnder (step.bytes made) provider.tables setup.kernel.forest)) _) (Setup.addingBehind step kept))
def Provider.openingWithLinksBehind (budget) : Opening (provider.simulatorWithLinksBehind step kept budget) Unit (Option ℕ) :=
  Afterwards.graded (Later.recast (Later.after fun made => Afterwards.tabled (Afterwards.node (provider.taggedUnder (step.bytes made) provider.tables provider.trees) (provider.renewingUnder (step.bytes made) provider.tables provider.trees) budget)) (Setup.addingBehindLinked step kept))
end
def Rooms.Staff.openingBehind (staff : rooms.Staff) (step : Stamping rooms.Seal rooms.Places) (kept : step.Made → List ProofFiles → P) (budget) : Opening (staff.simulatorBehind step kept budget) (Option rooms.Places) (Option ℕ) :=
  Afterwards.named (I := { keyedTurns rooms.Places with Published := P }) (Afterwards.graded (Later.recast (Later.after fun made => Afterwards.under staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (step.bytes made))) (Rooms.addingBehindLinked step kept)))
section
variable {X : Type} (first : RandomizedOracleAlgorithm X) (bytes : X → J.Seal) (z : X → J.Stamps) (kept : X → J.interface.Published → P) (tables : J.Tables) (standIn : J.Secrets)
def Beside.lateBelow := Later.after (I := J.taggedFace) (first := first) fun y => Afterwards.fromTable (Beside.taggedFleetUnder tables (bytes y)) standIn
def Beside.openingBehind : Opening (Beside.simulatorBehind first bytes z kept tables standIn) J.interface.Mode (Option ℕ) :=
  Afterwards.named (I := J.showing P) (Afterwards.graded (Later.recast (Beside.lateBelow first bytes tables standIn) (Beside.behind bytes z kept)))
end

/-! ## Proofs -/
namespace Once.Proof
open Keyed.Proof
theorem blindStamped {Mode W S V M R} {modes : Modes (Mode × Tag) W S V} {X : Sealing modes} {N named} (k : Blind (X.recast (M := M) N named R)) (z) : Blind (X.stamped N named R z) := fun _ _ _ => blind_then (k ..)
theorem blindBehind {I : Interface} {M P P' F X : Type} {R : X → Recast I M P F} {back part same} {kept : X → P → P'} (k : ∀ x, Blind (R x)) : Blind (Recast.behind R back part same kept) := fun y => k y.1 y.2
section
variable (formed : setup.Formed) (provider : Provider setup) (step : Stamping Seal setup.Places) (kept : step.Made → List ProofFiles → P)
def goodAlone : Later.Good (provider.openingBehind step kept) fun _ _ c => (c, List.range c.length) :=
  Afterwards.scored_good ((Good.after fun made _ => .begun (alone_good _ (Afterwards.spun (setup.kernel.under (setup.names (step.bytes made)) (step.bytes made).batch.length) _ _ _ _ le_rfl))).recast (R := Setup.addingBehind step kept)
    (join := fun _ _ c => (c, List.range c.length)) (blindBehind fun _ => blindStamped (blindUnder formed _) _) fun _ _ => rfl)
def goodLinked (budget) : Later.Good (provider.openingWithLinksBehind step kept budget) fun m _ => Afterwards.joined m :=
  Afterwards.graded_good (I := { keyedTurns setup.Places with Published := P }) ((Good.after (join := fun m _ c => Option.map (fun _ => (c, List.range c.length)) m) fun made => let bytes := step.bytes made
    have k := Afterwards.spun (setup.kernel.under (setup.names bytes) bytes.batch.length) provider.planned ((provider.tables.named _).tagged _) (provider.somePlaces, someTag) provider.trees (le_max_left setup.kernel.forest _)
    Afterwards.tabled_good (Afterwards.node (provider.taggedUnder bytes provider.tables provider.trees) (provider.renewingUnder bytes provider.tables provider.trees) budget) fun r m => ⟨k r m, fun _ => k _ m⟩).recast
      (R := Setup.addingBehindLinked step kept) (blindBehind fun _ => (blindStamped (blindUnder formed _) _).withLinks _) (join' := fun m _ c => m.map fun _ => (c, List.range c.length)) fun | _, none | _, some _ => rfl)
end
def goodRooms (formed : rooms.Formed) (staff : rooms.Staff) (step : Stamping rooms.Seal rooms.Places) (kept : step.Made → List ProofFiles → P) (budget) : Later.Good (staff.openingBehind step kept budget) fun _ m c => (m, Afterwards.joined m c) :=
  Afterwards.named_good (I := { keyedTurns rooms.Places with Published := P }) (Afterwards.graded_good ((Good.after (Q := fun made => Afterwards.under staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (step.bytes made))) fun _ _ => Afterwards.under_good (Afterwards.slots staff)).recast
    (R := Rooms.addingBehindLinked step kept) (blindBehind fun _ => (blindStamped (blindRoomsUnder formed _) _).withLinks _) (join' := fun m _ c => m.map fun _ => (c, List.range c.length)) fun | _, none | _, some _ => rfl))
section
variable (formed : J.Formed) {X : Type} (first : RandomizedOracleAlgorithm X) (bytes : X → J.Seal) (z : X → J.Stamps) (kept : X → J.interface.Published → P) (tables : J.Tables) (standIn : J.Secrets)
def belowKits : Later.Good (Beside.lateBelow first bytes tables standIn) fun m _ c => m.2.map fun _ => (c, List.range c.length) :=
  Good.after fun y => Afterwards.fromTable_good (Beside.taggedFleetUnder tables (bytes y)) standIn fun i : Fin (J.last + 1) => Afterwards.slots (Beside.staff tables i)
theorem modeStamped (b : J.Seal) (u k) (m : J.keyedInterfaceAsRun.Mode) {α} (a : α) : ((Beside.stamping b u).mode k m).2.map (fun _ => a) = m.2.map fun _ => a := by
  obtain ⟨i, m⟩ := m; exact (Option.map_map ..).trans rfl
include formed in
theorem blindKits (b : J.Seal) (u) : Blind (Beside.stamping b u) := fun _ m => (blindStamped (blindRoomsUnder (formed m.1) (b.1 m.1)) _).withLinks _ _ m.2
def recastKits := (belowKits first bytes tables standIn).recast (R := Beside.behind bytes z kept) (join' := fun m _ c => m.2.map fun _ => (c, List.range c.length)) (blindBehind fun _ => blindKits formed _ _) fun k m => funext₂ fun _ _ => modeStamped _ _ k.2 m _
def goodKits : Later.Good (Beside.openingBehind first bytes z kept tables standIn) fun _ m c => (m, Afterwards.joined m.2 c) :=
  Afterwards.named_good (I := J.showing P) (Afterwards.graded_good (recastKits formed first bytes z kept tables standIn))
end
end Once.Proof
end KL.Final
