-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedKitsSealed.lean: statements 4 and 5 for kits whose files are first sealed under the hash function of the game, under keys. After KL/FinalKeyedKits and KL/FinalOwnKitsSealed. -/
import KL.FinalKeyedKitsRoutine
import KL.FinalKeyedSealedRooms
import KL.FinalOwnKitsSealed
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Final.Beside
variable {J : Beside}
def noBytes (J : Beside) : J.Seal := ⟨fun kit => (J.sets kit).noBytes, fun _ => ⟨rfl, rfl⟩⟩
section
variable (tables : J.Tables) (bytes : J.Seal) (x : J.Secrets)
abbrev namesTagged (kit) := (J.site kit).rooms.namesTagged (bytes.1 kit)
abbrev taggedUnder (kit) := (staff tables kit).tagged.best.named (namesTagged bytes kit)
def taggedPartsUnder (kit) : type_of% (taggedParts tables kit) := let own := staff tables kit
  ((taggedUnder tables bytes kit).node own.links own.someTagged own.blank (2 ^ 26) (J.site kit).budget).parts
abbrev taggedProversUnder (kit) := (taggedPartsUnder tables bytes kit).node (J.site kit).budget
def taggedBesideUnder : Service (taggedFleet tables).face := Compiler.Whole.beside (taggedProversUnder tables bytes) J.masters (writtenUnder tables bytes) x
def taggedFleetUnder := (taggedFleet tables).named fun kit : Fin (J.last + 1) => namesTagged bytes kit
end
namespace Routines
variable {x : J.Secrets} (routines : Routines x) (bytes : J.Seal)
def taggedPartsUnder (kit) : type_of% (routines.taggedParts kit) := let own := (J.site kit).provider.toStaff
  (((routines kit).tagged.best.named (namesTagged bytes kit)).node own.links own.someTagged (x kit) (2 ^ 26) (J.site kit).budget).parts
def besideTagged := Whole.beside (fun kit => (routines.taggedPartsUnder bytes kit).node (J.site kit).budget) J.masters (routines.writtenUnder bytes) x
end Routines
namespace Proof
section
variable {x : J.Secrets} (routines : Routines x) (bytes : J.Seal)
abbrev taggedDoingsUnder (x : J.Secrets) (W t blank) := let C kit := (J.site kit).provider.toStaff.tagged.named (namesTagged bytes kit)
  Troupe.doings C x (J.site · |>.budget) J.masters (fun kit drawn => (C kit).written J.size (drawn ∘ J.master kit)) (fun move _ => move) (fun _ => { Member.classes with label _ _ := none }) Prod.mk
    (Troupe.sides C (J.site · |>.provider.links) (J.site · |>.provider.toStaff.someTagged) W t blank)
set_option maxHeartbeats 1600000 in
theorem taggedByUnder : routines.besideTagged bytes = (taggedDoingsUnder bytes x (fun i => (routines i).tables.named _) (fun i => (routines i).tagged.best.tables) x).1 := by computes
set_option maxHeartbeats 1600000 in
theorem taggedOfUnder (tables : J.Tables) : taggedBesideUnder tables bytes x = (taggedDoingsUnder bytes x (fun i => (staff tables i).tables.named _) (fun i => (staff tables i).tagged.best.tables) fun i => (staff tables i).blank).1 := by computes
set_option maxHeartbeats 1600000 in
theorem taggedAdoptedUnder (fit : routines.Fit) : let P := staff (adopting routines fit)
    taggedDoingsUnder bytes x (fun i => (routines i).tables.named _) (fun i => (routines i).tagged.best.tables) x = taggedDoingsUnder bytes x (fun i => (P i).tables.named _) (fun i => (P i).tagged.best.tables) fun i => (P i).blank :=
  Troupe.doings_eq _ _ _ _ _ _ _ _ _ _ _ _ fun kit => let P := (J.site kit).provider.toStaff
    (P.tagged.actsUnder _ (x kit) P.links P.someTagged (2 ^ 26) (routines kit).tables P.tables fun s m => (routines kit).fill s ⟨m.1, m.2.1⟩).symm
theorem sameTagged (fit : routines.Fit) : routines.besideTagged bytes = taggedBesideUnder (adopting routines fit) bytes x :=
  (taggedByUnder routines bytes).trans ((congrArg Prod.fst (taggedAdoptedUnder routines bytes fit)).trans (taggedOfUnder bytes _).symm)
end
variable (tables : J.Tables) (bytes : J.Seal) (x : J.Secrets)
theorem framedTagged : (taggedFleet tables).Framed fun kit : Fin (J.last + 1) => namesTagged bytes kit := fun | i, false => (bytes.2 i).1 | i, true => (bytes.2 i).2
variable (formed : J.Formed)
include formed
theorem taggedMastersUnder (blank) : ((taggedFleetUnder tables bytes).sites blank).masters = J.masters := (Fleet.masters_named (taggedReady tables formed) (framedTagged tables bytes) blank).trans (taggedMasters tables formed blank)
set_option maxHeartbeats 800000 in
theorem taggedSites : taggedBesideUnder tables bytes x = ((taggedFleetUnder tables bytes).sites fun i : Fin (J.last + 1) => (staff tables i).blank).service x := by
  rw [taggedBesideUnder, ← taggedMastersUnder tables bytes formed fun i : Fin (J.last + 1) => (staff tables i).blank]; computes
end Proof
end Final.Beside
end KL
