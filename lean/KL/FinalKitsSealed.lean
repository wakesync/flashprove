-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKitsSealed.lean: statements 4 and 5 for kits on one commitment to the weights, whose files are first sealed under the hash function of the game, as in 22. The limits of KL/FinalSealed‡ hold. -/
import KL.FinalWhole
import KL.SetsAnySeal
import KL.WholeSealedFleet
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
/-- The bytes of all kits, with one frame for each master. -/
def Seal (J : Beside) : Type := {bytes : Sets.Seal J.sets // ∀ kit, (bytes kit).frame = (bytes 0).frame ∧ (bytes kit).safeguardFrame = (bytes (J.keeper (J.guardOf kit))).safeguardFrame}
variable {J : Beside} (tables : J.Tables) (bytes : J.Seal) (x : J.Secrets)
abbrev troupeUnder (kit) := ((J.site kit).troupe (tables kit)).named ((J.sets kit).names (bytes.1 kit))
def partsUnder (kit) : type_of% ((J.member kit).parts (tables kit)) := let provider := (J.site kit).provider.taking (tables kit)
  ((troupeUnder tables bytes kit).node provider.links provider.somePlaces provider.blank (2 ^ 26) (J.site kit).budget).parts
abbrev proversUnder (kit) := (partsUnder tables bytes kit).node (J.site kit).budget
def writtenUnder (kit) (drawn : Fin (J.guards + 1) → _) := (troupeUnder tables bytes kit).written J.size (drawn ∘ J.master kit)
def besideUnder : Service J.interfaceAsRun := Compiler.Whole.beside (proversUnder tables bytes) J.masters (writtenUnder tables bytes) x
def scores : Labels J.interface.Mode (Option ℕ) := { Member.classes with label move := (J.member move.1).score (x _) move.2 }
def fleetUnder := (fleet tables).named fun kit : Fin (J.last + 1) => (J.sets kit).names (bytes.1 kit)
namespace Proof
theorem framed : (fleet tables).Framed fun kit : Fin (J.last + 1) => (J.sets kit).names (bytes.1 kit) := fun | i, false => (bytes.2 i).1 | i, true => (bytes.2 i).2
theorem mastersUnder (blank) : ((fleetUnder tables bytes).sites blank).masters = J.masters := (Fleet.masters_named (ready tables) (framed tables bytes) blank).trans (masters tables blank)
variable {tables x}
abbrev inner [Lifetime] (tables : J.Tables) (x : J.Secrets) : Limits J.interface.Mode := .all (fun i move requests => move.elim (requests = []) (((J.site i).provider.taking (tables i)).troupe.Fits (x i) · requests)) Lifetime.turns (2 ^ 64) (2 ^ 64)
theorem keeps [Lifetime] : ∀ m l, J.limits.admits m l → (inner tables x).admits (route x m l) (l.map ((scores x).tag (route x m l))) ∧ (⟨(route x m l).1, (J.member _).standsFor (route x m l).2⟩ : J.interface.Mode) = m
  | ⟨_, none⟩, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | ⟨i, some u⟩, l, y => let P := (J.site i).provider.taking (tables i); let m := P.pick (x i).1 (x i).2 u l
    (Rooms.Proof.picks P (x i).2 (x i).1 u l y).imp (congrArg (P.troupe.Fits (x i) m <| l.map ·) (Rooms.Proof.tag_eq _ (x i).1 _ m.2)).mpr fun e => congrArg (Sigma.mk i) (congrArg some e)
end Proof
end KL.Final.Beside
