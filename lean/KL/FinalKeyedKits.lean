-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedKits.lean: statements 4 and 5 for several kits on one commitment to the weights, under keys. -/
import KL.FinalKeyedRooms
import KL.FinalOwnKits
import KL.RecastAll
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- A bit check comes with its batch's file. -/
def keyedPart : (keyedTurns Unit).BatchFile → (Ride.Linked Unit ℕ).Part → (Ride.Linked Unit ℕ).Part
  | some (.inl file) => fun part => (file.2.1, part.2)
  | _ => id
variable (J : Beside)
/-- The rooms of all kits have the form that keys ask. -/
def Formed : Prop := ∀ kit, (J.site kit).rooms.Formed
abbrev keyedInterfaceAsRun : Interface := (keyedTurns Unit).all fun kit => Option (J.member kit).Places
/-- A batch's file names the places that proved it, and has the tag and the seal of its index. -/
abbrev keyedInterface : Interface := naming J.keyedInterfaceAsRun
abbrev Tagged (kit : Fin (J.last + 1)) : Type := Σ room, ((J.site kit).rooms.setup room).Places × Tag
/-- Each kit makes the indexes of its rooms at the start, and adds their openings to the files of its batches. -/
def adding : Recast ((Ride.Linked Unit ℕ).all fun kit => Option (J.Tagged kit)) J.interface.Mode J.interface.Published J.keyedInterfaceAsRun.BatchFile :=
  Recast.all (I := Ride.Linked Unit ℕ) (fun kit => (J.site kit).rooms.adding.withLinks _) keyedPart
def keyedError [Lifetime] : ℝ≥0∞ := (J.copies + 1) * (9 * Lifetime.turns) / 2 ^ 160
variable {J} (tables : J.Tables) (x : J.Secrets)
abbrev staff (kit) := ((J.site kit).provider.taking (tables kit)).toStaff
def taggedFleet : Fleet p128 := { fleet tables with C kit := (staff tables kit).tagged.best, first kit := (staff tables kit).someTagged }
def taggedParts (kit) : Star.Parts (J.Tagged kit) (J.member kit).Secrets ((J.member kit).base.kernel.Both ((J.member kit).footing (tables kit)).planned × Salts) ℕ := let own := staff tables kit
  (own.tagged.best.node own.links own.someTagged own.blank (2 ^ 26) (J.site kit).budget).parts
namespace Proof
variable (formed : J.Formed)
include formed
theorem taggedReady : (taggedFleet tables).Ready :=
  ⟨fun i => ⟨Keyed.Proof.steady (formed i) (staff tables i), (Rooms.Proof.steady (staff tables i)).2⟩, (ready tables).2, (ready tables).3⟩
theorem taggedMasters (blank) : ((taggedFleet tables).sites blank).masters = J.masters :=
  (Fleet.masters_eq _ (taggedReady tables formed)).trans ((Fleet.masters_eq (F := fleet tables) blank (ready tables)).symm.trans (masters tables blank))
abbrev taggedLimits [Lifetime] (q : ℕ) : Limits (Σ i, Option (J.Tagged i)) := .all (fun i move requests => move.elim (requests = []) ((staff tables i).tagged.Fits (x i) · requests)) Lifetime.turns q (2 ^ 64)
variable {tables x}
variable {others : J.Others}
omit formed in
theorem fewKits (room : J.HasRoom) : J.last + 1 ≤ 2 ^ 16 := le_trans (le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum Finset.univ _ 1 fun _ _ => Nat.succ_pos _)) room.few
end Proof
end KL.Final.Beside
