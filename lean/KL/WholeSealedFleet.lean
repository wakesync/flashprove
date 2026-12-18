-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeSealedFleet.lean: services on common masters under other frames and first bytes. After KL/SealedTroupe. -/
import KL.AfterFleet
import KL.SealedTroupe
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Fleet
open Finset FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference FlashProve.Compiler.Kits
variable {p : ℕ} [Big p] (F : Fleet p) (y : ∀ i, Names (F.C i).Mode)
/-- The same programs under other bytes. -/
def named : Fleet p := { F with C i := (F.C i).named (y i) }
abbrev face : Interface := (Ride.Linked Unit ℕ).all fun i => Option (F.C i).Mode
/-- Words on one master have one frame. -/
def Framed : Prop := ∀ i c, let o := (F.owner (F.base i c)).1; (bif c then (y i).guardFrame else (y i).frame) = bif c then (y o).guardFrame else (y o).frame
theorem stamp_named (i c) : ((F.named y).C i).stamp c = { (F.C i).stamp c with frame := bif c then (y i).guardFrame else (y i).frame } := by cases c <;> rfl
variable {F y} {blank x : F.Secrets}
theorem Tied.named (k : F.Tied x) : (F.named y).Tied x := fun i c s => by have := k i c s; cases c <;> exact this
variable (ready : F.Ready) (framed : F.Framed y)
include ready framed
theorem Ready.named : (F.named y).Ready := ⟨fun i => let ⟨a, b, c⟩ := ready.steady i; ⟨⟨a.1.named _, a.2.namedLink _⟩, PairLinks.passes_named (y i).bound (y i).guardBound b, c⟩, ready.owns,
  fun i c => let ⟨a, b, d⟩ := ready.alike i c; ⟨a, (stamp_named ..).trans (.trans (by rw [b, framed i c]; rfl) (stamp_named ..).symm), d⟩⟩
theorem masters_named (blank') : ((F.named y).sites blank).masters = (F.sites blank').masters := by
  have a := masters_eq (F := F.named y) blank (ready.named framed); simp only [stamp_named] at a
  rw [masters_eq blank' ready]; exact a
omit ready framed in
theorem same_named (i) : (∀ l c, ((F.named y).C i).points l c = (F.C i).points l c) ∧ (∀ c, ((F.named y).C i).S.plansOf ((F.named y).C i).H c = (F.C i).S.plansOf (F.C i).H c) ∧
    (∀ r c, (((F.named y).C i).room r).online c = ((F.C i).room r).online c) :=
  ⟨fun l c => by cases l <;> cases c <;> rfl, fun c => by cases c <;> rfl, fun _ c => by cases c <;> rfl⟩
end KL.Fleet
