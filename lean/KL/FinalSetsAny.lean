-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSetsAny.lean: statement 22 for kits on one commitment to the weights. Each proof brings the bytes of its files, and one extractor serves all kits. After KL/FinalAny. -/
import KL.SetsAnySeal
import KL.SetsMove
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The files of a room of a kit, with any bytes in the places that hold digests. -/
structure Brought {most : ℕ} {kinds : Fin (most + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) extends Picked where
  kit : Fin (most + 1)
  room : (sets kit).Room
  isRoom : setup = (sets kit).setup room
variable {sets} in
def Weights.under (weights : Weights sets) (brought : Brought sets) : brought.files.Weights := let own : brought.setup.Weights := brought.isRoom ▸ (weights.1 brought.kit).at brought.room; own
variable {sets} (one : OneFrame sets)
theorem Proof.under (w : Weights sets) (x : Brought sets) : (w.under x).1 = (w.1 x.kit).1 := by obtain ⟨⟨_, _⟩, _, _, ⟨⟩⟩ := x; rfl
end KL.Final.Sets
