-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedKept.lean: the form of kept kits. -/
import KL.FinalKeyedSets
namespace KL.Final
open KL.Klv KL.Visit KL.ByName FlashProve FlashProve.Compiler VerifiableInference HashCore.Game
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)}
/-- **Kept kits have the form** if each room has it. -/
theorem AllFormed.ofKept (kept : Kept sets) (each : ∀ kit room, ((sets kit).setup room).Formed ∧ ((sets kit).setup room).Unlisted) : AllFormed sets := fun kit room =>
  let ⟨_, _, apart⟩ := id kept
  have k i r := PublicFiles.Indexed.of ((sets i).setup r).accepted (each i r).1 (each i r).2
  ⟨(each ..).1, fun kit' room' e => PublicFiles.sameIndex_of_frame (k ..) (k ..) ⟨kept.named .., kept.named ..⟩ e (Bridge.Tie.index_apart apart (fun _ m => ⟨kit, room, m⟩) fun _ m => ⟨kit', room', m⟩)⟩
end Sets
end KL.Final
