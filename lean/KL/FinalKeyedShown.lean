-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedShown.lean: statement 5 under keys where a client's files are shown later. After KL/FinalShown. -/
import KL.FinalKeyedKitsRoutine
import KL.LaterRecast
import KL.SealsApart
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open scoped ENNReal Classical
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside}

/-! ## Proofs -/
namespace Keyed.Proof
abbrev Blind {I : Interface} {M P F : Type} (R : Recast I M P F) : Prop := ∀ k m f, (R.file k m f).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·)
theorem blind_then {α β : Type} {P} {f : α → β} : ∀ {a : DeterministicOracleAlgorithm α}, a.asExperimentStep.AsksOnly P → (a.bind fun x => .done (f x)).asExperimentStep.AsksOnly P
  | .done _, _ => trivial
  | .query _ _, k => ⟨k.1, fun d => blind_then (k.2 d)⟩
theorem Blind.withLinks {I : Interface} {M P F : Type} {R : Recast I M P F} (k : Blind R) (L) : Blind (R.withLinks L)
  | _, some _, some (.inl _) => blind_then (k ..) | _, none, _ | _, some _, none | _, some _, some (.inr _) => trivial
end Keyed.Proof
end KL.Final
