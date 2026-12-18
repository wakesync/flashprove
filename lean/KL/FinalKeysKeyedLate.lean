-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysKeyedLate.lean: 4 and 5 of KL/FinalKeysLate under keys. -/
import KL.FinalKeysKeyed
import KL.FinalKeysLate
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
abbrev taggedLate : Interface := proofsOnly (TaggedPlaces sets) Star.Posted ℕ
abbrev keyedLateAsRun : Interface := (taggedLate sets).as (Places sets) Star.Posted ((Tag × Bytes) × (taggedLate sets).BatchFile)
abbrev keyedLateInterface : Interface := naming (keyedLateAsRun sets)
variable {sets} (keeper : Keeper sets) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Keeper
instance : Inhabited (taggedLate sets).Package := ⟨(0, none)⟩
end Keeper
end KL.Final.Sets
