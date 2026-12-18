-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysLate.lean: definitions and steps under 4 and 5 of KL/FinalKeysMany when each safeguard is committed at the first batch of its kit. -/
import KL.FinalKeysMany
import KL.KeysLate
noncomputable section
theorem KL.Band.late {p} [Big p] {B : Band p} {admits x limits e} {told : VerifiableInference.Batch (B.shade admits).Mode → _} (k : ((B.real admits).service x).world.SimulatedBy (B.shade admits).simulator (fun b => PMF.pure (told b)) limits e) :
    ((B.real admits).lateService x).world.SimulatedBy (B.shade admits).lateSimulator (fun b => PMF.pure (told b)) limits e :=
  FlashProve.Compiler.Keys.late_simulated (K := B.real admits) x (FlashProve.Compiler.Keys.simulated_late (K := B.shade admits) (W := ((B.real admits).service x).world) k)
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The start posts the ID and two files of the weights' commitment alone. -/
abbrev lateAsRun : Interface := proofsOnly (Places sets) Star.Posted ℕ
variable {sets} (keeper : Keeper sets) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Keeper
instance : Inhabited (lateAsRun sets).Package := ⟨(0, none)⟩
end Keeper
end KL.Final.Sets
