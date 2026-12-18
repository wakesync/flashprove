-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalTwoPartyKits.lean: KL/FinalTwoParty‡ for kits, rings and groups beside twins. -/
import KL.AskKits
import KL.FinalKeyedSealedRooms
import KL.FinalKeyedDrawn
import KL.FinalKeyedKitsRoutine
import KL.FinalRingKeyed
import KL.KeyedRooms
import KL.FinalTwinGroup
noncomputable section
namespace KL.Final
open KL.Klv KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace TwoParty.Proof
theorem pairedAll {n} {M : Fin n → Type} {A B : Type} {leak : ∀ i, VerifiableInference.Batch (M i) → PMF (Option A × Option B)} (k : ∀ i, OwnSlot.Paired (leak i)) : OwnSlot.Paired (leakOfAll leak) := fun b => k b.mode.1 _
theorem fewerParts {I : Interface} {A B} {S : ServiceSimulator I A B} {s leak ε} {limits : Limits I.Mode} {parts} (le : parts ≤ limits.parts) (k : ZeroKnowledgeBy S s leak limits ε) : ZeroKnowledgeBy S s leak { limits with parts } ε :=
  fun run => k ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl le, run.few⟩
end TwoParty.Proof
end KL.Final
