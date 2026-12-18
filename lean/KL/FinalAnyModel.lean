-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyModel.lean: files that the prover brings under one commitment have one model block. -/
import KL.FinalAny
import Language.DecodeFacts
namespace KL.Final
open KL.Klv KL.Bridge FlashProve VerifiableInference
/-- **Under one commitment the texts of all brought files have one model block.** -/
theorem anyFiles_oneModel (one other : Picked) {commitment log} : ∀ weights ∈ one.weights commitment log, ∀ weights' ∈ other.weights commitment log,
    ∀ text ∈ one.statement, ∀ text' ∈ other.statement, Dsl.modelText text = Dsl.modelText text' := by
  intro w a v b text m text' m'
  have e := anyFiles_oneModelPart one other w a v b _ (by rw [Picked.modelPart, m]; rfl) _ (by rw [Picked.modelPart, m']; rfl)
  obtain ⟨_, _, r⟩ := one.read; obtain ⟨_, _, r'⟩ := other.read; rw [show one.statement = _ from m] at r; rw [show other.statement = _ from m'] at r'
  rw [(Proof.keyedText r).1, (Proof.keyedText r').1]; exact e
end KL.Final
