-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalIndexed.lean: the system under a key is the compile of an oracle proof with an index, which is sound round by round. -/
import KL.IopIndexedSound
import KL.IopIndexedCounts
import KL.IopIndexedComplete
import KL.FinalKeyedServe
import KL.FinalKeyedMore
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace PublicFiles
variable (files : PublicFiles)
/-- What the compiler of KL/IopIndexed makes of the oracle proof with an index. -/
def compiled := files.indexedLayout.sealing files.kernel.bareKinds id
end PublicFiles
/-- **For one setup these are the compiler's output**: protocols and sealing, system, both bit checks, commitments and extractors, and what a provider or a simulator adds. -/
theorem keyed_isCompiled (setup : Setup) : let modes := setup.indexedLayout.modes setup.kernel.bareKinds id; let kinds := setup.indexedLayout.kinds setup.kernel.bareKinds id
    (modes = setup.tagged ∧ setup.compiled = setup.sealing) ∧
    (∀ prover : setup.KeyedProver, setup.keyedSystem prover = (setup.compiled.system (fun weights prompt => setup.nextToken weights prompt.tail) prover.1 prover.2).underRule endRule) ∧
    (setup.keyedBitCheck = (setup.compiled.bitCheck false).underRule endRule ∧ setup.keyedBitCheckSome = (setup.compiled.bitCheckSome false).underRule endRule) ∧
    ((modes.model, modes.safeguard) = (setup.protocols.model, setup.protocols.safeguard) ∧
      setup.extractor = Iop.Family.extractor (T := kinds) setup.indexedIop.direct setup.indexedLayout.toFamilyLayout ∧ setup.safeguardExtractor = Iop.Family.safeguardExtractor (T := kinds) setup.indexedIop.direct setup.indexedLayout.toFamilyLayout) ∧
    setup.adding = setup.compiled.recast ⟨_, setup.indexedLayout.make (Proof.facts setup).2.1.some, fun made _ => made⟩ (.refl _) ℕ := by
  have e : setup.compiled = setup.sealing := (Guarded.indexed_eq ..).2.2
  refine ⟨⟨rfl, e⟩, fun _ => ?_, ⟨?_, ?_⟩, ⟨rfl, rfl, rfl⟩, ?_⟩ <;> rw [e] <;> rfl
end KL.Final
