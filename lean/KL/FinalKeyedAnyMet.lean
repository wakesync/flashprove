-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedAnyMet.lean: binding and an honest committer for any files under a key. After KL/FinalAnyMet. -/
import KL.FinalKeyedJudgeAny
namespace KL.Final.Keyed
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Final.Proof
open scoped ENNReal Classical
noncomputable section
theorem Proof.renamedForm (x : Picked) (formed : x.setup.Formed ∧ x.setup.Unlisted) : x.files.Formed ∧ x.files.Unlisted := by
  have all {S : Guarded p128} (f : S.Formed) (a b c d e) : let S' : Guarded p128 := { S with bound := a, guard := { S.guard with bound := b }, frame := c, guardFrame := d, describe := e }; S'.Formed ∧ S'.defined = S.defined :=
    ⟨⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8⟩, rfl⟩
  have v := all formed.1 x.oneTime x.safeguardOneTime x.frame x.safeguardFrame
  have e : x.files.kernel.defined = x.setup.kernel.defined := by obtain ⟨⟨⟨_, _ | _, _ | _⟩, _⟩⟩ := x <;> exact (v fun _ => []).2
  refine ⟨?_, fun i m => formed.2 i (e ▸ m)⟩
  obtain ⟨⟨⟨_, _ | _, _ | _⟩, _⟩⟩ := x <;> exact (v _).1
end
end KL.Final.Keyed
