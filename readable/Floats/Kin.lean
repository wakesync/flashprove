-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights' side in bf16 reads neither batch nor prompt. -/
import Floats.KeyKinds
import Consts.Quote
noncomputable section
namespace Readable.Bfloat
open Direct
@[reducible] def alone (M : Bfloat) : Bfloat :=
  { M with slots := 0, spans := 0, atOnce := 0, unshown := [], packed := false, terms.rows := 0, terms.shut := 0, terms.prompted := none }
def weighed [Bfloat] := (stackFrame, modelProof, laidOut kinds [] oracles, fun w => Dy.whole.Format (weightsIn w))
theorem weighed_eq {M M' : Bfloat} (e : M.alone = M'.alone) (s : @supported M = @supported M') : @weighed M = @weighed M' := by
  obtain ⟨_, ⟨⟨⟩, _⟩, _⟩ := M; obtain ⟨_, ⟨⟨⟩, _⟩, _⟩ := M'; cases e
  unfold weighed modelProof Format.floats; rw [s]; kern
end Readable.Bfloat
