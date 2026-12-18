-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rooms in bf16 on the same weights. -/
import Floats.Kin
import Emit.OpenTwins
namespace Readable
open Bfloat
/-- The weights' side is that of this function. -/
def Inputs.Weighed (x : Inputs) (M : Bfloat) : Prop := supported ∧
  ∃ T, x.texts = .ok T ∧ (T.modelFrame, T.modelProof, T.layout) = (stackFrame, Bfloat.modelProof x.modelFile, some (Bfloat.laidOut kinds [] oracles))
theorem Inputs.Exact.weighed {M : Bfloat} {x : Inputs} {b e n} (u : x.Exact b e n) : x.Weighed M := ⟨u.2.2.1, _, u.texts.1, rfl⟩
theorem Inputs.Weighed.same {x y : Inputs} {M M'} (u : x.Weighed M) (v : y.Weighed M') (e : M.alone = M'.alone) (f : x.modelFile = y.modelFile) :
    x.texts.map (·.weighed) = y.texts.map (·.weighed) := by
  obtain ⟨s, _, t, a⟩ := u; obtain ⟨s', _, t', a'⟩ := v; have k := Bfloat.weighed_eq e (s.trans s'.symm)
  simp only [Bfloat.weighed, Prod.mk.injEq] at k a a'; simp only [t, t', Except.map, Texts.weighed, a, a', k, f]
end Readable
