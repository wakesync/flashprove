-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Digests
import Proofs.Bridge.Noise

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Hash inputs aren't inputs of the sampling noise.** Let $x$ be a byte string, and $x^+$ the string $x$ followed by $41$ zero bytes and the byte $64$. The concrete hash of $x$ (`concreteHash`) is the first $32$ bytes of the BLAKE2b digest (`KL.Eval.blake2b`) of some $y \in \{x, x^+\}$ that isn't a string of $41$ bytes with last byte $64$, the form of the inputs from which noise numbers are computed (`KL.Eval.noiseNumber`). -/
theorem hashInputsMissNoiseInputs (x : Bytes) :
    ∃ y ∈ [x, x ++ List.replicate 41 0 ++ [64]],
      concreteHash x = littleEndian 32 (number (KL.Eval.blake2b y)) ∧
      ¬ (y.length = 41 ∧ y.getLast? = some 64) := by
  with_reducible_and_instances exact @Bridge.hashInputsMissNoiseInputs x

end Statements.Surface
