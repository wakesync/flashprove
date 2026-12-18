-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Noise.lean. -/
import Statements.Digests

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.hashInputsMissNoiseInputs : Prop :=
  ∀ (x : Bytes),
    ∃ y ∈ [x, x ++ List.replicate 41 0 ++ [64]],
      concreteHash x = littleEndian 32 (number (KL.Eval.blake2b y)) ∧
      ¬ (y.length = 41 ∧ y.getLast? = some 64)

end Statements.Surface
