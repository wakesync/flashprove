-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Seed.lean: uniform bits, as used for the seed of a sampled request.
-/
import Face.CompilerTrees
import Face.Reply

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace FlashProve
open VerifiableInference Compiler

def uniformBits (bits : ℕ) : RandomizedOracleAlgorithm ℕ := .sample (2 ^ bits - 1) fun draw => .done draw

end FlashProve
