-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompiledManyError.lean: the error of the compiler after many checks under one commitment. A definition; statements and limits: Face/Final/FurtherIopCompileMany.
-/
import Face.TreeExtractor

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Compiler

/-- The error after q queries of the adversary and n checks, if one check makes at most so many queries. The adversary's queries pay the
error of one state each, a check pays the sum of the errors, the random string is paid once, and the collision term counts the queries of both sides.
A check is one proof at all variants of its prompt: the queries of the batch, the same at every variant, count once. -/
def Errors.compiledForMany (error : Errors) (checkQueries q n : ℕ) : ℝ≥0∞ :=
  q * error.round + n * error.total + error.string + collisionError (q + n * checkQueries)

end FlashProve.Compiler
