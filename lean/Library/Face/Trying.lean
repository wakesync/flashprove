-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Trying.lean: the bit check of a client that tries several variants of its prompt, as a client tries the claims at a mode with classes: its check
accepts where the bit check accepts at some variant; the bit check's reading is unchanged.
-/
import Face.CompilerTrees
import Face.Score

set_option autoImplicit false

namespace VerifiableInference

/-- Whether some check of the list accepts: the checks run in turn and stop at the first yes. -/
def anyAccepts : List (DeterministicOracleAlgorithm Bool) → DeterministicOracleAlgorithm Bool
  | [] => .done false
  | check :: rest => check.bind fun accepted => if accepted then .done true else anyAccepts rest

/-- **The bit check of a client that tries**: its check accepts where the bit check accepts at some variant of the prompt, the
variants tried in turn. The bit check's reading is unchanged. -/
def BitCheck.trying {Announced : Type} (bitCheck : BitCheck Announced) (variants : List Token → List (List Token)) : BitCheck Announced :=
  { bitCheck with
    check := fun commitments prompt output files =>
      anyAccepts ((variants prompt).map fun variant => bitCheck.check commitments variant output files) }

end VerifiableInference
