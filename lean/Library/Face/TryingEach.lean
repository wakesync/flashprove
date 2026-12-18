-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/TryingEach.lean: a check of a proof at several variants of the prompt, as a client of the score tries
the claims (Face/Trying).
-/
import Face.Score
import Face.CompilerTrees

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace VerifiableInference

/-- A check run at each variant in turn: each variant with its decision. -/
def checkEach (check : List Token → DeterministicOracleAlgorithm Bool) :
    List (List Token) → DeterministicOracleAlgorithm (List (List Token × Bool))
  | [] => .done []
  | prompt :: rest => check prompt >>= fun accepted => checkEach check rest >>= fun others => .done ((prompt, accepted) :: others)

end VerifiableInference
