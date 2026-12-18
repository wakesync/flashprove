-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Watching
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Commitment schemes.** Let sets of _commit keys_, of commitments and of _commit proofs_ be given. A _commitment scheme_ for a set of secrets has a set of _openings_ and two deterministic oracle algorithms (`DeterministicAlgorithm`). Under a commit key, the first decides whether a secret and an opening open a commitment, and the second, the _commit verifier_, decides on a commitment and a commit proof. -/
structure CommitmentScheme (Secret Key Commitment Proof : Type) where
  Opening : Type
  opens : Key → Commitment → Secret → Opening → DeterministicAlgorithm Bool
  verify : Key → Commitment → Proof → DeterministicAlgorithm Bool

end Statements
