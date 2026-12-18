-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.BatchNames
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The error of the setup.** The _error of the setup_ is $3 / (5 \cdot 2^{125})$. -/
def setupError : ℝ≥0∞ := 3 / 5 / 2 ^ 125

/-! **Given random strings.** For a function $s$ from bit strings to digests, this hash override (`DeterministicAlgorithm.underOverride`) answers the queries with tag $11$ (`tagged`) by $s$, and all others by the hash function. So $s$ gives the random string of every protocol (`HolographicProtocol.drawString`). -/
def givenStrings (s : Hash) (input : BitString) :
    DeterministicAlgorithm Digest :=
  if ∃ name, digestOf (tagged 11 name) = .query input .done
  then .done (s input) else .query input .done

end Statements
