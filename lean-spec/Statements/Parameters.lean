-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Protocol
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Request limits.** _Request limits_ consist of a vocabulary size, a maximum length and possibly a first token. A decoded request (`DecodedRequest`) _respects_ them if the following conditions hold.

- Its prompt has at least one token, its output isn't empty, and its temperature is at most $320$, in units of $1/256$.
- Its token sequence has at most the maximum length, all its tokens are below the vocabulary size, and it begins with the first token if there is one. -/
def DecodedRequest.Fits (r : DecodedRequest) (tokens longest : ℕ)
    (firstToken : Option Token) : Prop :=
  r.temperature ≤ 320 ∧
    0 < r.promptLength ∧ r.promptLength < r.text.length ∧
    r.text.length ≤ longest ∧
    (∀ token ∈ r.text, token < tokens) ∧
    ∀ token ∈ firstToken, r.text.head? = some token

end Statements
