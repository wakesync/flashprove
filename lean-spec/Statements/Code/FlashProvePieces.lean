-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EntryMore
set_option autoImplicit false
namespace Statements

/-! **The call that cuts a piece.** This is the implementation's call on a record with the given prompt and reply. It returns the prompt, the reply, the seed as a number and the temperature. -/
def cutRequest (first length k : ℕ) (prompt reply : List ℕ) :
    Option (List ℕ × List ℕ × ℕ × ℕ) :=
  (KL.Entry.Own.piece
    { number := 0, temperature := 0, seed := .empty, prompt, reply }
    first length k).map fun x =>
    (x.prompt, x.reply, Nat.ofDigits (2 ^ 32) x.words, x.temperature)

end Statements
