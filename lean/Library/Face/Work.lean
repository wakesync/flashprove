-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Work.lean: how much proof of work a verifier asks for, and the same verifier without it.
-/
import Face.RoundForm

set_option autoImplicit false

namespace FlashProve.Compiler

variable {Name α : Type}

/-- On every path, each proof of work has between 1 and so many bits, and a toss follows it. At 0 bits none occurs. -/
def Rounds.WorkAtMost (bits : ℕ) : Rounds Name α → Prop
  | .accept _ | .reject => True
  | .message _ next | .coins _ next | .draw _ next | .query _ _ _ next => ∀ move, (next move).WorkAtMost bits
  | .oracle _ _ next => next.WorkAtMost bits
  | .work own next => 1 ≤ own ∧ own ≤ bits ∧ next.Tosses ∧ next.WorkAtMost bits

/-- The same rounds with the proofs of work left out. -/
def Rounds.withoutWork : Rounds Name α → Rounds Name α
  | .accept result => .accept result
  | .reject => .reject
  | .message length next => .message length fun message => (next message).withoutWork
  | .oracle name shape next => .oracle name shape next.withoutWork
  | .coins count next => .coins count fun coins => (next coins).withoutWork
  | .draw cells next => .draw cells fun values => (next values).withoutWork
  | .query names places marked next => .query names places marked fun found => (next found).withoutWork
  | .work _ next => next.withoutWork

end FlashProve.Compiler
