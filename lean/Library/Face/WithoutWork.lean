-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/WithoutWork.lean: a protocol with the proofs of work left out of all its proofs.
-/
import Face.Work

set_option autoImplicit false

namespace FlashProve.Compiler

variable {Name Secret Weights Safeguard Verdict : Type}

/-- The same commitment, but its one-time proof asks for no proof of work. -/
def Committed.withoutWork (part : Committed Name Secret) : Committed Name Secret :=
  { part with rounds := fun string options => (part.rounds string options).withoutWork }

/-- The same protocol, but no proof asks for a proof of work (Rounds.withoutWork). All else stays: the commitments, the tosses, the tests and
what a client and a bit check read. -/
def Protocol.withoutWork (protocol : Protocol Weights Safeguard Verdict) : Protocol Weights Safeguard Verdict :=
  { protocol with
    model := protocol.model.withoutWork
    safeguard := protocol.safeguard.map (·.withoutWork)
    rounds := fun string options data data' => (protocol.rounds string options data data').withoutWork }

end FlashProve.Compiler
