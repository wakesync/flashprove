-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherCompilerHides.lean: the compiler keeps zero knowledge, for every family whose honest provers meet the two premises Honest.Hides and Honest.Form, if no bit check is asked or the protocols have a safeguard; at a fixed string or table the names of the string's pieces must also differ.
Limits: about definitions, not programs; the two premises are not shown here. Hidden is only what differs between valid secrets with the same leak:
the protocol, with its shapes, slots and copies, is public, and the leak, which reads the secrets and all requests, the relation, the reports and the blank
secrets are the instance's. The scheduler may know the secrets, so requests, outputs and the forming of batches are not counted. The simulator programs the
random oracle; queries are classical and counted, time is not. The service shows the compiled files alone: drawn tapes, the name 0, no receipts, one release,
no links; a refused client gets its slot and seals alone. Dropped first attempts and overloaded copies are paid in full, so nothing is said beyond copies times serves batches.
This file shows no family that meets the premises:
none with several modes, slots or copies, a proof of work, a dropped attempt, a safeguard or bit checks,
and none with a copy that can be overloaded, a drop that depends on the coins or the string, a bit check over
two slots or modes, or two leaves without salt in one proof.
-/
import Hide.Twin2.Top

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Final
open VerifiableInference Compiler

variable {T : ServiceTypes} {Safeguard Verdict Report Secrets : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- **The compiler keeps zero knowledge.** Bit checks are asked only if the protocols have a safeguard. -/
theorem compilerHides {leak bounds sizes} (limits : Limits T.Mode) (hides : honest.Hides leak limits.admits bounds) (form : honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (secrets : Secrets) (valid : honest.Valid secrets) :
    ZeroKnowledgeBy honest.simulator (honest.service secrets) (leak secrets) limits
      (hidingError bounds sizes (protocol honest.first).model.copies limits.batches limits.queries) :=
  Compiler.Twin2.atAll honest limits hides form bitChecks secrets valid

end FlashProve.Final
