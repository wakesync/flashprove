-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Bar
import Statements.Core
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Verifier options.** _Verifier options_ say whether an entry point logs its steps, and may give a string, the _printed class definition_. -/
structure CallOptions where
  logging : Bool
  printedSpec : Option String

/-! **A client's batch.** A _client's batch_ consists of

- bytes for a batch layout, or none,
- a digest for the weights,
- a proof-string tuple (`ProofStrings`),
- a list of _client records_ of its requests (`KL.Entry.Own`), and
- a list of _response lines_ that the provider sent for them (`KL.Entry.Sent`). -/
structure ClientBatch where
  batchLayout : Option Bytes
  commitment : Commitment
  proof : ProofStrings
  records : List KL.Entry.Own
  sent : List KL.Entry.Sent

/-! **The request to prove for a client record.** A client record in a client's batch has a _request to prove_ (`ProofRequest`) if both of the following exist.

- A first response line with the client record's number.
- A least score number $c < 42$ that the client record permits and whose score parameters for its output (`scoreNumbers`) are those in this response line.

The request has the client record's prompt without the score (`recordPrompt`), its output, the score number $c$ and the safeguard bits of the response line. It comes with the client string and the opening in the response line. -/
def ClientBatch.request (B : ClientBatch) (r : KL.Entry.Own) :
    Option (ProofRequest × Bytes × Bytes) := do
  let line ← B.sent.find? (·.number = r.number)
  let c ← (List.range 42).find? fun c => r.listed.testBit c ∧
    scoreNumbers c r.reply.length = (line.G, line.K, line.E)
  pure (⟨(recordPrompt r c).tail, r.reply, c, line.bits⟩,
    line.receipt.toList, line.opening.toList)

end Statements
