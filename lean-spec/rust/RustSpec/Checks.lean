-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Core
import FV.Given
set_option autoImplicit false
namespace Statements
open Quick.Run (L)
open FV (file)
open fv.files (Committed)

/-! **The proof-string tuple in the Rust's arguments.** Let $C$ and $C'$ be commitments with proof strings (`fv.files.Committed`), and let $B$ be a batch (`fv.files.Batch`). The shared proof strings (`fv.files.Batch.shared`), the link proofs and the commitment of $C'$ form a proof-string tuple (`ProofStrings`). -/
def stringsOf (weights safeguard : Committed) (batch : fv.files.Batch) :
    ProofStrings :=
  let files := batch.shared weights safeguard
  let link (c : Committed) := c.link.map fun v => L (file v)
  { weights := { commitString := L files.weights, copy := L files.names
                 link := link weights }
    safeguard := { commitString := L files.guardWeights
                   copy := L files.guardNames
                   link := link safeguard }
    safeguardCommitment := safeguard.commitment
    batch := L files.batch, slotString := [] }

/-! **The requests of a batch.** Each client entry of a batch (`fv.files.Batch`) defines a request to prove (`ProofRequest`), with a receipt and an opening. The score is the first number of the entry's prompt, or $0$ if there is none, and the prompt is the rest. -/
def requestsOf (batch : fv.files.Batch) :
    List (ProofRequest × Bytes × Bytes) :=
  batch.clients.val.map fun c =>
    let ⟨words, output, bits⟩ := c.request
    ({ score := words.headD 0, prompt := words.tail, output, bits },
      L (file c.receipt), L (file c.opening))

/-! **Passing the checks of STATEMENTS.html.** Take separated parameters (`SeparatedParameters`) and the number $i$ of a length variant. Let $C$ and $C'$ be commitments with proof strings (`fv.files.Committed`), and let $B$ be a batch (`fv.files.Batch`).
We say that $(C, C', B)$ _passes the checks_ at $i$ if the full request check with BLAKE2b (`KeyedIOP.answer`) decides yes on the requests of all client entries of $B$ (`requestsOf`). It runs on the proof-string tuple of $(C, C', B)$ (`stringsOf`), under the commitment of $C$ and the published domain separators (`SeparatedParameters.published`), at the batch layout of $B$. If $B$ has none, the empty string may stand for it (`fv.files.Batch.places`). -/
def PassesChecks {K T} (pp : SeparatedParameters K T) (i : ℕ)
    (weights safeguard : Committed) (batch : fv.files.Batch) :
    Prop :=
  ∃ layout ∈ [batch.layout.map file, some batch.places],
    pp.published.translated.answer i (layout.map L)
        weights.commitment (stringsOf weights safeguard batch)
        (requestsOf batch) =
      (requestsOf batch).map fun _ => true

end Statements
