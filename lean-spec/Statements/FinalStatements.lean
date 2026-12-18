-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Honest
import Statements.Integers
import Statements.Placements
import Statements.SoundOnRequests
import KL.FinalSystem
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The proof of a single request.** Honest provers (`HonestProvers`) compute their commit outputs again from the random tape and the salts of the commitments (`HonestProvers.commitOutputs`), run the indexer (`HolographicProtocol.indexer`), and prove the request in a batch of its own (`HolographicProtocol.proveBatch`). The result is an index key, a proof-string tuple and the opening of the slot's safeguard bits. -/
def HonestProvers.proveAlone {P : HolographicProtocol}
    (H : HonestProvers P) (secrets : P.Secrets) (drawn : H.Tape × Salts)
    (p : P.BatchLayout) (r : ProofRequest) :
    RandomizedAlgorithm ((IndexKey × ProofStrings) × Bytes) := do
  let (ρ, own) := drawn
  let messages := [(r.score :: r.prompt, r.output)]
  let τ ← H.sampleBatchTape p
  let salts ← drawSalts 40
  let outputs ← withWorkFallback (H.commitOutputs secrets ρ none own own)
  let index := (← withWorkFallback P.indexer) p
  let (batch, readers) ← withWorkFallback (P.proveBatch p index outputs messages
    (H.onlineProver p secrets ρ none τ messages) salts)
  let (slotString, opening) := readers 0
  pure ((index.key, { publishedStrings none outputs with batch, slotString }),
    opening)

end Statements
