-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Steps
import Proofs.Earlier.Honest
import Proofs.Earlier.SoundOnRequests
import Proofs.Earlier.Stable
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Binding and soundness on digests.** Let $\mathcal E$ and $\mathcal E'$ map a digest and a query log to weights and to a safeguard, or to nothing. A protocol is _binding and sound on digests_ with these extractors and error $\varepsilon$ if, after all keys are made (`HolographicProtocol.makeKeys`) and digests $C$ and $C'$ are named, three checks are rarely fooled (`RarelyFooledAfter`). Openings aren't among them (`BindsWith`).
A commit string passes for $C$, or for $C'$ (`Encoding.passes`), and nothing is extracted from it.
A request passes all checks (`HolographicProtocol.checkAll`) with any strings of a proof, with or without links and under any keys, and doesn't hold (`HolographicProtocol.Holds`) for the extracted secrets at the proof's batch layout. -/
def HolographicProtocol.SoundOnDigests (P : HolographicProtocol)
    (extractor : Commitment → Trace → Option P.Weights)
    (extractor' : Commitment → Trace → Option P.Safeguard)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  let Rarely {Answer} := RarelyFooledAfter (Answer := Answer)
    (Named := Commitment × Commitment) P.makeKeys.toRandomized ε
  Rarely (fun (C, _) => P.weights.passes false P.drawString C)
    (fun (C, _) Q _ => extractor C Q = none) ∧
  Rarely (fun (_, C') => P.safeguard.passes true P.drawString C')
    (fun (_, C') Q _ => extractor' C' Q = none) ∧
  Rarely (fun (C, C') (r, π, opening) =>
      decides (P.checkAll C C' r π opening))
    fun (C, C') Q (r, π, _) => ¬ ∃ w ∈ extractor C Q,
      ∃ g ∈ extractor' C' Q, P.Holds π.1 w g r

end Statements
