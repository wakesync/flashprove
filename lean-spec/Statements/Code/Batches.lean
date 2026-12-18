-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Batches
import Statements.Code.Core
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K} {D : Type}

/-! **Parameters of a batch prover.** The _parameters of a batch prover_ are separated parameters for a prover (`SeparatedProverParameters`) with a chosen proof bound (`ChosenProofBound`). The chosen proof bound has at most $2^{15}$ batches, and the proof bound of the separated parameters dominates it (`ProofBound.Covers`). -/
structure BatchProverParameters (K) (T : Translator K)
    extends SeparatedProverParameters K T where
  chosen : ChosenProofBound
  covered : bound.Covers chosen ∧ chosen.batches ≤ 2 ^ 15

/-! **Specified batch provers.** For a set of secrets, the _specified batch provers_ are the batch provers (`KeyedIOP.batchProver`) of the honest provers that the prover description specifies, for the valid requests of the model class on tensors (`SpecOnTensors.IsValid`) and the chosen proof bound. -/
def BatchProverParameters.batchProvers (pp : BatchProverParameters K T)
    (secrets : Set pp.iop.Secrets) :=
  {Z | ∃ x ∈ pp.translated.provers pp.proverDescription secrets,
    Z = pp.translated.batchProver pp.onTensors.IsValid x.provers pp.chosen
        secrets}

/-! **Batches that conform to the batch shapes.** The batches of separated parameters _conform to the batch shapes_ of their length variants (`SeparatedParameters.shapes`) if the following holds. Each batch layout of the IOP corresponds to a batch layout (`BatchLayout`) for the batch shape of its length variant, and all batch layouts for these batch shapes occur. A batch layout of the IOP that is read off bytes corresponds to one with these bytes (`BatchLayout.bytes`).
The number of slots is that of the batch shape. A list of requests can form a batch if and only if both of the following hold: the corresponding batch layout admits it, and each of its requests that is well formed for the IOP is also well formed up to the length bound of the length variant (`BatchShapes.longest`).
Each length variant has slots for clients. It also has a batch layout that admits every list of requests of the following form. It has no more requests than there are slots for clients, each request at the start of a slot track is well formed up to the length bound, and all other requests have empty outputs. -/
def SeparatedParameters.FormsBatches (pp : SeparatedParameters K T) : Prop :=
  let (s, par) := (pp.onTensors, pp.shapes)
  let P := pp.iop
  let Fits (r : ClientRequest) := s.WellFormed ⟨r.prompt, r.output, 0, 0⟩
  (∃ place : ∀ p : P.BatchLayout, BatchLayout (par.shape (P.indexOf p)),
    (∀ i < par.variants, ∀ q : BatchLayout (par.shape i),
      ∃ p, P.indexOf p = i ∧ (place p).start = q.start) ∧
    (∀ i bytes, ∀ p ∈ pp.translated.batchLayout i (some bytes),
      (place p).bytes = bytes) ∧
    ∀ p : P.BatchLayout, let i := P.indexOf p
      P.maxBatchSize p = (par.shape i).slots ∧
      ∀ requests, P.Admitted p requests ↔ (place p).Admits requests ∧
        ∀ r ∈ requests, P.WellFormed (0 :: r.prompt) r.output →
          Fits r (par.longest i)) ∧
  ∀ i < par.variants, let B := par.shape i
    0 < B.usableSlots ∧ ∃ q : BatchLayout B, ∀ requests : List ClientRequest,
      requests.length ≤ B.usableSlots →
      (∀ k, ∀ r ∈ requests[k]?, if B.track ∣ k
        then Fits r (par.longest i) else r.output = []) →
      q.Admits requests

end Statements
