-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
KL/SharedBatch.lean: one client in a shared batch, as an argument of the primitive of Library/ZKCP/Definitions. Definitions only.
The index is the weights; an instance is the client's prompt words, reply and slot; the witness is the other requests of the batch.
-/
import KL.IndexLift

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace VerifiableInference

/-- The other requests of a batch, each as prompt words and reply. -/
abbrev Company : Type := List (List Token × List Token)

/-- An instance: the client's prompt words and reply, and its number in the batch. -/
structure PlacedRequest where
  (prompt output : List Token)
  slot : ℕ

/-- The whole batch: the other requests, with the client's at its number. -/
def PlacedRequest.batch (x : PlacedRequest) (others : Company) : Company :=
  others.take x.slot ++ (x.prompt, x.output) :: others.drop x.slot

/-- The client has its number in this batch, and the batch is admitted. All requests carry the nonce 0. -/
def PlacedRequest.Sits (x : PlacedRequest) (admits : List ClientRequest → Prop) (others : Company) : Prop :=
  x.slot ≤ others.length ∧ admits ((x.batch others).map fun text => ⟨0, text.1, text.2⟩)
end VerifiableInference

namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) (W : S.Witnesses) (first : S.Mode) (s : S.Bare) (mode : S.Mode)

/-- The argument system of Offers.card, at a safeguard and a mode. (The three limits of the service don't enter it.) -/
abbrev ruledSystem : ArgumentSystem := (ruledBitCheck (S.bitCheckedService H W 0 0 0)).system s mode

end KL.Spun
