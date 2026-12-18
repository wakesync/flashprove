-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.Published
import Proofs.Family.PublishedTwins

/-! The provers of protocols with restricted length variants. -/
noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs
open Statements
def Closed.marked (c : Closed) (marks) := @Family.Twins.restricted (intake fun _ => c) (before (fun _ => c) 0) c.prover marks
def restrictedAt (files : AuxiliaryFiles) (n : Published) : let P := ((publishedProtocols files).protocol n).iop; Set (HonestProvers P × P.Provability) :=
  {y | ∃ _ : n.Expands, ∃ x ∈ (n.built files).closed.marked n.family.restricted, y ≍ x}
/-- Narrow batches, on an IOP that is the description's. -/
def narrowOn (V : ParsedVerifierDescription) (P : HolographicProtocol) : P.Provability := fun x p requests =>
  ∃ x' p', x ≍ x' ∧ p ≍ p' ∧ Existence.Narrow V x' p' (requests.map fun r => (r.score :: r.prompt, r.output))
def narrowAt (files : AuxiliaryFiles) (n : Published) : ((publishedProtocols files).protocol n).iop.Provability := fun x p requests =>
  ∃ _ : n.Expands, narrowOn (n.built files).closed.V _ x p requests
end Proofs
