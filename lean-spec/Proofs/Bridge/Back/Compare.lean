-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.CompareLemmas
/-! The earlier statements from those of the page. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Statements Statements.Bridge.Compare
theorem Back.publishedArgumentsMeetOlderNotion : Surface.New.publishedArgumentsMeetOlderNotion → Stated.publishedArgumentsMeetOlderNotion := new_commits.1
/-- The earlier statement (stated_iff) names the next token and the layouts by fields of the black box, which the page's types lack: here they exist. -/
theorem Back.publishedExactScoresMeetFirstNotion (h : Surface.New.publishedExactScoresMeetFirstNotion) (files) (n : Published) :
    let P := (publishedProtocols files).protocol n
    ∃ nextToken : P.iop.Weights → List Token → Option Token, ∀ x ∈ P.provers, ∃ layout, ∀ score, 7 ∣ score → (∃ y r, P.IsValid y r ∧ r.score = score) → ∀ g,
      First P n.claim.bound.batches x nextToken layout score g := by
  obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto n; exact (firsts_iff _ n.spec_eq n.batches_eq).1 (h files n)
