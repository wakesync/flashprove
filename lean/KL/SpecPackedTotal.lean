-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecPackedTotal.lean: what a branch owes for completeness under any layout. -/
import KL.SpecTotal
namespace KL.Spec
open Ends
/-- The spans of n rows from number i on lie in its slot and name it. -/
def Batch.holds (B : Batch) (L : Starts) (i n : ℕ) : Prop := let u := i % B.spans + (n - 1) / 32; u < B.spans ∧ B.first L (i / B.spans % B.cards) (i / B.spans / B.cards) u = i % B.spans
/-- Texts stand at their numbers. Those that are requests have room there; the others count as none. -/
def Batch.places (B : Batch) (L : Starts) (Z : Terms) (texts : List (List ℕ × List ℕ)) : Prop :=
  ∀ i, ∀ text ∈ texts[i]?, let r := request text.1 text.2; r.Valid Z → i < B.cards * B.slots * B.spans ∧ B.holds L i (r.length + Z.question)
/-- **One filling serves all clients and bit checks.** "said" is the verdict at a number. -/
structure Branch.PacksTotal (b : Branch) (H : Branch.Honest) (said : Starts → (weights safeguard : Tensors) → List (List ℕ × List ℕ) → ℕ → ℕ) (B : Batch) (Z : Terms) (verdicts : ℕ) : Prop where
  format : ∀ w, H.Valid w → b.Format w
  once : ∀ w, H.Valid w → Fills (·.kind = .cell) fun W => Based b.onceData W → W.weights = w → b.once.Hold W
  batch : ∀ L w g texts, B.admits L → H.Valid w → H.Shaped g → B.places L Z texts → Fills (·.kind = .cell) fun W => Based (b.data ++ B.layout L) W → W.weights = w → W.guard = g → ∀ own,
    (own = 0 ∨ (∃ i, ∃ text ∈ texts[i]?, b.claim w text.1 text.2 ∧ own = (request text.1 text.2).ownAt Z B.spans i) ∨ ∃ i < B.cards * B.slots * B.spans, own = unveilOwn i (said L w g texts i)) →
    Owns Z W own → b.rules.Hold W ∧ H.promised.Hold W
  verdict : ∀ L w g texts i, said L w g texts i < verdicts
end KL.Spec
