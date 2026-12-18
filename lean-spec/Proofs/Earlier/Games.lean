-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.ManyProofs
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Games between an adversary and a verifier.** In a _game_, a committer returns commitments, and then an adaptive adversary (`AdaptiveAdversary`) sends messages. A game consists of an algorithm that replies to a message under given commitments, and of a condition under which the adversary _wins_. This depends on the commitments, the committer's query log, and the list of messages with their replies. -/
structure Game where
  (Commitments Message Reply : Type)
  replyTo : Commitments → Message → DeterministicAlgorithm Reply
  Wins : Commitments → Trace → List (Message × Reply) → Prop

end Statements
