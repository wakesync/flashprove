-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Unlogged
import Proofs.Bridge.OnceBoxes
import Proofs.Bridge.TwinsIff
/-! The earlier statements from those of the page. -/
open Statements Statements.Bridge
theorem Back.publishedSameWeightsArgumentsAreKnowledgeSound : Surface.New.publishedSameWeightsArgumentsAreKnowledgeSound → Stated.publishedSameWeightsArgumentsAreKnowledgeSound := twinsSound_old
theorem Back.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge : Surface.New.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge → Stated.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge := (twinComplete_iff _root_.Bridge.drawnTwins).2
theorem Back.publishedSameWeightsVerifiersAreTheVerifiers : Surface.New.publishedSameWeightsVerifiersAreTheVerifiers → Stated.publishedSameWeightsVerifiersAreTheVerifiers := (twinVerifiers_iff _root_.Bridge.unlogged).2
