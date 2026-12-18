-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedCompare
import Proofs.Family.PublishedGamesBridge
import Proofs.Stated.PublishedGamesTwinsCompare

/-! The comparisons with earlier notions, from their earlier forms. -/

open Proofs.Games2 Statements

theorem Bridged.publishedArgumentsMeetOlderNotion : delta% Stated.publishedArgumentsMeetOlderNotion := fun files n =>
  let ⟨E, E', a, b, k⟩ := Bridged.publishedProtocolsAreCommitAndProve files n; ⟨E, E', bindsTo a, bindsTo b, k⟩
theorem Bridged.publishedExactScoresMeetFirstNotion : delta% Stated.publishedExactScoresMeetFirstNotion := Bridged.publishedExactScoresMeetFirstVersion
