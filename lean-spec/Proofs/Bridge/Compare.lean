-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.CompareLemmas
import Proofs.Family.PublishedGamesTwinsCompare
/-! The comparisons with earlier notions. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Statements Statements.Bridge.Compare
theorem Bridge.publishedArgumentsMeetOlderNotion : delta% Surface.New.publishedArgumentsMeetOlderNotion :=
  new_commits.2 Bridged.publishedArgumentsMeetOlderNotion
theorem Bridge.publishedExactScoresMeetFirstNotion : delta% Surface.New.publishedExactScoresMeetFirstNotion := fun files n =>
  (firsts_iff _ n.spec_eq n.batches_eq).2 ⟨_, fun x m => ⟨_, fun c a b g => stated_iff.1 Bridged.publishedExactScoresMeetFirstNotion files n.old c a b g x m⟩⟩
