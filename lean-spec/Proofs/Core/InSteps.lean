-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Slot
import Proofs.Goals.CoreComplete

open Statements Proofs.Core

theorem Proved.checkAllInSteps : delta% Statements.Goal.checkAllInSteps := by
  intro P h C C' r p key π opening
  by_cases e : π.safeguardCommitment = C'
  · subst e
    exact checkAll_steps.trans (and_iff_right rfl).symm
  · exact iff_of_false (fun k => e (checkAll_iff.1 k).2.1) fun k => e k.1
