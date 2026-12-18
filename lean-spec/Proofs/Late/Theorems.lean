-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Late.Files
import Proofs.Late.Gives
import Proofs.Long.Partial

set_option exponentiation.threshold 400
open scoped ENNReal Classical
open Statements Proofs Proofs.Late Proofs.Keys

theorem Proofs.Late.most_le {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) : Prover.most files ≤ 2 ^ 51 := by unfold Prover.most; split <;> norm_num

theorem Proofs.Late.copy_slack {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) : ∃ e : ℝ≥0∞, e + 1 / 2 ^ 192 ≤ files.zeroKnowledgeError ∧
    ∀ k : ℕ, k ≤ 2 ^ 15 → Prover.keyedBound 0 k (2 ^ 64 + k) (Prover.most files) ≤ e :=
  ⟨_, copy_error files (q := 2 ^ 64 + 2 ^ 15) le_rfl, fun k few => by simp only [Prover.keyedBound, KL.Klv.linkBound]; grw [few]⟩
