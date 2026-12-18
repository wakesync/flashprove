-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Writer.Kernel

noncomputable section
namespace Proofs.Batch
open HashCore.F128
open Proofs.Writer (commits)

/-- A table of salts for this many trees serves both attempts as the page's does. The implementation's `forest`
counts only first attempts, and a second attempt with more oracles than that gets zero salts there. -/
def Enough (S : KL.Pair) (trees : ℕ) : Prop := trees = 2 ^ 26 ∨ (2 ≤ trees ∧ trees ≤ 2 ^ 26) ∧ S.slots ≤ trees ∧
  ∀ second, commits (S.online second) ≤ trees ∧ ∀ g, commits ((S.side g).offline second).moves ≤ trees

theorem enough_page (S : KL.Pair) : Enough S (2 ^ 26) := .inl rfl

end Proofs.Batch
