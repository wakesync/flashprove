-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSeeded.lean: statement 6 under keys with hashed coins and drawn routines. That the programs derive their coins so is not stated. -/
import KL.FinalKeyedCopies
import KL.FinalKeyedWhole
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Counted
open scoped ENNReal Classical
namespace Jobs
variable {Ix X K Pf : Type} {count : ℕ} {A : Fin (count + 1) → Argument 256 Ix X Unit Commitment K Pf}
variable [Lifetime] {ζ : ℕ → ℕ → ℝ≥0∞} (short : ∀ a b, ζ a b = 1 ∨ a ≤ 2 ^ 64 ∧ b ≤ Lifetime.turns) {U} (same : ∀ c, (A c).V = U) {PP : Type} {R : IndexedRelation Ix X Unit PP} {E : Extractor 256 Ix X Unit Commitment Pf} {S : Simulator 256 PP Commitment X Pf} {ε : ℕ → ℕ → ℝ≥0∞}
omit [Lifetime] in
theorem within {p : Prop} {_ : Decidable p} {x : ℝ≥0∞} {q : Prop} (k : p → q) : (if p then x else 1) = 1 ∨ q := by split; exacts [.inr (k ‹_›), .inl rfl]
end Jobs
end KL
