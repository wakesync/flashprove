-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsAcross.lean: the game over runs at the hash function, for indexers without coins. Definitions. After KL/PathsAfter. -/
import KL.ArchRuns
import KL.PathsSchemeSound
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Architecture (Staging)
open scoped Classical ENNReal
variable {I X W : Type} {P : I → Type}
/-- Indexers that never refuse and hand over all that they make. -/
def indexers (pre : ∀ i, DeterministicOracleAlgorithm (P i)) (i : I) : OracleAlgorithm 256 (Option (P i)) := (Keyed.Indexed.reading endRule (pre i)).bind fun made => .pure (some made)
/-- What is extracted from this log, if it is also extracted at each naming. -/
def steadyBy (e : Commitment → QueryLog → Option W) (named : List (Commitment × QueryLog)) (c : Commitment) (log : QueryLog) : Option W :=
  (e c log).filter fun w => ∀ earlier, (c, earlier) ∈ named → e c earlier = some w
/-- A party begins runs, tells digests, and sends one message on two digests. With chance at most ε it is wrong, at the hash function behind the rule, for the namings and the last log. -/
def Across (pre : ∀ i, DeterministicOracleAlgorithm (P i)) (Wrong : Hash → Commitment × Commitment → List (Commitment × QueryLog) → QueryLog → X → Prop) (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (Answer : Type) (t n r : ℕ) (provider : Staging 256 P Commitment Answer), provider.Bound t n r →
    ∀ (name : List (Σ i, P i) → Answer → Commitment × Commitment) (sent : List (Σ i, P i) → Answer → X),
      ∫⁻ hash, prob ((provider.run (indexers pre) []).run hash) {z | Wrong (endRule.on hash) (name z.2.1.begun z.1) z.2.1.named z.2.2 (sent z.2.1.begun z.1)} ∂uniformRandomOracle ≤ ε t n r
end KL.AnyFiles
