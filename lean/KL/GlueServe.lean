-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueServe.lean: services at their own tables hide behind the simulators of other tables. -/
import KL.GlueLink
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference
open _root_.KL.Guarded (scoreFrom_iff scoreFrom_lt asks_change)
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W₀ W : S.Witnesses} (first : S.Mode) {ε : ℝ≥0∞} (batches queries bitChecks : ℕ)
variable {certs tails} (yes : S.passes) (one : S.Settled) (h : S.Planned H W₀ certs tails)
include yes one h
variable {s w} (own : S.MeetsAt H W₀.admits W (w, s))
include own
omit yes one h own in
/-- The service doesn't read the places at which its commitments are written down. -/
theorem anyFirst (L first' trees x) : (S.dressed H W first trees).linkingService (S.later H W L first trees) x = (S.dressed H W first' trees).linkingService (S.later H W L first' trees) x := rfl
end KL.Spun
