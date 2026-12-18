-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedServe.lean: statements 4 to 6 for one setup, for files as served and the verifier under a key. -/
import KL.FinalKeyedTagged
import KL.FinalKeyed
import KL.PathsRecast
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
/-- Batches on one copy. A batch's file comes with the tag and the seal of its index. -/
abbrev keyedBatches (Places : Type) : Interface := sealedProofs Places Tag ℕ
/-- A turn is a batch or a renewal of both copies. -/
abbrev keyedTurns (Places : Type) : Interface := (keyedBatches Places).withLinks (List ProofFiles)
/-- The indexer reads public files alone. One run serves all places. -/
def Setup.indexing (setup : Setup) : Indexing setup.Places Tag := ⟨_, setup.sealing.make (Proof.facts setup).2.1.some, fun made _ => made⟩
/-- **What a provider adds**: the seal at the start, its tag in each batch, and the index's openings in each batch's file. -/
abbrev Setup.adding (setup : Setup) := setup.sealing.recast setup.indexing (.refl _) ℕ
/-- The added programs ask up to 5 · 2^47 hashes a batch, which count as the adversary's. -/
def keyedHidingError (files : PublicFiles) : ℝ≥0∞ := if tier files.schedules.pair = 2 ^ 48 then 1 / 2 ^ 147 else 1 / 2 ^ 146
def keyedHidingErrorWithLinks [Lifetime] (files : PublicFiles) : ℝ≥0∞ := Lifetime.error (tier files.schedules.pair + 5 * 2 ^ 47)

/-! ## Proofs -/

namespace Keyed.Proof
open Final.Proof
set_option exponentiation.threshold 600 in
theorem small {b q} (few : b ≤ 2 ^ 15) (asked : q ≤ 2 ^ 64 + 2 ^ 15 * (5 * 2 ^ 47 + 4) + 2 ^ 54) : closedError (1 / 2 ^ 180) (2 ^ 24) (2 ^ 48) b q + 1 / 2 ^ 250 ≤ 1 / 2 ^ 147 ∧ closedError (1 / 2 ^ 180) (2 ^ 24) (2 ^ 51) b q + 1 / 2 ^ 250 ≤ 1 / 2 ^ 146 := by
  constructor
  all_goals
  simp only [closedError]
  grw [few, asked]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
theorem smallLinked [Lifetime] {l b q most} (few : l ≤ 2 ^ 15) (some : b ≤ Lifetime.turns) (asked : q ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 54) (m : most = 2 ^ 48 ∨ most = 2 ^ 51) :
    linkBound l b q most + 1 / 2 ^ 250 ≤ Lifetime.error (most + 5 * 2 ^ 47) := by
  obtain rfl | rfl := m <;> (simp only [linkBound]; grw [few, some, asked]; over_turns)
variable {setup : Setup} (formed : setup.Formed) (provider standIn : Provider setup) (same : standIn.plans = provider.plans) {safeguard : setup.Safeguard} {weights : setup.Weights}
  (routine : Routine setup provider.plans safeguard weights)
theorem admitted (w m l) (a : provider.limits.admits m l) : provider.tables.admits m (l.map fun r => withClass ((provider.score w r).getD 0) r) := (provider.admits ..).2 (classes _ _ _ (fun _ => 0) _ a)
include formed
theorem honest (h first mode) : setup.sealing.Honest h ((setup.sealing.make first).evaluate h) mode := Guarded.Formed.honest formed _ _ _ _ h first mode
theorem cheap : (∀ first, (setup.sealing.make first).asExperimentStep.QueryBound (2 ^ 48)) ∧ ∀ made cs mode files links, (setup.sealing.paste made cs mode files links).asExperimentStep.QueryBound (5 * 2 ^ 47 + 4) := by
  obtain ⟨c, calls, -⟩ := checked setup.accepted; have n := setup.kernel.index.length_pieces
  replace calls : setup.kernel.queries + setup.kernel.guard.queries + 2 * setup.kernel.index.counts.sum ≤ 2 ^ 48 := calls
  exact ⟨fun _ => FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_indexer formed _ _) (by omega)),
    fun _ _ _ _ _ => FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_paste formed _ _ _ _ c.passes ..) (by show 2 * (setup.kernel.queries + setup.kernel.guard.queries + 2 * setup.kernel.index.counts.sum) + _ + _ ≤ _; omega))⟩
end Keyed.Proof
end KL.Final
