-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Reframed
import Proofs.Keys.Top
import Proofs.Masters.Release

/-! How many hash queries ties make. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.MasterRuns
open Statements Proofs.Keys
attribute [local irreducible] drawSalts withWorkFallback

section
variable {files : ParsedVerifierDescription} {plans : KL.Klv.Scrolls} (E : SameWeightsProverDescription files plans)

theorem modest_joint : Modest E.sameWeights.joint.schedules (KL.Klv.honestLinks E.sameWeights.joint.schedules E.joint) :=
  modest_of (Bool.and_eq_true_iff.1 E.passes.1).1 (tier_le E.sameWeights.joint.schedules.pair)

theorem bound_release {l : DomainSeparators} {κ} (matrix) {σ} : (E.release (l.withReference κ) matrix σ).QueryBound (2 ^ 50) := by
  have k := (modest_joint E).start false nofun
  rw [Masters.release_eq]
  refine bound_after (fun _ => trivial) fun ρ => bound_after (bound_salts _) fun _ => bound_before ?_ fun _ => bound_pure _ _
  have all : Releases (Masters.formatAt E κ).encoding false ((Masters.formatAt E κ).committer false (Masters.offline E) (fun _ => arrayOf matrix) (fun _ => Function.update σ 5 (arrayOf matrix)) ρ) (halfWork E.sameWeights.joint.schedules.guard false) :=
    byKernel% (releases_format (T := E.sameWeights.joint.schedules) (MasterSound.passes E.sameWeights) true (fun _ => True)
        (fun I m => nomatch (MasterSound.safeguard_both E.sameWeights (MasterSound.meaning E.sameWeights)).1.noIndex.symm.trans m) false (Masters.offline E) (fun _ => arrayOf matrix) (fun _ => Function.update σ 5 (arrayOf matrix)) ρ)
  exact bound_mono (costs_release all (by omega)).bound (by omega)

theorem bound_under (l weights matrix σ own master) : (E.proveUnder l weights matrix σ own master).QueryBound (3 * 2 ^ 53) := by
  unfold SameWeightsProverDescription.proveUnder
  refine bound_after (fun _ => trivial) fun _ => bound_after (bound_salts _) fun _ => bound_before ?_ fun _ => bound_pure _ _
  refine (costs_batch (P := E.sameWeights.iop.under l) (fun second => KL.effort (E.sameWeights.joint.schedules.moves.at second))
    (fun _ _ _ _ _ => effort_schedule _ _ _ _ _ _ _ _) (fun _ _ _ _ _ => even_follow _ _ _ _ _ _) ?_ (by norm_num)).bound
  rw [show (E.sameWeights.iop.under l).randomString.length = _ from string_length E.sameWeights.joint ⟨files.model, ⊤, ⊤⟩]
  exact (modest_joint E).batch

theorem bound_prove (weights matrix own master) {σ} : (E.prove weights matrix σ own master).QueryBound (3 * 2 ^ 53) := by
  unfold SameWeightsProverDescription.prove
  refine bound_after (fun _ => trivial) fun _ => bound_after (bound_salts _) fun _ => bound_before ?_ fun _ => bound_pure _ _
  refine (costs_batch (P := E.sameWeights.iop) (fun second => KL.effort (E.sameWeights.joint.schedules.moves.at second))
    (fun _ _ _ _ _ => effort_schedule _ _ _ _ _ _ _ _) (fun _ _ _ _ _ => even_follow _ _ _ _ _ _) ?_ (by norm_num)).bound
  rw [show E.sameWeights.iop.randomString.length = _ from string_length E.sameWeights.joint ⟨files.model, ⊤, ⊤⟩]
  exact (modest_joint E).batch
end

end Proofs.MasterRuns
