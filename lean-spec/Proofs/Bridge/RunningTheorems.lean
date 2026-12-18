-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Running
import Proofs.Bridge.Families
import Proofs.Bridge.Stated.Running
import Proofs.Family.PublishedGamesRunning
import Proofs.Family.PublishedRunning
/-! The page's theorems on changes of provers. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open Statements.Bridge
variable {K P X Y : Type} {index : DeterministicAlgorithm K}
theorem Bridge.toOld {Z : StatefulProver K P X Y} {S ζ} (h : Z.IsZeroKnowledge index S ζ) (N) :
    Z.old.IsZeroKnowledge ((some ∘ id) <$> index) S N fun t t' k => ζ t t' (min k N) := zk_push (f := id) (g := id) (fun _ => rfl) rfl h N
theorem Bridge.ofOld {Z : Statements.StatefulProver K P X Y} {S} {ζ : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞} (h : ∀ N, Z.IsZeroKnowledge ((some ∘ id) <$> index) S N (ζ N)) :
    (Z.pull id).IsZeroKnowledge index S fun t t' k => ζ k t t' k := fun t t' k A => by simpa using zk_pull (f := id) (g := id) (fun _ => rfl) rfl (h k) t t' k A
theorem Bridge.runs_old (Z : StatefulProver K P X Y) : Z.possibleRuns = Z.old.possibleRuns := funext₃ (possibleRuns_pull Z.old id)
theorem Bridge.index_bound {c} (h : index.toRandomized.QueryBound c) : ((some ∘ id) <$> index).toRandomized.QueryBound c := by
  induction index generalizing c with
  | done => trivial
  | query _ _ ih => cases c; exacts [h, fun a => ih a (h a)]
open Bridge

theorem Bridge.sameSimulatorGivesIndistinguishability : delta% New.sameSimulatorGivesIndistinguishability := fun Z _ _ _ => alike Z
theorem Bridge.fewInstancesLeakLittle : delta% New.fewInstancesLeakLittle := fun Z _ _ _ zk _ _ _ _ pos A => few Z zk pos A
theorem Bridge.secretSeedsPreserveZeroKnowledge : delta% New.secretSeedsPreserveZeroKnowledge := by
  intro K P X Y Z F idle Z'
  obtain ⟨a, b⟩ := Bridged.secretSeedsPreserveZeroKnowledge Z.old F idle
  refine ⟨by rw [runs_old Z, runs_old Z']; exact a, fun index S ζ _ _ _ _ zk i q w => zk_mono (ofOld fun N => b _ S N _ _ _ _ _ (toOld zk N) (index_bound i) q w) fun _ _ _ => ?_⟩
  simp only [min_self, le_refl]
theorem Bridge.mixingPreservesZeroKnowledge : delta% New.mixingPreservesZeroKnowledge := by
  intro K P X Y m Z Z'
  obtain ⟨a, b, c, d⟩ := Bridged.mixingPreservesZeroKnowledge fun i => (Z i).old
  refine ⟨by simp only [runs_old]; exact a, b, c, fun index S ζ zk => zk_mono (ofOld fun N => d _ S N _ fun i => toOld (zk i) N) fun _ _ _ => ?_⟩
  simp only [min_self, le_refl]
theorem Bridge.abortingAndPrecomputingPreserveZeroKnowledge : delta% New.abortingAndPrecomputingPreserveZeroKnowledge := by
  intro K P X Y
  obtain ⟨⟨lift, a⟩, b⟩ := @Bridged.abortingAndPrecomputingPreserveZeroKnowledge K P X Y
  refine ⟨⟨lift, fun Z N a' b' => ?_⟩, b⟩
  obtain ⟨⟨c, d, e⟩, c', d', e'⟩ := a Z.old N a' b'
  have u : Z.aborting N b' = (Z.old.aborting N b').pull id := aborting_pull Z.old N b'
  have v : Z.precomputing N = (Z.old.precomputing N).pull id := precomputing_pull Z.old id N
  refine ⟨⟨?_, fun q => u ▸ d q, fun index S ζ zk => u ▸ zk_mono (ofOld fun N' => e _ S _ N' (toOld zk N)) fun _ _ _ => ?_⟩, ?_, fun q => v ▸ d' q, fun index S ζ zk => v ▸ zk_mono (ofOld fun N' => e' _ S _ N' (toOld zk N)) fun _ _ _ => ?_⟩
  · intro shown hash keys s p l m; rw [runs_old Z]; exact c hash keys s p l ((possibleRuns_pull (Z.old.aborting N b') id hash keys s).le ((runs_cast u).1 m))
  · simp only [min_assoc, min_self, le_refl]
  · intro shown hash keys s p l m; rw [runs_old Z]; exact c' hash keys s p l ((possibleRuns_pull (Z.old.precomputing N) id hash keys s).le ((runs_cast v).1 m))
  · simp only [min_assoc, min_self, le_refl]
theorem Bridge.refusalsPreserveZeroKnowledge : delta% New.refusalsPreserveZeroKnowledge := by
  intro K P X Y Note note c few
  obtain ⟨lift, a⟩ := Bridged.refusalsPreserveZeroKnowledge (Keys := K) note c few
  refine ⟨lift, fun Z N => ?_⟩
  obtain ⟨a, b, d, e⟩ := a Z.old N
  refine ⟨a, by rw [runs_old Z, runs_old (Z.testing N note)]; exact b, d, fun index S ζ zk => zk_mono (ofOld fun N' => e _ S _ N' (toOld zk N)) fun _ _ _ => ?_⟩
  simp only [min_assoc, min_self, le_refl]
theorem Bridge.delayedDisclosurePreservesProofs : delta% New.delayedDisclosurePreservesProofs := by
  intro K P X Y C I C' O Z read split steps Z'
  obtain ⟨a, b⟩ := Bridged.delayedDisclosurePreservesProofs Z.old read split steps
  have u : Z' = (Z.old.disclosingLater read split steps).pull id := disclosingLater_pull Z.old id ..
  refine ⟨⟨fun _ _ q => u ▸ a _ _ q, u ▸ (Bridged.disclosureNeedsNoQueries steps).2 Z.old read split⟩, ?_⟩
  intro ps un hash keys s named p l m
  obtain ⟨t, k, session, e, v, w, rfl, rfl⟩ := (runs_pull (Z := Z.old.disclosingLater read split steps) (f := id)).1 ((runs_cast u).1 m)
  obtain ⟨early, f, all, g, i, j, o⟩ := b hash keys t k session v w
  refine ⟨all.proofs, (runs_pull (Z := Z.old) (f := id)).2 ⟨_, _, early, ?_, all, g, i.symm, rfl⟩, j, fun n item common own m => o n item _ m⟩
  revert f; rw [show session.secrets = (s, named) from e]; exact id
end Statements.Surface
