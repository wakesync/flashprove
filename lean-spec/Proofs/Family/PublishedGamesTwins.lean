-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedBatches
import Proofs.Family.PublishedGamesBridge
import Proofs.Stated.PublishedGamesTwins

/-! The theorems on same-weights protocols, from their earlier forms. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
open Proofs Proofs.Games2 Statements

namespace Proofs.Games2
variable {T : ExplicitSameWeights}
theorem twinSound {E X} (k : RarelyFooledRepeatedly (fun (C, M) => T.accepts C M) (fun (C, M) Q _ accepted => accepted ∧ ¬ ∃ N ∈ X M Q, N ∈ E C Q) (errorForManyCommitments 1)) :
    T.KnowledgeSound E X (knowledgeErrorForMany 1) := fun a b j adv => by
  rw [many_eq]
  refine ofRepeatedly k adv id (fun c tr rs => ∃ π, (π, true) ∈ rs ∧ ¬ ∃ M ∈ X c.2 tr, M ∈ E c.1 tr) (fun (_, _) _ _ => rfl) fun (_, _) _ _ => ?_
  exact ⟨fun ⟨_, m, u⟩ => ⟨_, m, rfl, u⟩, fun ⟨(π, _), m, rfl, u⟩ => ⟨π, m, u⟩⟩
theorem twinRequests {P : HolographicProtocol} {s X E'} (k : RarelyFooledRepeatedly
      (fun ((M, C, C'), π) ((r, proof, opening) : ProofRequest × P.Proof × Bytes) => do
        pure ((← T.accepts C M π) && (← decides (P.checkAll C C' r proof opening))))
      (fun ((M, _, C'), _) Q (r, _) accepted => accepted ∧ ¬ ∃ N ∈ X M Q, ∃ B ∈ E' C' Q, ∃ x, encode s x = r ∧ classRelation.Holds s N B x)
      fun n k => errorForManyCommitments 1 n k + errorForManyCommitments 1 n 1) :
    T.KnowledgeSoundForRequests P s X E' knowledgeErrorUnderReference := fun a b j adv => by
  rw [knowledgeErrorUnderReference, many_eq, many_eq]
  refine ofRepeatedly k adv id (fun c tr rs => ∃ r proof opening, ((r, proof, opening), true) ∈ rs ∧ ¬ ∃ M ∈ X c.1.1 tr, ∃ B ∈ E' c.1.2.2 tr, ∃ x, encode s x = r ∧ classRelation.Holds s M B x)
    (fun ((_, _, _), _) _ _ => rfl) fun ((_, _, _), _) _ _ => ?_
  exact ⟨fun ⟨_, _, _, m, u⟩ => ⟨_, m, rfl, u⟩, fun ⟨((r, π, o), _), m, rfl, u⟩ => ⟨r, π, o, m, u⟩⟩
theorem opening {R} {A : BatchArgument R} {X : A.Extractor} {ε} (k : X.RarelyFooled ε (fun keys _ M (N, o) => A.constraints.opens keys.constraintsKey M N o) fun _ extracted (N, _) => extracted ≠ some N) :
    A.constraints.Binding A.index KeySet.constraintsKey X.constraints fun a b => ε (a + b) :=
  fun _ _ adv => ofRarely k adv (fun c => (c, c)) id (fun _ => rfl) fun _ _ _ _ => rfl
set_option smartUnfolding false in
theorem twinOpening {E X : Commitment → Trace → Option KL.Eval.LanguageModel} {ε} (k : let extractor : T.batchArgument.Extractor := ⟨fun (C, _) => E C, fun (M, _) => X M⟩
      extractor.RarelyFooled ε (fun keys _ M (N, opening) => T.batchArgument.constraints.opens keys.constraintsKey M N opening) fun _ extracted (N, _) => extracted ≠ some N) :
    T.batchArgument.constraints.Binding T.batchArgument.index KeySet.constraintsKey (ignoringHeader X) fun a b => ε (a + b) := by
  have e : (⟨fun (C, _) => E C, fun (M, _) => X M⟩ : T.batchArgument.Extractor).constraints = ignoringHeader X := funext fun (_, _) => rfl
  have o := opening (A := T.batchArgument) k
  rwa [e] at o
end Proofs.Games2

set_option smartUnfolding false in
theorem Bridged.publishedSameWeightsArgumentsAreKnowledgeSound : delta% Stated.publishedSameWeightsArgumentsAreKnowledgeSound := by
  obtain ⟨E, E', X, k⟩ := Bridged.publishedSameWeightsProofsAreSound
  refine ⟨⟨E, E'⟩, X, (published (k fun _ => none).1).2, fun files => ⟨(published (k files).1).1, fun n => ?_, (k files).2.2⟩⟩
  obtain ⟨a, b, c, d⟩ := (k files).2.1 n
  exact ⟨twinSound a, twinRequests b, twinOpening c, stable_iff.2 d⟩
theorem Bridged.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge [∀ n : Published, n.Expands] : delta% Stated.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge := fun files n r => by
  obtain ⟨⟨a, a', ⟨_, x, m, -⟩, b⟩, ⟨c, d⟩, e, f, S, g⟩ := Bridged.publishedSameWeightsProofsAreCompleteAndHide files n r
  refine ⟨⟨a, a', ⟨_, x, m, rfl⟩, b⟩, ⟨c, fun p u => ?_⟩, fun p u => ?_, f, S, fun p u => zk_upTo (stateful_old p _ ▸ g _ (old_memTwin u))⟩
  · obtain ⟨h, i, j⟩ := d _ (old_memTwin u); exact ⟨bound_old.1 h, fun y => complete_old.1 (i y), j⟩
  · intro h keys made batches
    have := e _ (old_memTwin u) h keys made batches
    rwa [stateful_old] at this
