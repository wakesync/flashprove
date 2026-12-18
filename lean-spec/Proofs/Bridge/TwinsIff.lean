-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Verifiers
import Proofs.Bridge.UnderReference
import Proofs.Bridge.Protocols
import Proofs.Bridge.Stated.Twins
import Proofs.Stated.PublishedGamesTwins
import Proofs.Stated.PublishedTwins
/-! The statements on same-weights protocols say the same in both forms. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
open Surface (ProtocolName)
theorem reference_eq (n : ProtocolName) : (PublishedSameWeights.claim n.old).reference = n.old.claim.commitments.weights := by cases n <;> rfl
theorem proofs_eq (n : ProtocolName) : (PublishedSameWeights.claim n.old).proofs = n.claim.bound.links + 1 := by cases n <;> rfl
theorem forall_names {φ : PublishedSameWeights → Prop} : (∀ n, φ n) ↔ ∀ n : ProtocolName, φ n.old :=
  ⟨fun k _ => k _, fun k n => let ⟨m, e⟩ := ProtocolName.old_onto n; e ▸ k m⟩
/-- The program compares the commitment that the strings name. -/
theorem named {files n log C M r} {π : ProofStrings} {o} (e : π.safeguardCommitment ≠ M) : Statements.sameWeightsVerifier files n log C M r π o = false := by
  unfold Statements.sameWeightsVerifier Readable.twinVerifierOf Proofs.ClosedTwin.runTwinKeyed
  have : List.ofFn π.safeguardCommitment ≠ List.ofFn M := fun k => e (List.ofFn_injective k)
  simp only [this, and_false, false_and, decide_false, Bool.false_and]
  cases Except.toOption _ <;> rfl
theorem model_verify {T : ExplicitSameWeights} : T.slim.argument.model.verify = T.batchArgument.model.verify := congrArg (·.2.1) (twinFits (T := T)).calls.1
theorem model_opens {T : ExplicitSameWeights} : T.slim.argument.model.opens = T.batchArgument.model.opens := congrArg (·.1) (twinFits (T := T)).calls.1
theorem slim_verify {claim} {P : ExplicitProtocol claim} : P.slim.argument.model.verify = P.batchArgument.model.verify := (congrArg (·.2.1) (calls_eq (P := P.iop) P.iop.weights .weights P.model) :)
theorem slim_opens {claim} {P : ExplicitProtocol claim} : P.slim.argument.model.opens = P.batchArgument.model.opens := (congrArg (·.1) (calls_eq (P := P.iop) P.iop.weights .weights P.model) :)
attribute [local irreducible] Statements.sameWeightsProtocols Statements.publishedProtocols Statements.sameWeightsVerifier in
theorem twinVerifiers_iff (u : Unlogged) : Stated.publishedSameWeightsVerifiersAreTheVerifiers ↔ Surface.New.publishedSameWeightsVerifiersAreTheVerifiers := by
  refine forall_congr' fun files => forall_names.trans (forall_congr' fun n => and_congr ?_ (and_congr (and_congr .rfl ?_) twinQueries_iff))
  · refine exists_congr fun p => and_congr_right' (and_congr .rfl ⟨fun k C M r π (s, o) => (k false C M r _ o).trans (congrArg _ (accepts_eq (T := Statements.sameWeightsProtocols files n.old) C M ⟨p, r, π, s, o⟩).symm), fun k log C M r π o => ?_⟩)
    rw [(u files n.old log).2, show (Statements.sameWeightsProtocols files n.old).accepts C M (p, r, π, o) = _ from (accepts₁_eq C M ⟨p, r, π, o⟩).symm, Surface.accepts_new]
    split
    · next e => subst e; exact k C _ r π.new (π.slotString, o)
    · next e => exact named e
  · simp only [Surface.sameWeightsProtocols, Surface.publishedProtocols, model_verify, model_opens, slim_verify, slim_opens]; rfl
attribute [local irreducible] Statements.sameWeightsProtocols Statements.publishedProtocols in
theorem twinComplete_iff (o : ∀ files n, ∀ x ∈ (Statements.sameWeightsProtocols files n).provers, Once x.provers) : Stated.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge ↔ Surface.New.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge := by
  refine forall_congr' fun files => forall_names.trans (forall_congr' fun n => imp_congr (not_congr n.restricted_iff) (and_congr (and_congr_right' (and_congr_right' (and_congr_left' twinProvers_nonempty))) ?_))
  rw [proofs_eq, ← and_assoc, and_assoc (a := RandomizedAlgorithm.QueryBound ..)]
  refine and_congr (and_congr (index_bound twinFits.index) ?_) ((and_iff_right (Nat.le_add_left ..)).trans (twinHides_iff (o files _)))
  refine forall₂_and.symm.trans (forall_twinProvers (T := Statements.sameWeightsProtocols files n.old) fun x m => ?_)
  rw [and_assoc, and_assoc]; unfold Surface.sameWeightsProtocols; dsimp only; generalize hp : Surface.ExplicitSameWeights.argumentProver _ _ = p; obtain rfl := hp.symm.trans (twinProver_eq x)
  have c := twinSame (o files _ x m)
  refine and_congr ((prover_bound twinFits).trans (twin_bound (o files _ x m))) (and_congr (forall_congr' fun b => (prover_complete (b := ⟨b, 0⟩) twinFits).trans c.complete) (and_congr ?_ (twinAccepted_iff.trans ?_)))
  · simp only [Surface.publishedProtocols, slim_opens]
    refine forall₅_congr fun w g _ h key => forall₂_congr fun C π => ?_
    have a := model_old (R := equalModels) x.provers x.join () (Statements.sameWeightsProtocols files n.old).model (Statements.sameWeightsProtocols files n.old).reference id h key w
    have b := model_new (R := equalModels) x.provers x.join () (Statements.sameWeightsProtocols files n.old).model (Statements.sameWeightsProtocols files n.old).reference id h key w
    refine ⟨fun k st u => ?_, fun k st u => ?_⟩
    · obtain ⟨ρ, y, s, z, ⟨⟩⟩ := two.1 ((congrArg (_ ∈ PMF.support ·) b).mp u)
      exact k _ ((congrArg (_ ∈ PMF.support ·) a).mpr (two.2 ⟨ρ, y, s, z, rfl⟩))
    · obtain ⟨ρ, y, s, z, ⟨⟩⟩ := two.1 ((congrArg (_ ∈ PMF.support ·) a).mp u)
      exact k _ ((congrArg (_ ∈ PMF.support ·) b).mpr (two.2 ⟨ρ, y, s, z, rfl⟩))
  · exact forall₃_congr fun h b s => by dsimp only; rw [c.runs]; rfl
theorem shared_iff {E : PublishedSameWeights → Commitment → Trace → Option KL.Eval.LanguageModel} :
    (∀ name name' : PublishedSameWeights, name.claim.reference = name'.claim.reference → name.claim.served.claim.definition.proves = name'.claim.served.claim.definition.proves → E name = E name') ↔
      ∀ name name' : ProtocolName, name.Shares name' .weights → name.modelClass.definition.proves = name'.modelClass.definition.proves → E name.old = E name'.old :=
  forall_names.trans (forall_congr' fun n => forall_names.trans (forall_congr' fun n' => by rw [reference_eq, reference_eq, ProtocolName.weights_iff, n.definition_eq, n'.definition_eq]; rfl))
attribute [local irreducible] Statements.sameWeightsProtocols Statements.publishedProtocols in
theorem twinsSound_old : Surface.New.publishedSameWeightsArgumentsAreKnowledgeSound → Stated.publishedSameWeightsArgumentsAreKnowledgeSound := fun ⟨X, E, k, s⟩ => by
  have r files := refined_iff.2 (X.new_old.symm ▸ (k files).1 :)
  refine ⟨X.old, fun n => E (Published.new n), (r fun _ => none).1, fun files => ⟨(r files).2, forall_names.2 fun n => ?_, shared_iff.2 (by simpa only [ProtocolName.new_old] using s)⟩⟩
  obtain ⟨a, b, c, d⟩ := (k files).2.1 n
  replace b := (congrArg (Surface.ExplicitSameWeights.IsKnowledgeSoundForRequests _ _ · _ _ _) n.spec_eq).mp b
  simp only [PublishedSameWeights.claim, ProtocolName.new_old]
  exact ⟨twinSound_iff.2 a, under_one ▸ underReference_back b, twinBinding_iff.2 c, d⟩
end Statements.Bridge
