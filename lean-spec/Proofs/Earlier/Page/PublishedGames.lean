-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Common
import Proofs.Earlier.Page.GameErrors
import Proofs.Earlier.Page.PublishedProvers
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Extractors for the published protocols.** -/
structure PublishedExtractors where
  model : Published → Commitment → Trace → Option KL.Eval.LanguageModel
  constraints : Published → Commitment → Trace → Option KL.Eval.ConstraintSet
def PublishedExtractors.both (X : PublishedExtractors) (name : Published)
    (C : Commitment) (tr : Trace) :
    Option KL.Eval.LanguageModel × Option KL.Eval.ConstraintSet :=
  (X.model name C tr, X.constraints name C tr)

/-! **Knowledge soundness of commit strings under any key.** -/
def HolographicProtocol.StringsKnowledgeSound (P : HolographicProtocol)
    {Secret Value : Type} (S : Encoding Secret) (ofSafeguard : Bool)
    (IsMember : Value → Prop)
    (extractor : Commitment → Trace → Option Value)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary P.Keys Commitment tC
        (Bounded tP (IndexKey × Bytes))),
    Prob (do
        let (some (_, C, state), tr) ←
          (afterIndexer P.generateKeys adversary.committer).withTrace
          | pure False
        let sent ← (adversary.prover state).val
        let accepted ← (S.passes ofSafeguard P.drawString C sent).toRandomized
        pure (accepted = true ∧ ¬ ∃ x ∈ extractor C tr, IsMember x))
      {won | won} ≤ ε tC tP

/-! **Submissions, their verifier and their extraction.** -/
abbrev PublishedProtocols.Submission (S : PublishedProtocols) : Type :=
  Σ name, ProofRequest × (S.protocol name).iop.Proof × Bytes
def PublishedProtocols.respond (S : PublishedProtocols) (C : Commitment) :
    S.Submission → DeterministicAlgorithm Bool
  | ⟨name, r, proof, opening⟩ =>
    decides ((S.protocol name).iop.checkAll C
      proof.strings.safeguardCommitment r proof opening)
def PublishedProtocols.ExtractionSucceeds (S : PublishedProtocols)
    (X : PublishedExtractors) {l : ℕ} (C : Commitment)
    (named : Fin l → Commitment) (tr : Trace) : S.Submission → Prop
  | ⟨name, r, proof, _⟩ =>
    let (s, C') := (name.claim.spec, proof.strings.safeguardCommitment)
    ∃ M ∈ X.model name C tr, KL.Eval.IsMember s M ∧ r.MeetsScore s M ∧
      (C' ∈ Set.range named → ∃ B ∈ X.constraints name C' tr,
        ∃ x, encode s x = r ∧ classRelation.Holds s M B x)

/-! **Knowledge soundness for many proofs, under any keys and link proofs.** -/
def PublishedProtocols.KnowledgeSoundForMany (S : PublishedProtocols)
    (X : PublishedExtractors) (ε : (l tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (l tC tP k : ℕ) (adversary : StatefulAdversary Unit
      (Commitment × (Fin l → Commitment)) tC
      (BoundedAdaptive tP k S.Submission Bool)),
    Prob (do
        let (((C, named), state), tr) ← (adversary.committer ()).val.withTrace
        let responses ← (adversary.prover state).val.run (S.respond C)
        pure (∃ submission, (submission, true) ∈ responses ∧
          ¬ S.ExtractionSucceeds X C named tr submission))
      {won | won} ≤ ε l tC tP k

/-! **Binding and knowledge soundness of published protocols.** -/
def PublishedProtocols.AreKnowledgeSound (S : PublishedProtocols)
    (X : PublishedExtractors) : Prop :=
  (∀ name,
    let (P, s) := (S.protocol name, name.claim.spec)
    let (E, E') := (X.model name, X.constraints name)
    (P.batchArgument.Binding (ignoringHeader E) (ignoringHeader E')
        knowledgeError ∧
      P.batchArgument.KnowledgeSound (ignoringHeader E) (ignoringHeader E')
        knowledgeError) ∧
    (P.iop.StringsKnowledgeSound P.iop.weights (ofSafeguard := false)
        (KL.Eval.IsMember s) E knowledgeError ∧
      P.iop.StringsKnowledgeSound P.iop.safeguard (ofSafeguard := true)
        (classRelation.AreConstraints s) E' knowledgeError) ∧
    (BindingToValues P.iop.commit P.model E bindingError ∧
      BindingToValues P.iop.commitSafeguard P.constraints E' bindingError) ∧
    StableExtractor (X.both name) stabilityError) ∧
  S.KnowledgeSoundForMany X knowledgeErrorForMany

/-! **Interoperable extractors.** -/
def PublishedExtractors.Interoperable (X : PublishedExtractors) : Prop :=
  let HasVariant (M M' : KL.Eval.LanguageModel) :=
    ∃ N context softmax, M = .bf16 N ∧
      M' = .bf16 (KL.Eval.Bf16.variant N context softmax)
  ∀ (name name' : Published) C tr,
    let (claim, claim') := (name.claim, name'.claim)
    (claim.commitments.weights = claim'.commitments.weights →
      ∀ M ∈ X.model name C tr, ∀ M' ∈ X.model name' C tr,
        M = M' ∨ claim.definition.proves ≠ claim'.definition.proves ∧
          (HasVariant M M' ∨ HasVariant M' M)) ∧
    (claim.commitments.safeguard = claim'.commitments.safeguard →
      ∀ B ∈ X.constraints name C tr, ∀ B' ∈ X.constraints name' C tr, B = B')

end Statements
