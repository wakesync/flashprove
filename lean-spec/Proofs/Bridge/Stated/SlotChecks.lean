-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/SlotChecks.lean. -/
import Statements.Surface.Code.Boxes
import Statements.Surface.Refined
import Statements.Surface.Slots
import Statements.Surface.Matrices

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open KL

def New.verificationSplitsInTwoChecks : Prop :=
  ∀ (P : HolographicIOP) (h : Hash)
    (C C' : Commitment) (r : ProofRequest) (proof : P.Proof)
    (slotString opening : Bytes),
    (P.checkAll C C' r proof (slotString, opening)).Passes h ↔
      P.Allows proof.layout (r.score :: r.prompt) ∧
      (P.checkWithoutBits C C' r proof slotString).Passes h ∧
      (P.checkWithoutMessages C C'
        ⟨slotNumber slotString, r.bits, opening⟩ proof).Passes h

def New.publishedKnowledgeSoundBesideBitsCheck : Prop :=
    ∃ X : PublishedExtractors, ∀ files, let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ (l tC tP k : ℕ) (adversary : StatefulAdversary Unit
        (Commitment × (Fin l → Commitment)) tC
        (BoundedAdaptive tP k S.Submission (Bool × Bool))),
      Pr (do
          let (((C, named), state), tr) ←
            (adversary.firstStage ()).val.withTrace
          let responses ← (adversary.secondStage state).val.submissions
            (S.respondWithBits C)
          pure (∃ submission b', (submission, (true, b')) ∈ responses ∧
            ¬ S.ExtractionSucceeds X C named tr submission))
        ≤ knowledgeErrorForMany l tC tP k

def New.publishedChecksCombineByBatchDigest : Prop :=
    ∃ X : PublishedExtractors, ∀ files, let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let protocol := S name
    let P := protocol.iop
      ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
          (Commitment × Commitment) tC (BoundedAdaptive tP k
            (P.Proof × Bytes ×
              (Commitment × ProofRequest × Bytes ⊕ SlotRequest)) Bool)),
        Pr (do
            let (((C, C'), state), tr) ←
              (adversary.firstStage ()).val.withTrace
            let responses ← (adversary.secondStage state).val.submissions
              (P.respondByDigest C C')
            pure (∃ digest π D' r slotString π' x,
              P.Allows π.layout (r.score :: r.prompt) ∧
              ((π, digest, .inl (D', r, slotString)), true) ∈ responses ∧
              ((π', digest, .inr x), true) ∈ responses ∧
              x.slot = slotNumber slotString ∧
              ¬ ∃ w g, protocol.model w ∈ X.model name C tr ∧
                protocol.constraints g ∈ X.constraints name C' tr ∧
                protocol.IsValid (w, g) { r with bits := x.bits }))
          ≤ knowledgeErrorForOneProtocol tC tP k

def New.publishedCommitProofsAreSoundOnMatrices : Prop :=
    ∃ X : PublishedExtractors, ∀ files, let L := publishedProtocols files
    (X.AreInteroperable L ∧
      L.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (L name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let P := L name
    let S := P.iop.weights
    let S' := P.iop.safeguard
      ∃ size size' : MatrixSize,
      (∀ string, (∀ w ρ, ∃ M, S.HasMatrix size w ρ M string) ∧
        ∀ g ρ, ∃ M, S'.HasMatrix size' g ρ M string) ∧
      let ε tC tP := 2 * knowledgeError tC tP
      P.iop.IsKnowledgeSoundOnMatrices S size P.model (X.model name) ε ∧
      P.iop.IsKnowledgeSoundOnMatrices S' size' P.constraints
        (X.constraints name) ε ∧
      let Excludes {role Secret} (S : Encoding role Secret) size :=
        let Encodes M := ∃ x ρ, ∀ string, S.HasMatrix size x ρ M string
        ∃ M M', ∃ a : Scalar, Encodes M ∧ Encodes M' ∧
          ¬ Encodes (a • M + (1 - a) • M')
      Excludes S size ∧ Excludes S' size'

def New.commitmentsAnnouncedInStages : Prop :=
  ∀ {Keys Model Constraints Output : Type}
    (index : DeterministicAlgorithm Keys)
    (tI : ℕ) (small : index.toRandomized.QueryBound tI)
    (E : Commitment → Trace → Model) (E' : Commitment → Trace → Constraints)
    (δ : ℕ → ℝ≥0∞) (ε : (tC tP : ℕ) → ℝ≥0∞)
    (check : Keys → (cm cm' : Commitment × Bytes) → Output →
      DeterministicAlgorithm Bool)
    (Fails : Model → Constraints → Output → Prop),
    let both C tr := (E C tr, E' C tr)
    let WithHeader := Commitment × Bytes
    StableExtractor both δ →
    (∀ (tC tP : ℕ) (adversary : StatefulAdversary Keys
        (WithHeader × WithHeader) tC (Bounded tP Output)),
      Pr (do
          let ((keys, ((C, head), (C', head')), state), tr) ←
            (afterIndexer index adversary.firstStage).withTrace
          let output ← (adversary.secondStage state).val
          let passes ← check keys (C, head) (C', head') output
          pure (passes = true ∧ Fails (E C tr) (E' C' tr) output))
        ≤ ε tC tP) →
    ∀ (t : ℕ)
      (adversary : Keys → Bounded t (WithHeader × WithHeader × Output)),
      Pr (do
          let ((keys, (C, head), (C', head'), output), tr) ←
            (afterIndexer index adversary).withTrace
          let passes ← check keys (C, head) (C', head') output
          let After (D : Commitment) (tr' : Trace) :=
            tr' <+: tr ∧ List.ofFn D ∈ tr'.queries
          pure (passes = true ∧ ¬ ∃ M B,
            (∀ tr', After C tr' → E C tr' = M) ∧
            (∀ tr', After C' tr' → E' C' tr' = B) ∧ ¬ Fails M B output))
        ≤ ε t 0 + δ (tI + t)

def New.publishedSlotsBindRequests : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := (publishedProtocols files name).iop
    (∃ shapes, (publishedProtocols files name).FormsBatches shapes ∧
      ∀ hash C C' r proof part,
      (P.checkAll C C' r proof part).Passes hash →
      let B := shapes.shape (P.indexOf proof.layout)
      r.WellFormed (publishedProtocols files name).spec
        (B.longestIn B.positions)) ∧
    ∀ (t : ℕ) (adversary : Bounded t ((Commitment × Commitment) ×
        P.Proof × (Bool → ProofRequest × SlotProof))),
      Pr (do
          let ((C, C'), proof, sent) ← adversary.val
          let passes (second : Bool) :=
            let (r, part) := sent second
            decides (P.checkAll C C' r proof part)
          let slot (second : Bool) :=
            let (_, slotString, _) := sent second; slotNumber slotString
          let rest (second : Bool) :=
            let (r, _) := sent second; ({ r with score := 0 } : ProofRequest)
          pure ((← passes (second := false)) ∧ (← passes (second := true)) ∧
            slot (second := false) = slot (second := true) ∧
            rest (second := false) ≠ rest (second := true)))
        ≤ bindingError t 0

def New.acceptedOutputsAreOneOfFew : Prop :=
    ∃ X : PublishedExtractors, ∀ files, let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let P := S name
    ∀ (L s : ℕ),
    let Submission := ProofRequest × Commitment × P.iop.Proof × SlotProof
    let respond (C : Commitment) : Submission → DeterministicAlgorithm Bool
      | (r, C', proof, part) => decides (P.iop.checkAll C C' r proof part)
    let behavior w := Eval.eval P.spec (P.model w)
    ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit (Commitment × List ℕ)
      tC ((seed : ℕ) → BoundedAdaptive tP k Submission Bool)),
    Pr (do
        let (((C, prompt), state), tr) ←
          (adversary.firstStage ()).val.withTrace
        let draw ← RandomizedAlgorithm.sample (2 ^ 256 - 1) .done
        let seed : ℕ := draw.val
        let responses ←
          (adversary.secondStage state seed).val.submissions (respond C)
        pure (∃ request rest, ((request, rest), true) ∈ responses ∧
          ∃ r, request.Carries r ∧
          (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧
            r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧
            ¬ ∃ M ∈ X.model name C tr, Eval.IsMember P.spec M ∧
              let m := r.reply.length
              let close := closeReplies (Eval.eval P.spec M)
                (Eval.noiseNumber seed) prompt m a
              r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      ≤ knowledgeErrorForMany 1 tC tP k +
        permissiveShare (.range behavior) L s Eval.noiseNumber

end Statements.Surface
