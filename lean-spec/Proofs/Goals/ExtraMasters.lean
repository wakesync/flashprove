-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixed
import Statements.Code.Fixing
import Statements.Code.FlashProveEqualityInterpreter
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.PickedMasters
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.sameWeightsProofsAreSound : Prop :=
    let T : Translator flashProveChecker := flashProveTranslator
    let U : SameWeightsTranslator flashProveSameWeightsChecker :=
      flashProveSameWeightsTranslator
    let b := bindingErrorForAnyProtocol
    ∃ (E E' : TensorExtractor) (X : ReferenceExtractor),
      BindsAndIsSound T E E' ∧
      RarelyFooledRepeatedly (fun C (π : AnyProof T) => π.accepted C)
        (fun C Q π accepted => accepted ∧ ¬ π.MeetsScore E C Q)
        errorForAnyProtocol ∧
      (∀ C Q, ∀ W ∈ E C Q, W ∈ X none C Q) ∧
      RarelyFooledRepeatedly
        (fun (C, M) (π : AnySameWeightsProof T U) => π.accepted C M)
        (fun (C, M) Q ⟨pp, _, r, _⟩ accepted => accepted ∧
          ¬ ∃ W ∈ X none C Q, ∃ W' ∈ X pp.compared M Q,
            sameWeightsRelation.IsValid pp.compared W W' r)
        (fun n k => errorForAnyProtocol n (2 * k)) ∧
      IsStable (fun M Q => (X · M Q)) b ∧
      SoundForReference T U E E' X (fun l j n k =>
        errorForManyCommitments (l + j) n k +
          errorForManyCommitments j n (2 * j) + b n) ∧
      SoundForCommitmentsAtAnyTime T U X E'
        (fun l n k => errorForManyCommitments l (2 * n) (8 * k)) ∧
      (∀ M Q x x', ∀ W ∈ X x M Q, ∀ W' ∈ X x' M Q, W = W' ∧ x = x') ∧
      let S (pp : SameWeightsParameters T U) :=
        let I := pp.translatedComparison
        (I.iop.safeguard.scheme (ofSafeguard := true)
          I.iop.drawString).onTensors I.safeguard
      ∀ (n n' : ℕ) (committer : Bounded n (Commitment × Bounded n'
          (Σ pp, (IndexKey × Tensors) × (S pp).Opening))),
        Prob (do
            let ((M, opener), Q) ← committer.val.withTrace
            let ⟨pp, (key, W), opening⟩ ← opener.val
            let separated ← pp.allSeparatorsPass.toRandomized
            let opens ← ((S pp).opens key (M, []) W opening).toRandomized
            pure (separated = true ∧ opens = true ∧
              X pp.compared M Q ≠ some W))
          {won | won} ≤ b (n + n')

def Goal.sameWeightsExecutableIsTheVerifier : Prop :=
  ∀
    (pp : SameWeightsParameters
      (K := flashProveChecker) (L := flashProveSameWeightsChecker)
      flashProveTranslator flashProveSameWeightsTranslator),
    let I := pp.published.translatedComparison
    let P := pp.translatedComparison.iop
    (∀ logging M C (proof : ProofStrings) r opening,
      proof.safeguardCommitment = M →
      runSameWeightsVerifier pp.description pp.sameWeights logging M C proof r
          opening =
        if I.passes 0 none proof
          (I.iop.checkAll C M { r with bits := 0 } · opening)
        then if pp.compared = none then 0 else 2 else 1) ∧
    ((I.batchLayout 0 none).isSome ∧ P.indices = [] ∧
      P.safeguard.index = none ∧
      ∀ p, I.key p = {} ∧ I.commitKey p (ofSafeguard := true) = {}) ∧
    (P.weights.index = pp.iop.weights.index ∧ ∀ hash cm,
      let S {D} (I : KeyedIOP D) :=
        (I.iop.weights.scheme (ofSafeguard := false) I.iop.drawString).onTensors
          I.weights
      let (A, A') := (S pp.translated, S pp.translatedComparison)
      (∀ key π, (A'.verify key cm π).evaluate hash =
        (A.verify key cm π).evaluate hash) ∧
      ∀ key W o, (A.opens key cm W o).evaluate hash = true →
        ∃ o', (A'.opens key cm W o').evaluate hash = true) ∧
    ((sameWeightsArgument pp).index.toRandomized.QueryBound (2 ^ 54) ∧
      pp.allSeparatorsPass.toRandomized.QueryBound (2 ^ 13) ∧
      ∀ C M r proof opening,
        (P.checkAll C M r proof opening).run.toRandomized.QueryBound
          (2 ^ 49)) ∧
    (pp.published.allSeparatorsPass.evaluate blake2bHash = true ∧ ∀ p,
      (I.iop.weights.keyPasses (I.commitKey p (ofSafeguard := false))).evaluate
        blake2bHash = true) ∧
    ∃ A : DeterministicAlgorithm
        (DomainSeparators × DomainSeparators × Bytes × Bytes × Bytes),
      A.toRandomized.QueryBound (2 ^ 13) ∧ ∀ hash,
        let (x, labels, referenceSeparators) := A.evaluate hash
        let made : SeparatedParameters _ flashProveTranslator :=
          { pp.toSeparatedParameters with separators := x }
        made.separatorsPass.evaluate hash = true ∧
        (flashProveSameWeightsTranslator.checkSeparators pp.description labels
          pp.sameWeights referenceSeparators).evaluate hash = true ∧
        (x.label, x.proofLabel, x.commitIndexLabels) =
          (labels.label, labels.proofLabel, labels.commitIndexLabels)

def Goal.sameWeightsProofsAreCompleteAndHide : Prop :=
    let Parameters := SameWeightsProverParameters
      (K := flashProveChecker) (L := flashProveSameWeightsChecker)
      flashProveTranslator flashProveSameWeightsTranslator
    let A (pp : Parameters) := sameWeightsArgument pp.toSameWeightsParameters
    (∀ pp : Parameters, 1 ≤ pp.proofs ∧
      (∃ secrets, (pp.providers secrets).Nonempty ∧
        ∀ w, ∃ y ∈ secrets,
          pp.translatedComparison.weights y.weights =
            pp.translated.weights w) ∧
      ∀ secrets, ∀ provider ∈ pp.providers secrets,
        provider.QueryBound (2 ^ 55) ∧ provider.Complete ∧
        ∀ w m, provider.Holds w m → sameWeightsRelation.IsValid pp.compared
          (provider.model w) (provider.constraints m) emptyRequest ∧
          ∀ hash key key' named,
            some ((key, key'), named) = (A pp).index.evaluate hash →
            ∀ C π state, ((C, π), state) ∈
              ((provider.commitModel key w).run hash).support → ∃ o,
            (pp.toSeparatedParameters.argument.model.opens key C
              (provider.model w) o).evaluate hash = true) ∧
    ∃ simulator : ∀ pp, StatefulSimulator (A pp).Keys (A pp).Published
        ((A pp).KeyName × ProofRequest) (A pp).Proof,
      ∀ (ι : Type) (pp : ι → Parameters)
        (provider : ∀ i, (A (pp i)).Provider),
      (∀ i, ∃ secrets, provider i ∈ (pp i).providers secrets) →
      StatefulProver.ZeroKnowledge (fun i => (A (pp i)).index)
        (provider · |>.stateful) (simulator <| pp ·)
        (fun i => min (pp i).proofs (2 ^ 15))
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1

end Statements
