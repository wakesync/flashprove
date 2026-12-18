-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Extra.EqualRun
import Proofs.Extra.LiftEqual
import Proofs.Further.ReferenceTop
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Binding and soundness for same-weights proofs and reference commitments.** There are tensor extractors $\mathcal E$ and $\mathcal E'$ (`TensorExtractor`) and a reference extractor $\mathcal X$ (`ReferenceExtractor`) such that the following holds. Let $e$ be the error for any verifier description (`errorForAnyProtocol`) and $b$ the binding error (`bindingErrorForAnyProtocol`). FlashProve binds and is sound on tensors with $\mathcal E$ and $\mathcal E'$ (`BindsAndIsSound`).
The check of proofs under a digest $C$ for the weights (`AnyProof.accepted`) is rarely fooled over many submissions (`RarelyFooledRepeatedly`), with error $e$. A proof is wrong if it is accepted and doesn't meet its score for $\mathcal E$, $C$ and the committer's query log (`AnyProof.MeetsScore`).
Whenever $\mathcal E$ returns tensors $W$ for a digest $C$ and a query log $Q$, also $\mathcal X(\mathrm{all}, C, Q) = W$.
The check of same-weights proofs under digests $C$ and $M$ (`AnySameWeightsProof.accepted`) is rarely fooled over many submissions, with error $(n, k) \mapsto e(n, 2 k)$. Let $Q$ be the committer's query log, and take a proof with the tensor selection $x$ (`Compared`). It is wrong if it is accepted and the following fails: $\mathcal X(\mathrm{all}, C, Q)$ and $\mathcal X(x, M, Q)$ are tensors, which are equal where $x$ compares them (`sameWeightsRelation`).
The extractor $\mathcal X$ is stable with error $b$, for all tensor selections at once (`IsStable`).
Let $e_l$ be the error for $l$ commitments (`errorForManyCommitments`). The three extractors are sound for reference weights (`SoundForReference`), with error
$$(l, j, n, k) \mapsto e_{l + j}(n, k) + e_j(n, 2 j) + b(n).$$
The extractors $\mathcal X$ and $\mathcal E'$ are sound for commitments at any time (`SoundForCommitmentsAtAnyTime`), with error $(l, n, k) \mapsto e_l(2 n, 8 k)$.
Take any tensor selections $x$ and $x'$, digest $M$ and query log $Q$ such that $\mathcal X(x, M, Q)$ and $\mathcal X(x', M, Q)$ are tensors $W$ and $W'$. Then $W = W'$ and $x = x'$.
Let a committer make at most $n$ hash queries, with query log $Q$, and return a digest $M$ and an opener. The opener makes at most $n'$ queries. It returns same-weights parameters (`SameWeightsParameters`) with a tensor selection $x$, a commit key, tensors $W$ and an opening. With probability at most $b(n + n')$, the domain separators pass, $W$ and the opening open $M$ with an empty header in the commitment scheme of the reference weights (`Encoding.scheme`), and $\mathcal X(x, M, Q) \ne W$. -/
theorem sameWeightsProofsAreSound :
    let T : Translator validityChecker.core := translator.core
    let U : SameWeightsTranslator validityChecker.sameWeights :=
      translator.sameWeights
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
          {won | won} ≤ b (n + n') := by
  with_reducible_and_instances exact @Proved.sameWeightsProofsAreSound

/-! **The executable verifier of same-weights proofs runs the checks of their IOP.** Let same-weights parameters be given (`SameWeightsParameters`). Take digests $C$ and $M$, a proof-string tuple that names $M$, a request and an opening of safeguard bits. Consider the full request check under $C$ and $M$ (`HolographicProtocol.checkAll`) for the request with its safeguard bits set to $0$, executed with BLAKE2b under the published separators and keys (`SameWeightsParameters.published`, `KeyedIOP.passes`). The batch layout is read off the number $0$ of a length variant and no bytes. On these inputs, with or without logging, the executable verifier (`runSameWeightsVerifier`) returns

- $0$ if this check passes and the tensor selection (`Compared`) is $\mathrm{all}$,
- $2$ if it passes and the tensor selection is a list,
- $1$ otherwise.
This batch layout exists. Neither batches nor the commit IOP of the reference weights have an index, and their published keys are empty (`IndexKey`).
The commit IOP of the weights has the same index as in FlashProve's IOP. Take the commitment schemes of the weights in both IOPs (`Encoding.scheme`). At every hash function, both commit verifiers decide alike, and tensors that open a commitment in FlashProve's scheme also open it, by some opening, in the other.
The indexer makes at most $2^{54}$ hash queries, the check of domain separators at most $2^{13}$, and the full request check, without the proof-of-work fallback (`workFallback`), at most $2^{49}$.
With BLAKE2b, the published separators pass, and the published commit keys for the weights pass the key check (`Encoding.keyPasses`). An algorithm with at most $2^{13}$ hash queries returns two tuples of domain separators (`DomainSeparators`) and three further separators (`ReferenceSeparators`) such that the following holds at every hash function. The first tuple passes for FlashProve (`SeparatedParameters.separatorsPass`), and the second passes for same-weights proofs with the further separators. The two tuples agree on the separators for the weights and for the indices of the commit IOPs. -/
theorem sameWeightsExecutableIsTheVerifier
    (pp : SameWeightsParameters
      (K := validityChecker.core) (L := validityChecker.sameWeights)
      translator.core translator.sameWeights) :
    let I := pp.published.translatedComparison
    let P := pp.translatedComparison.iop
    (∀ logging M C (proof : ProofStrings) r opening,
      proof.safeguardCommitment = M →
      descriptionVerifier.verifySameWeights pp.description pp.sameWeights
          logging M C proof r opening =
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
        let made : SeparatedParameters _ translator.core :=
          { pp.toSeparatedParameters with separators := x }
        made.separatorsPass.evaluate hash = true ∧
        (translator.sameWeights.checkSeparators pp.description labels
          pp.sameWeights referenceSeparators).evaluate hash = true ∧
        (x.label, x.proofLabel, x.commitIndexLabels) =
          (labels.label, labels.proofLabel, labels.commitIndexLabels) := by
  with_reducible_and_instances exact @Proved.sameWeightsExecutableIsTheVerifier pp

/-! **Completeness and zero knowledge for same-weights proofs.** Take any same-weights parameters for a prover (`SameWeightsProverParameters`). Their number of proofs is at least $1$. There is a set of secrets with a specified provider (`SameWeightsProverParameters.providers`), such that for any weights of FlashProve's IOP, the weights of some pair in the set give the same tensors.
Each specified provider has the query bound $2^{55}$ (`PreprocessingArgument.Provider.QueryBound`) and is complete (`PreprocessingArgument.Provider.Complete`). If a pair of weights and reference weights is in its domain (`PreprocessingArgument.Provider`), the empty request (`emptyRequest`) is valid for their tensors.
At every hash function, under the indexer's commit key and for all random choices, its commitment to these weights is opened by their tensors in FlashProve on tensors (`SeparatedParameters.argument`), with some opening.
Let $N$ be the smaller of the number of proofs and $2^{15}$. There is a simulator for each value of the parameters, such that any family of specified providers has zero knowledge for $N$ proofs (`StatefulProver.ZeroKnowledge`, `PreprocessingArgument.Provider.stateful`). The error is $2^{-146}$ up to $2^{64}$ hash queries, and $1$ past them. -/
theorem sameWeightsProofsAreCompleteAndHide :
    let Parameters := SameWeightsProverParameters
      (K := validityChecker.core) (L := validityChecker.sameWeights)
      translator.core translator.sameWeights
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
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1 := by
  with_reducible_and_instances exact @Proved.sameWeightsProofsAreCompleteAndHide

end Statements
