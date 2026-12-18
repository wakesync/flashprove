-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Batches
import Statements.Equality
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Same-weights validity checkers.** A _same-weights validity checker_ $L$, for a validity checker $K$ (`ValidityChecker`), has the following entries. The theorems are about that of FlashProve (`flashProveSameWeightsChecker`).

A type of _same-weights descriptions_, which are meant to be programs for the verifier of same-weights proofs, and a type of prover descriptions for them.
- A check of a same-weights description against a verifier description of $K$. It refuses or returns a tensor selection (`Compared`).
- A check of a prover description of $L$ against the same-weights description and a verifier and a prover description of $K$. It refuses or returns a number of same-weights proofs.
The three domain separators that are written in a same-weights description, two for the reference weights and one for batches. -/
structure SameWeightsChecker (K : ValidityChecker) where
  (Description ProverDescription : Type)
  check : K.VerifierDescription → Description → Option Compared
  checkProver : K.VerifierDescription → K.ProverDescription →
    Description → ProverDescription → Option ℕ
  publishedSeparators : Description → ReferenceSeparators

/-! **Same-weights translators.** A _same-weights translator_ $U$ for the descriptions of a same-weights validity checker $L$ has two entries. The theorems are about that of FlashProve (`flashProveSameWeightsTranslator`).

- A map from a verifier description and a same-weights description to a keyed IOP (`KeyedIOP`), whose prover descriptions are pairs of one of $K$ and one of $L$.
- An oracle algorithm that checks domain separators (`DomainSeparators`) and three further domain separators against these two descriptions. -/
structure SameWeightsTranslator (L : SameWeightsChecker K) where
  translate : K.VerifierDescription → L.Description →
    KeyedIOP (K.ProverDescription × L.ProverDescription)
  checkSeparators : K.VerifierDescription → DomainSeparators → L.Description →
    ReferenceSeparators → DeterministicAlgorithm Bool

variable {L : SameWeightsChecker K} {U : SameWeightsTranslator L}

/-! **Same-weights parameters.** _Same-weights parameters_ consist of the following.

- Separated parameters (`SeparatedParameters`).
- A same-weights description that passes its check against the verifier description of the separated parameters, and the tensor selection that this check returns (`SameWeightsChecker`).
- Any three further domain separators.

Their model class is that of the separated parameters. -/
structure SameWeightsParameters (T : Translator K)
    (U : SameWeightsTranslator L) extends SeparatedParameters K T where
  sameWeights : L.Description
  compared : Compared
  sameWeightsPasses : L.check description sameWeights = some compared
  referenceSeparators : ReferenceSeparators

/-! **The joint separators of same-weights parameters.** Their _joint separators_ are the domain separators of the separated parameters, combined with the three further ones (`DomainSeparators.withReference`). -/
abbrev SameWeightsParameters.jointSeparators
    (pp : SameWeightsParameters T U) : DomainSeparators :=
  pp.separators.withReference pp.referenceSeparators

/-! **The keyed IOP of same-weights parameters.** Their _keyed IOP_ is that of the verifier description and the same-weights description (`SameWeightsTranslator`) under their joint separators (`KeyedIOP.under`). -/
abbrev SameWeightsParameters.translatedComparison
    (pp : SameWeightsParameters T U) :=
  (U.translate pp.description pp.sameWeights).under pp.jointSeparators

/-! **Passing separators of same-weights parameters.** Their domain separators _pass_ if the check of the translator $U$ accepts them. -/
abbrev SameWeightsParameters.allSeparatorsPass
    (pp : SameWeightsParameters T U) :=
  U.checkSeparators pp.description pp.separators pp.sameWeights
      pp.referenceSeparators

/-! **Same-weights parameters under the published separators.** These have the domain separators that are written in the verifier description and the same-weights description (`SeparatedParameters.published`). -/
def SameWeightsParameters.published (pp : SameWeightsParameters T U) :
    SameWeightsParameters T U :=
  { pp with
    toSeparatedParameters := pp.toSeparatedParameters.published
    referenceSeparators := L.publishedSeparators pp.sameWeights }

/-! **The same-weights argument.** The _same-weights argument_ is what the compiler (`KeyedIOP.compiled`) makes of the keyed IOP of same-weights parameters, for the same-weights relation and their tensor selection. Its indexer refuses unless their domain separators pass, and uses the joint separators. Its keys support the empty request alone. -/
def sameWeightsArgument (pp : SameWeightsParameters T U) :
    PreprocessingArgument sameWeightsRelation :=
  { ((U.translate pp.description pp.sameWeights).compiled ⟨id, id, id⟩
      pp.compared do
        pure (if ← pp.allSeparatorsPass then some pp.jointSeparators else none) :
      PreprocessingArgument sameWeightsRelation) with
    Serves _ r := r = emptyRequest }

/-! **Same-weights parameters for a prover.** _Same-weights parameters for a prover_ add two prover descriptions, one of $K$ and one of $L$, that pass their checks (`ValidityChecker`, `SameWeightsChecker`), and the _number of proofs_ that the second check returns. -/
structure SameWeightsProverParameters (T : Translator K)
    (U : SameWeightsTranslator L) extends SameWeightsParameters T U where
  proverDescription : K.ProverDescription × L.ProverDescription
  modelPasses : let (ofModel, _) := proverDescription
    (K.checkProverDescription description ofModel).isSome
  proofs : ℕ
  proverPasses : let (ofModel, own) := proverDescription
    L.checkProver description ofModel sameWeights own = some proofs

/-! **Specified providers of same-weights proofs.** Take a set of secrets of their IOP, each a pair of weights and reference weights. The _specified providers_ for it are the providers (`KeyedIOP.provider`) of the honest provers that the prover descriptions specify. -/
def SameWeightsProverParameters.providers (pp : SameWeightsProverParameters T U)
    (secrets : Set pp.translatedComparison.iop.Secrets) :
    Set (sameWeightsArgument pp.toSameWeightsParameters).Provider :=
  let I := U.translate pp.description pp.sameWeights
  {provider | ∃ x ∈ I.provers pp.proverDescription secrets,
    provider = { I.provider (R := sameWeightsRelation) ⟨id, id, id⟩
      pp.compared (pure none) x.provers x.join secrets with }}

/-! **Same-weights proofs under any parameters.** A _same-weights proof under any parameters_ consists of same-weights parameters (`SameWeightsParameters`), a batch layout, a request, a proof-string tuple (`ProofStrings`) with its commit keys, commit proofs and link proofs, and an opening of safeguard bits (`HolographicProtocol.checkSlot`). Its tensor selection is that of its parameters. -/
abbrev AnySameWeightsProof (T : Translator K) (U : SameWeightsTranslator L) :
    Type :=
  Σ pp : SameWeightsParameters T U,
    pp.translatedComparison.iop.BatchLayout × ProofRequest × ProofStrings ×
        Bytes
noncomputable abbrev AnySameWeightsProof.compared :
    AnySameWeightsProof T U → Compared :=
  fun ⟨pp, _⟩ => pp.compared

/-! **Accepted same-weights proofs.** Under digests $C$ for the weights and $M$ for the reference weights, such a proof is _accepted_ if its domain separators pass, and the full request check passes (`HolographicProtocol.checkAll`) under the empty index key (`IndexKey`). -/
def AnySameWeightsProof.accepted (C M : Commitment) :
    AnySameWeightsProof T U → DeterministicAlgorithm Bool
  | ⟨pp, p, r, proof, opening⟩ => do
    pure ((← pp.allSeparatorsPass) && (← decides
      (pp.translatedComparison.iop.checkAll C M r (p, {}, proof) opening)))

/-! **Soundness for reference weights.** Tensor extractors $\mathcal E$ and $\mathcal E'$ (`TensorExtractor`) and a reference extractor $\mathcal X$ (`ReferenceExtractor`) are _sound for reference weights_ with error $\varepsilon$ if the following holds.
Let a committer make at most $n$ hash queries, and return three things.

- A digest $M$ for reference weights, $j$ digests $C_1, \dots, C_j$ for weights, and $l$ digests for constraints.
- For each index $i \le j$, a same-weights proof under any parameters (`AnySameWeightsProof`).
- An adaptive adversary (`AdaptiveAdversary`), which makes at most $n'$ queries and sends at most $k$ proofs under any parameters (`AnyProof`), each with an index.
The committer is executed, with query log $Q$. The same-weights proof of each $i$ is checked under $C_i$ and $M$, and $i$ is _reference-matched_ if this proof is accepted. Then the adversary is executed. It isn't told these results, and learns which of its proofs are accepted, each under the digest $C_i$ of its index.
Let $x$ be a tensor selection and $Q'$ a query log. A request is _satisfied under the reference weights_ at $x$ and $Q'$, for a model class on tensors $s$, weights $W$ and constraints $G$, if two conditions are met.

- The request is satisfied for $s$, $W$ and $G$ (`SpecOnTensors.IsValid`).
- $\mathcal X(x, M, Q')$ consists of reference weights that equal $W$ at the compared tensors (`sameWeightsRelation`).
With probability at most $\varepsilon(l, j, n + n', k)$, both of the following are true for some prefix $Q'$ of $Q$ and some reference-matched index $i$, whose same-weights proof has the tensor selection $x$.

- The digest $M$ is announced in $Q'$ (`IsStable`).
- Some accepted proof with the index $i$ names one of the $l$ digests, and its request isn't satisfied (`AnyProof.RequestHolds`) for the condition that a request is satisfied under the reference weights at $x$ and $Q'$. Here weights and constraints are extracted by $\mathcal E$ and $\mathcal E'$ from $C_i$, the $l$ digests and $Q$. -/
def SoundForReference (T : Translator K) (U : SameWeightsTranslator L)
    (E E' : TensorExtractor) (X : ReferenceExtractor)
    (ε : (l j queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n n' k l j : ℕ) (committer : Bounded n
      ((Commitment × (Fin j → Commitment) × (Fin l → Commitment)) ×
        (Fin j → AnySameWeightsProof T U) ×
        {a : AdaptiveAdversary (Fin j × AnyProof T) Bool // a.Bound n' k})),
    Prob (do
        let (((M, C, named), comparisons, adversary), Q)
            ← committer.val.withTrace
        let tied ← ((List.finRange j).filterM fun i =>
          (comparisons i).accepted (C i) M).toRandomized
        let run ← adversary.val.run fun (i, π) => π.accepted (C i)
        let Holds x Q' (s : SpecOnTensors) W G r := s.Holds W G r ∧
          ∃ W' ∈ X x M Q', sameWeightsRelation.IsValid x W W' r
        pure (∃ Q' : Trace, Q' <+: Q ∧ List.ofFn M ∈ Q'.queries ∧
          ∃ i ∈ tied, ∃ π, ((i, π), true) ∈ run ∧
            ¬ π.RequestHolds (Holds (comparisons i).compared Q') E E' (C i)
              (.range named) Q))
      {won | won} ≤ ε l j (n + n') k

/-! **Soundness for commitments at any time.** A reference extractor $\mathcal X$ (`ReferenceExtractor`) and a tensor extractor $\mathcal E'$ (`TensorExtractor`) are _sound for commitments at any time_ with error $\varepsilon$ if the following holds.
Let a committer make at most $n$ hash queries, and return a digest $M$ for reference weights, $l$ further digests and an adaptive adversary (`AdaptiveAdversary`). The adversary makes at most $n'$ queries and sends at most $k$ submissions. Each consists of any digest $C$ for weights, and a proof of a request (`AnyProof`) or a same-weights proof (`AnySameWeightsProof`).
The committer is executed, with query log $Q$, and then the adversary. The adversary learns whether each proof of a request is accepted under $C$, and each same-weights proof under $C$ and $M$.
Consider the pairs of maps $\mathcal W$ and $\mathcal G$ from digests to tensors or nothing, such that $\mathcal W(D) = \mathcal X(\mathrm{all}, D, Q)$ and $\mathcal G(D) = \mathcal E'(D, Q)$ for $D = M$ and for each of the $l$ digests $D$.
With probability at most $\varepsilon(l, n + n', k)$, each such pair fails on some accepted submission, in one of two ways.

- The submission is a proof whose request isn't satisfied (`AnyProof.RequestHolds`) for $C$, the set of all digests and the condition that a request is satisfied on tensors (`SpecOnTensors.IsValid`). Here $\mathcal W$ and $\mathcal G$ take the place of the extractors.
- It is a same-weights proof with a tensor selection $x$, and the following fails: $\mathcal W(C)$ and $\mathcal X(x, M, Q)$ are tensors, which are equal at the compared tensors of $x$ (`sameWeightsRelation`). This relation doesn't depend on the request, so the empty request is used (`emptyRequest`). -/
def SoundForCommitmentsAtAnyTime (T : Translator K)
    (U : SameWeightsTranslator L) (X : ReferenceExtractor) (E' : TensorExtractor)
    (ε : (l queries submissions : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n n' k l : ℕ) (committer : Bounded n
      ((Commitment × (Fin l → Commitment)) ×
        {a : AdaptiveAdversary
            (Commitment × (AnyProof T ⊕ AnySameWeightsProof T U)) Bool //
          a.Bound n' k})),
    Prob (do
        let (((M, named), adversary), Q) ← committer.val.withTrace
        let run ← adversary.val.run fun
          | (C, .inl π) => π.accepted C
          | (C, .inr π) => π.accepted C M
        pure (∀ W G : Commitment → Option Tensors,
          (∀ D ∈ insert M (Set.range named),
            W D = X none D Q ∧ G D = E' D Q) →
          ∃ C, (∃ π, ((C, .inl π), true) ∈ run ∧
              ¬ π.RequestHolds SpecOnTensors.Holds (fun D _ => W D)
                (fun D _ => G D) C .univ Q) ∨
            ∃ π, ((C, .inr π), true) ∈ run ∧
              ¬ ∃ w ∈ W C, ∃ w' ∈ X π.compared M Q,
                sameWeightsRelation.IsValid π.compared w w' emptyRequest))
      {won | won} ≤ ε l (n + n') k

end Statements
