-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Equality
import Statements.FamilyBatches
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {F : ProtocolFamily}

/-! **Same-weights protocols.** A _same-weights protocol_ is a keyed IOP (`KeyedIOP`), whose secrets are meant to be weights and reference weights, with the following further data.

- A tensor selection (`Compared`).
- An oracle algorithm that checks domain separators (`DomainSeparators`) together with three further ones, two for the reference weights and one for batches (`ReferenceSeparators`), and three fixed ones of this kind, the published ones.
- For each prover file, a number of same-weights proofs or none. -/
structure SameWeightsProtocol (Prover : Type)
    extends toKeyed : KeyedIOP Prover where
  compared : Compared
  checkSeparators : DomainSeparators → ReferenceSeparators →
    DeterministicAlgorithm Bool
  publishedSeparators : ReferenceSeparators
  proofs : Prover → Option ℕ

/-! **Same-weights families.** A _same-weights family_ $U$ over a protocol family $F$ has a type of further prover files and, for each protocol of $F$, a set of names, each with a same-weights protocol (`SameWeightsProtocol`). Their prover files are pairs of a prover file of $F$ and a further one. -/
structure SameWeightsFamily (F : ProtocolFamily) where
  Name : F.Name → Type
  Prover : Type
  protocol : ∀ {i}, Name i → SameWeightsProtocol (F.Prover × Prover)

variable {U : SameWeightsFamily F}

/-! **Separated same-weights protocols.** A _separated same-weights protocol_ consists of a separated protocol (`ProtocolFamily.Separated`), a same-weights protocol over it (`SameWeightsFamily`) and any three further domain separators. Its model class is that of the separated protocol, and its tensor selection that of the same-weights protocol. -/
structure SameWeightsFamily.Separated (U : SameWeightsFamily F)
    extends toServed : F.Separated where
  sameWeights : U.Name name
  referenceSeparators : ReferenceSeparators
abbrev SameWeightsFamily.Separated.comparison (pp : U.Separated) :=
  U.protocol pp.sameWeights
abbrev SameWeightsFamily.Separated.compared (pp : U.Separated) :=
  pp.comparison.compared

/-! **The joint separators of a separated same-weights protocol.** Its _joint separators_ are the domain separators of the separated protocol, combined with the three further ones (`DomainSeparators.withReference`). -/
abbrev SameWeightsFamily.Separated.jointSeparators
    (pp : U.Separated) : DomainSeparators :=
  pp.separators.withReference pp.referenceSeparators

/-! **The keyed IOP of a separated same-weights protocol.** Its keyed IOP is that of the same-weights protocol (`SameWeightsProtocol`) under the joint separators (`KeyedIOP.under`). -/
abbrev SameWeightsFamily.Separated.keyedComparison
    (pp : U.Separated) :=
  pp.comparison.toKeyed.under pp.jointSeparators

/-! **Passing separators of a separated same-weights protocol.** Its domain separators _pass_ if the check of the same-weights protocol accepts them. -/
abbrev SameWeightsFamily.Separated.allSeparatorsPass
    (pp : U.Separated) :=
  pp.comparison.checkSeparators pp.separators pp.referenceSeparators

/-! **A separated same-weights protocol under the published separators.** This has the same two protocols, with the published separators of both (`InferenceProtocol`, `SameWeightsProtocol`). -/
def SameWeightsFamily.Separated.published (pp : U.Separated) :
    U.Separated :=
  { pp with
    separators := pp.protocol.publishedSeparators
    referenceSeparators := pp.comparison.publishedSeparators }

/-! **The same-weights argument.** The _same-weights argument_ is what the compiler (`KeyedIOP.compiled`) makes, for a separated same-weights protocol, of the keyed IOP of its same-weights protocol (`SameWeightsProtocol`), for the same-weights relation and its tensor selection. The indexer refuses unless the domain separators pass, and uses the joint separators. The keys support the empty request alone. -/
def SameWeightsFamily.Separated.argument (pp : U.Separated) :
    PreprocessingArgument sameWeightsRelation :=
  { (pp.comparison.toKeyed.compiled ⟨id, id, id⟩
      pp.compared do
        pure (if ← pp.allSeparatorsPass then some pp.jointSeparators else none) :
      PreprocessingArgument sameWeightsRelation) with
    Serves _ r := r = emptyRequest }

/-! **Separated same-weights protocols with a prover.** A _separated same-weights protocol with a prover_ adds a pair of prover files (`SameWeightsFamily`). The first has a proof bound (`InferenceProtocol`), and the pair has a number of same-weights proofs (`SameWeightsProtocol`). -/
structure SameWeightsFamily.SeparatedWithProver (U : SameWeightsFamily F)
    extends U.Separated where
  prover : F.Prover × U.Prover
  hasBound : let (ofModel, _) := prover
    ((F.protocol name).proofBound ofModel).isSome
  proofs : ℕ
  hasProofs : (U.protocol sameWeights).proofs prover = some proofs

/-! **Specified providers of same-weights proofs.** Take a set of secrets of its IOP, each a pair of weights and reference weights. The _specified providers_ for it are the providers (`KeyedIOP.provider`) of the honest provers that belong to the pair of prover files. -/
def SameWeightsFamily.SeparatedWithProver.providers (pp : U.SeparatedWithProver)
    (secrets : Set pp.keyedComparison.iop.Secrets) :
    Set pp.toSeparated.argument.Provider :=
  let I := pp.comparison.toKeyed
  {provider | ∃ x ∈ I.provers pp.prover secrets,
    provider = { I.provider (R := sameWeightsRelation) ⟨id, id, id⟩
      pp.compared (pure none) x.provers x.join secrets with }}

/-! **Same-weights proofs under any protocol.** A _same-weights proof under any protocol_ consists of a separated same-weights protocol (`SameWeightsFamily.Separated`), a batch layout, a request, a proof-string tuple (`ProofStrings`) with its commit keys, commit proofs and link proofs, and an opening of safeguard bits (`HolographicProtocol.checkSlot`). Its tensor selection is that of this protocol. -/
abbrev SameWeightsFamily.AnyProof (U : SameWeightsFamily F) :
    Type :=
  Σ pp : U.Separated,
    pp.keyedComparison.iop.BatchLayout × ProofRequest × ProofStrings ×
        Bytes
noncomputable abbrev SameWeightsFamily.AnyProof.compared :
    U.AnyProof → Compared :=
  fun ⟨pp, _⟩ => pp.compared

/-! **Accepted same-weights proofs.** Under digests $C$ for the weights and $M$ for the reference weights, such a proof is _accepted_ if its domain separators pass, and the full request check passes (`HolographicProtocol.checkAll`) under the empty index key (`IndexKey`). -/
def SameWeightsFamily.AnyProof.accepted (C M : Commitment) :
    U.AnyProof → DeterministicAlgorithm Bool
  | ⟨pp, p, r, proof, opening⟩ => do
    pure ((← pp.allSeparatorsPass) && (← decides
      (pp.keyedComparison.iop.checkAll C M r (p, {}, proof) opening)))

/-! **Soundness for reference weights.** For a same-weights family (`SameWeightsFamily`), tensor extractors $\mathcal E$ and $\mathcal E'$ (`TensorExtractor`) and a reference extractor $\mathcal X$ (`ReferenceExtractor`) are _sound for reference weights_ with error $\varepsilon$ if the following holds.
Let a committer make at most $n$ hash queries, and return three things.

- A digest $M$ for reference weights, $j$ digests $C_1, \dots, C_j$ for weights, and $l$ digests for constraints.
- For each index $i \le j$, a same-weights proof under any protocol (`SameWeightsFamily.AnyProof`).
- An adaptive adversary (`AdaptiveAdversary`), which makes at most $n'$ queries and sends at most $k$ proofs under any protocol (`ProtocolFamily.AnyProof`), each with an index.
The committer is executed, with query log $Q$. The same-weights proof of each $i$ is checked under $C_i$ and $M$, and $i$ is _reference-matched_ if this proof is accepted. Then the adversary is executed. It isn't told these results, and learns which of its proofs are accepted, each under the digest $C_i$ of its index.
Let $x$ be a tensor selection and $Q'$ a query log. A request is _satisfied under the reference weights_ at $x$ and $Q'$, for a model class on tensors $s$, weights $W$ and constraints $G$, if two conditions are met.

- The request is satisfied for $s$, $W$ and $G$ (`SpecOnTensors.IsValid`).
- $\mathcal X(x, M, Q')$ consists of reference weights that equal $W$ at the compared tensors (`sameWeightsRelation`).
With probability at most $\varepsilon(l, j, n + n', k)$, both of the following are true for some prefix $Q'$ of $Q$ and some reference-matched index $i$, whose same-weights proof has the tensor selection $x$.

- The digest $M$ is announced in $Q'$ (`IsStable`).
- Some accepted proof with the index $i$ names one of the $l$ digests, and its request isn't satisfied (`ProtocolFamily.AnyProof.RequestHolds`) for the condition that a request is satisfied under the reference weights at $x$ and $Q'$. Here weights and constraints are extracted by $\mathcal E$ and $\mathcal E'$ from $C_i$, the $l$ digests and $Q$. -/
def SameWeightsFamily.SoundForReference (U : SameWeightsFamily F)
    (E E' : TensorExtractor) (X : ReferenceExtractor)
    (ε : (l j queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n n' k l j : ℕ) (committer : Bounded n
      ((Commitment × (Fin j → Commitment) × (Fin l → Commitment)) ×
        (Fin j → U.AnyProof) ×
        {a : AdaptiveAdversary (Fin j × F.AnyProof) Bool // a.Bound n' k})),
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

/-! **Soundness for commitments at any time.** For a same-weights family (`SameWeightsFamily`), a reference extractor $\mathcal X$ (`ReferenceExtractor`) and a tensor extractor $\mathcal E'$ (`TensorExtractor`) are _sound for commitments at any time_ with error $\varepsilon$ if the following holds.
Let a committer make at most $n$ hash queries, and return a digest $M$ for reference weights, $l$ further digests and an adaptive adversary (`AdaptiveAdversary`). The adversary makes at most $n'$ queries and sends at most $k$ submissions. Each consists of any digest $C$ for weights, and a proof of a request (`ProtocolFamily.AnyProof`) or a same-weights proof (`SameWeightsFamily.AnyProof`).
The committer is executed, with query log $Q$, and then the adversary. The adversary learns whether each proof of a request is accepted under $C$, and each same-weights proof under $C$ and $M$.
Consider the pairs of maps $\mathcal W$ and $\mathcal G$ from digests to tensors or nothing, such that $\mathcal W(D) = \mathcal X(\mathrm{all}, D, Q)$ and $\mathcal G(D) = \mathcal E'(D, Q)$ for $D = M$ and for each of the $l$ digests $D$.
With probability at most $\varepsilon(l, n + n', k)$, each such pair fails on some accepted submission, in one of two ways.

- The submission is a proof whose request isn't satisfied (`ProtocolFamily.AnyProof.RequestHolds`) for $C$, the set of all digests and the condition that a request is satisfied on tensors (`SpecOnTensors.IsValid`). Here $\mathcal W$ and $\mathcal G$ take the place of the extractors.
- It is a same-weights proof with a tensor selection $x$, and the following fails: $\mathcal W(C)$ and $\mathcal X(x, M, Q)$ are tensors, which are equal at the compared tensors of $x$ (`sameWeightsRelation`). This relation doesn't depend on the request, so the empty request is used (`emptyRequest`). -/
def SameWeightsFamily.SoundForCommitmentsAtAnyTime
    (U : SameWeightsFamily F) (X : ReferenceExtractor) (E' : TensorExtractor)
    (ε : (l queries submissions : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n n' k l : ℕ) (committer : Bounded n
      ((Commitment × (Fin l → Commitment)) ×
        {a : AdaptiveAdversary
            (Commitment × (F.AnyProof ⊕ U.AnyProof)) Bool //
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
