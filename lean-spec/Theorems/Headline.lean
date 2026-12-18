-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Derive
import Proofs.Pair.Headline
import Proofs.Pair.Members
import Proofs.Pair.Seals
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Binding and soundness: commitments bind, and accepted requests are satisfied.** There are two tensor extractors (`TensorExtractor`), one for the model and one for the constraints, such that the following holds for FlashProve (`flashProveArgument`), with the extractors that they give (`TensorExtractor.reading`) and the soundness error (`adaptiveSoundnessError`). FlashProve is for the served part of a model class (`Spec.served`). A request is _satisfied_ if it is valid and the model and the constraints are members of this part (`IndexedRelation.Holds`).

It is binding and sound (`PreprocessingArgument.Binding`, `PreprocessingArgument.Sound`) on all public parameters (`PublicParameters`).
Under any domain separators, keys and link proofs, and for many proofs, it binds and is sound on tensors (`BindsAndIsSound`). -/
theorem flashProveBindsAndIsSound :
    let T : Translator validityChecker.core := translator.core
    let ε := adaptiveSoundnessError
    ∃ E E' : TensorExtractor, let X := E.reading E' T
      (PreprocessingArgument.Binding X ε ∧ PreprocessingArgument.Sound X ε) ∧
      BindsAndIsSound T E E' := by
  with_reducible_and_instances exact @Proved.flashProveBindsAndIsSound

/-! **Completeness: valid requests are accepted.** Take public parameters for a prover (`ProverParameters`), and FlashProve on them.

The indexer makes at most $2^{54}$ hash queries, and for every hash function it makes keys without refusing. The protocol parameters have at least one declared length (`ProtocolParameters.commitment`). Let the verifier description pass the key-coverage check (`ValidityChecker`). Then for each declared length $n$, some key supports every request for which there are a model and constraints such that both of the following hold.

- The request is satisfied for the served part of the model class with this model and these constraints (`IndexedRelation.Holds`).
- Its prompt, its output and the added tokens of these constraints (`KL.Eval.ConstraintSet.addedTokens`) have fewer than $n$ tokens together.
There is a specified provider for the set of all secrets (`ProverParameters.providers`). For any set of secrets, every specified provider is complete (`PreprocessingArgument.Provider.Complete`), and has the query bound $2^{55}$ (`PreprocessingArgument.Provider.QueryBound`). -/
theorem flashProveIsComplete (pp : ProverParameters validityChecker.core) :
    let T := translator.core
    let A := flashProveArgument T pp.toPublicParameters
    let s := pp.spec.served
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧
      (∀ hash, (A.index.evaluate hash).isSome) ∧ pp.parameters.lengths ≠ [] ∧ (
      validityChecker.core.coversKeys pp.spec pp.parameters pp.description →
      ∀ n ∈ pp.parameters.lengths, ∃ key, ∀ M values r,
        specRelation.Holds s M values r →
        r.text.length + values.set.addedTokens < n →
          A.Serves key r)) ∧
    (pp.providers T .univ).Nonempty ∧
    ∀ secrets, ∀ provider ∈ pp.providers T secrets,
      provider.QueryBound (2 ^ 55) ∧ provider.Complete := by
  with_reducible_and_instances exact @Proved.flashProveIsComplete _ pp

/-! **The secrets that can be committed are the members of the model class, up to equivalence.** Take public parameters for a prover (`ProverParameters`), and a specified provider for the set of all secrets (`ProverParameters.providers`).

Its models and constraints are members of the served part of the model class (`Spec.served`).
For each pair of members, a model and constraints, the provider's domain (`PreprocessingArgument.Provider`) has an equivalent pair (`Spec.Equivalent`), whose model depends only on the given model. If the given model isn't in bf16 (bfloat16), the equivalent model has the same written form (`KL.Eval.Network.written`), and so the same quantization scheme, depth, block types and sizes.
The provider's domain isn't empty. For each pair in it, some key supports a valid request. Let a valid request for this pair have the sum level $0$ (`KL.Eval.Score`). Then there are a valid request with the same score and a replacement for its output with two properties. Some key supports the altered request with some safeguard bits, and no safeguard bits make the altered request valid. -/
theorem secretsAreMembers (pp : ProverParameters validityChecker.core) :
    let R := specRelation
    let s := pp.spec.served
    ∀ P ∈ pp.providers translator.core .univ,
      ((∀ w, R.IsModel s (P.model w)) ∧
        ∀ g, R.AreConstraints s (P.constraints g)) ∧
      (let written : KL.Eval.LanguageModel → KL.Dsl.Model := fun
        | .transformer N | .hybrid N | .general N | .bf16 N => N.written
      ∀ M, R.IsModel s M → ∃ w,
        ((written M).scheme ≠ .bf16 → written (P.model w) = written M) ∧
        ∀ values, R.AreConstraints s values → ∃ g, P.Holds w g ∧
          s.Equivalent M values (P.model w) (P.constraints g)) ∧
      (∃ w g, P.Holds w g) ∧ ∀ w g, P.Holds w g →
        let A := flashProveArgument translator.core
            pp.toPublicParameters
        let IsValid := R.IsValid s (P.model w) (P.constraints g)
        (∃ key r, A.Serves key r ∧ IsValid r) ∧
        ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply,
          IsValid r' ∧ r'.score = r.score ∧
          (∃ key bits, A.Serves key { r' with reply, bits }) ∧
          ∀ bits, ¬ IsValid { r' with reply, bits } := by
  with_reducible_and_instances exact @Proved.secretsAreMembers _ pp

/-! **Equal committed parts of two model classes give the same constraints, and the same model up to the model variant.** Take two values of the public parameters (`PublicParameters`), and the translator's tensor readers (`TensorReaders`) for their resolved class definitions.

Let the model classes have the same committed part for the weights (`Spec.part`), and let $W$ be the tensors of some weights in both IOPs. If the model classes name the same model variant (`KL.Dsl.Model`), the same model is read off $W$ for both. Otherwise the models are equal, or one is a model variant of the other, at some context length and softmax rule (`KL.Eval.Bf16.variant`).
If the model classes have the same committed part for the safeguard, the same constraints are read off all tensors for both. -/
theorem readersReadParts (pp pp' : PublicParameters validityChecker.core) :
    let T := translator.core
    let (s, s') := (pp.spec, pp'.spec)
    (s.part .model = s'.part .model → ∀ w w',
      let W := (T.translate pp.description).weights w
      W = (T.translate pp'.description).weights w' →
      let M := T.read.model s.resolvedText W
      let M' := T.read.model s'.resolvedText W
      let Varies (M M' : KL.Eval.LanguageModel) :=
        ∃ N context softmax, M = .bf16 N ∧
        M' = .bf16 (KL.Eval.Bf16.variant N context softmax)
      M = M' ∨ s.proves ≠ s'.proves ∧ (Varies M M' ∨ Varies M' M)) ∧
    (s.part .constraints = s'.part .constraints →
      T.read.constraints s.resolvedText =
        T.read.constraints s'.resolvedText) := by
  with_reducible_and_instances exact @Proved.readersReadParts _ pp pp'

/-! **The indexer's domain separators pass their check, and with BLAKE2b give the IOP of the published ones.** For all public parameters, the algorithm for domain separators (`Translator`) makes at most $2^{12}$ hash queries. For every hash function its result passes the check of domain separators (`SeparatedParameters.separatorsPass`), and with BLAKE2b (`blake2bHash`) it gives the same IOP as the published separators. -/
theorem separatorsArePublished
    (pp : PublicParameters validityChecker.core) :
    let T := translator.core
    let made := T.separators pp.description
    made.toRandomized.QueryBound (2 ^ 12) ∧
    (∀ hash, (SeparatedParameters.separatorsPass (T := T)
      ⟨pp, made.evaluate hash⟩).evaluate hash = true) ∧
    let I := T.translate pp.description
    I.iop.under (made.evaluate blake2bHash) =
      I.iop.under
        (validityChecker.core.publishedSeparators pp.description) := by
  with_reducible_and_instances exact @Proved.separatorsArePublished pp

/-! **Zero knowledge: proofs of valid requests reveal nothing more.** There is a simulator for each value of the public parameters for a prover (`ProverParameters`) such that the following holds. In any family of such parameters, specified providers (`ProverParameters.providers`) have zero knowledge (`StatefulProver.ZeroKnowledge`) for up to $N$ proofs. Here $N$ is the number of batches in the proof bound (`ProofBound`) or $2^{15}$, whichever is less, and it is at least $2^{13}$. The error at $n$ hash queries and $k$ proofs is $\zeta(n, k) + k n / 2^{230}$ (`zeroKnowledgeErrorAt`).
For every protocol generator, the same holds with a simulator for each accepted generator input, a pair of a model class and protocol parameters (`Generator.Accepted`), where $N$ is the number of proofs in the protocol parameters (`ProtocolParameters.commitment`), which may be below $2^{13}$. -/
theorem flashProveHides :
    let K := validityChecker.core
    let T := translator.core
    let A (pp : ProverParameters K) :=
      flashProveArgument T pp.toPublicParameters
    let Hides {X : Type} (pp : X → ProverParameters K) (N : X → ℕ) :=
      ∃ simulator : ∀ x, StatefulSimulator (A (pp x)).Keys
          (A (pp x)).Published ((A (pp x)).KeyName × Request)
          (A (pp x)).Proof,
        ∀ (ι : Type) (x : ι → X) (provider : ∀ i, (A (pp (x i))).Provider),
        (∀ i, ∃ secrets, provider i ∈ (pp (x i)).providers T secrets) →
        StatefulProver.ZeroKnowledge (fun i => (A (pp (x i))).index)
          (provider · |>.stateful) (simulator <| x ·) (N <| x ·)
          fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230
    let N (pp : ProverParameters K) := min pp.bound.batches (2 ^ 15)
    ((∀ pp, 2 ^ 13 ≤ N pp) ∧ Hides id N) ∧
    ∀ G : Generator K,
      Hides (X := G.Accepted) (·.derived) (·.parameters.proofs) := by
  with_reducible_and_instances exact @Proved.flashProveHides _

/-! **For one protocol generator, equal committed parts of model classes and equal commitment parameters give equal commit keys.** Take the parameters that a protocol generator derives (`Generator.derive`) for two model classes and protocol parameters with the same commitment parameters (`ProtocolParameters.commitment`). If their model classes have the same committed part for the weights (`Spec.part`), then for every hash function their indexers make the same commit key for the weights, and both verifiers of commit proofs accept the same inputs. The same holds for the safeguard. -/
theorem oneCommitKey (G : Generator validityChecker.core) (s s' : Spec)
    (par par' : ProtocolParameters)
    (same : par.commitment = par'.commitment) (hash : Hash) :
    ∀ pp ∈ G.derive s par, ∀ pp' ∈ G.derive s' par',
    let A := flashProveArgument translator.core
        pp.toPublicParameters
    let A' := flashProveArgument translator.core
        pp'.toPublicParameters
    ∀ (model constraints : CommitKey) further,
      ((model, constraints), further) ∈ A.index.evaluate hash →
    ∀ (model' constraints' : CommitKey) further',
      ((model', constraints'), further') ∈ A'.index.evaluate hash →
      (s.part .model = s'.part .model →
        model = model' ∧
        ∀ (k : CommitKey) (C : Commitment × Bytes) (π : Bytes),
          (A.model.verify k C π).evaluate hash =
            (A'.model.verify k C π).evaluate hash) ∧
      (s.part .constraints = s'.part .constraints →
        constraints = constraints' ∧
        ∀ (k : CommitKey) (C : Commitment × Bytes) (π : Bytes),
          (A.constraints.verify k C π).evaluate hash =
            (A'.constraints.verify k C π).evaluate hash) := by
  with_reducible_and_instances exact @Proved.oneCommitKey G s s' par par' same hash

end Statements
