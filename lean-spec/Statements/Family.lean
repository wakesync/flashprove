-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Derive
import Statements.LabelsApart
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Inference protocols.** An _inference protocol_, or _protocol_, is a keyed IOP (`KeyedIOP`) with the following further data.

A model class (`Spec`), protocol parameters (`ProtocolParameters`) and tensor readers (`TensorReaders`).
The batch shapes of its length variants (`BatchShapes`).
An oracle algorithm that makes domain separators (`DomainSeparators`), one that checks given domain separators for a length variant, and fixed domain separators, the _published separators_.
A map that gives a prover file a proof bound (`ProofBound`) or none. In the first case the prover file _has a proof bound_. -/
structure InferenceProtocol (Prover : Type)
    extends toKeyed : KeyedIOP Prover where
  spec : Spec
  parameters : ProtocolParameters
  read : TensorReaders
  shapes : BatchShapes
  makeSeparators : DeterministicAlgorithm DomainSeparators
  checkSeparators : DomainSeparators → (variant : ℕ) →
    DeterministicAlgorithm Bool
  publishedSeparators : DomainSeparators
  proofBound : Prover → Option ProofBound

/-! **Protocol families.** A _protocol family_ $F$ consists of a set of _protocol names_, a type of prover files, and an inference protocol (`InferenceProtocol`) for each protocol name. A _protocol of_ $F$ is a protocol name with its inference protocol. -/
structure ProtocolFamily where
  (Name Prover : Type)
  protocol : Name → InferenceProtocol Prover

variable {F : ProtocolFamily} {D : Type}

/-! **The argument of an inference protocol.** The _argument of an inference protocol_ is its compiled IOP (`KeyedIOP.compiled`), for the served part of its model class (`Spec.served`) in the relation of model classes (`specRelation`). Tensors are read for the resolved class definition (`TensorReaders`), and the indexer makes the domain separators (`InferenceProtocol`). For whole model classes with a judge model, see `JudgedPair.argument`. -/
def InferenceProtocol.argument (P : InferenceProtocol D) :
    PreprocessingArgument specRelation :=
  let text := P.spec.resolvedText
  P.toKeyed.compiled
    { model := P.read.model text
      constraints G := { set := P.read.constraints text G, judges := [] }
      request := encode text }
    P.spec.served
    (some <$> P.makeSeparators)

/-! **Extractors for the argument of an inference protocol.** Two tensor extractors (`TensorExtractor`) define extractors for this argument. These extract tensors from the digest in a commitment, and read a model or constraints off the tensors. -/
def InferenceProtocol.extractor (P : InferenceProtocol D)
    (E E' : TensorExtractor) : P.argument.Extractor :=
  let text := P.spec.resolvedText
  ⟨fun (C, _) Q => (E C Q).map (P.read.model text),
    fun (C, _) Q => (E' C Q).map fun G =>
      { set := P.read.constraints text G, judges := [] }⟩

/-! **Specified providers.** For a prover file and a set of secrets, the _specified providers_ are the providers (`KeyedIOP.provider`) of the honest provers that belong to the prover file (`KeyedIOP`). -/
def InferenceProtocol.providers (P : InferenceProtocol D) (prover : D)
    (secrets : Set P.iop.Secrets) : Set P.argument.Provider :=
  {provider | ∃ x ∈ P.provers prover secrets,
    provider = P.toKeyed.provider _ _ _ x.provers x.join secrets}

/-! **Protocols with a prover.** A _protocol with a prover_ is a protocol of a family (`ProtocolFamily`) with a prover file that has a proof bound (`InferenceProtocol`). -/
structure ProtocolFamily.WithProver (F : ProtocolFamily) where
  name : F.Name
  prover : F.Prover
  bound : ProofBound
  hasBound : (F.protocol name).proofBound prover = some bound
abbrev ProtocolFamily.WithProver.protocol (pp : F.WithProver) :=
  F.protocol pp.name

/-! **Protocol generators.** A _protocol generator_ for a protocol family is any function that maps a model class and protocol parameters to a protocol with a prover (`ProtocolFamily.WithProver`), or to nothing. -/
abbrev ProtocolGenerator (F : ProtocolFamily) : Type :=
  Spec → ProtocolParameters → Option F.WithProver

/-! **Accepted generator inputs.** A model class and protocol parameters form an _accepted generator input_ if the generator maps them to a protocol for this model class and these protocol parameters, and their number of proofs (`ProtocolParameters.commitment`) is at most the number of batches in the proof bound, and at most $2^{15}$. -/
structure ProtocolGenerator.Accepted (G : ProtocolGenerator F) where
  spec : Spec
  parameters : ProtocolParameters
  accepted : ∃ pp ∈ G spec parameters,
    (pp.protocol.spec, pp.protocol.parameters) = (spec, parameters) ∧
    parameters.proofs ≤ min pp.bound.batches (2 ^ 15)

/-! **The generated protocol.** The _generated protocol_ of an accepted generator input is the generator's result. -/
def ProtocolGenerator.Accepted.generated {G : ProtocolGenerator F}
    (inputs : G.Accepted) : F.WithProver :=
  inputs.accepted.choose

/-! **Separated protocols.** A _separated protocol_ is a protocol of a family (`ProtocolFamily`) with any domain separators (`DomainSeparators`). -/
structure ProtocolFamily.Separated (F : ProtocolFamily) where
  name : F.Name
  separators : DomainSeparators
abbrev ProtocolFamily.Separated.protocol (pp : F.Separated) :=
  F.protocol pp.name

/-! **The model class on tensors of a separated protocol.** It is the model class under the tensor readers of the protocol (`Spec.onTensors`). -/
abbrev ProtocolFamily.Separated.onTensors (pp : F.Separated) :
    SpecOnTensors :=
  pp.protocol.spec.onTensors pp.protocol.read

/-! **The keyed IOP of a separated protocol.** It is the keyed IOP of the protocol under the domain separators (`KeyedIOP.under`). -/
abbrev ProtocolFamily.Separated.keyed (pp : F.Separated) :
    KeyedIOP F.Prover :=
  pp.protocol.toKeyed.under pp.separators

/-! **The IOP of a separated protocol.** This is the IOP in its keyed IOP. -/
abbrev ProtocolFamily.Separated.iop (pp : F.Separated) :
    HolographicProtocol :=
  pp.keyed.iop

/-! **Passing domain separators.** The domain separators _pass_ if they pass their check for each length variant (`InferenceProtocol`). -/
def ProtocolFamily.Separated.separatorsPass (pp : F.Separated) :
    DeterministicAlgorithm Bool :=
  (List.range pp.protocol.shapes.variants).allM
    (pp.protocol.checkSeparators pp.separators)

/-! **Checked keys.** This indexer refuses unless the domain separators pass, and then makes all keys (`HolographicProtocol.generateKeys`), the _checked keys_. -/
def ProtocolFamily.Separated.checkedKeys (pp : F.Separated) :
    DeterministicAlgorithm (Option pp.iop.Keys) := do
  unless ← pp.separatorsPass do return none
  pp.iop.generateKeys

/-! **A separated protocol under the published separators.** This is the same protocol with its published separators (`InferenceProtocol`). -/
def ProtocolFamily.Separated.published (pp : F.Separated) :
    F.Separated :=
  { pp with separators := pp.protocol.publishedSeparators }

/-! **Separated protocols with a prover.** These are separated protocols that are also protocols with a prover (`ProtocolFamily.WithProver`). -/
structure ProtocolFamily.SeparatedWithProver (F : ProtocolFamily)
    extends F.Separated, unseparated : F.WithProver

/-! **Binding on digests alone.** For a protocol family, two tensor extractors, one for each secret, are _binding on digests alone_ with error $\varepsilon$ if the following holds for either secret. After the checked keys of a separated protocol (`ProtocolFamily.Separated.checkedKeys`), the check that a commit string passes for a digest (`Encoding.passes`) is rarely fooled (`RarelyFooled`). A candidate forgery is wrong unless the tensors of a secret of the IOP are extracted from the digest. -/
def ProtocolFamily.BindsDigests (F : ProtocolFamily) (E E' : TensorExtractor)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  RarelyFooled (·.checkedKeys) ε
    (fun (pp : F.Separated) _ C =>
      pp.iop.weights.passes (ofSafeguard := false) pp.iop.drawString C)
    (fun pp C Q _ => ¬ ∃ w, pp.keyed.weights w ∈ E C Q) ∧
  RarelyFooled (·.checkedKeys) ε
    (fun (pp : F.Separated) _ C =>
      pp.iop.safeguard.passes (ofSafeguard := true) pp.iop.drawString C)
    fun pp C Q _ => ¬ ∃ g, pp.keyed.safeguard g ∈ E' C Q

/-! **Binding to openings, under any protocol.** Take an encoding for each separated protocol of a family, with a map from its secrets to tensors. A tensor extractor _binds openings_ with error $\varepsilon$ if the following holds. Let a committer make at most $n$ hash queries, and return a digest $C$ and an opener. The opener makes at most $n'$ queries and returns a separated protocol, a secret, and randomness with salts.
Let $Q$ be the committer's query log. With probability at most $\varepsilon(n + n')$, the domain separators pass for length variant $0$ (`InferenceProtocol`), $C$ is the commitment to the secret (`Encoding.commit`, `withWorkFallback`), and its tensors aren't what is extracted from $C$ and $Q$. -/
def ProtocolFamily.BindsOpenings (F : ProtocolFamily) (E : TensorExtractor)
    {Secret : F.Separated → Type} (S : ∀ pp, Encoding (Secret pp))
    (ofSafeguard : Bool) (tensors : ∀ pp, Secret pp → Tensors)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' : ℕ) (committer : Bounded n (Commitment × Bounded n'
      (Σ pp, Secret pp × (S pp).EncodingRandomness × Salts))),
    Prob (do
        let ((C, opener), Q) ← committer.val.withTrace
        let ⟨pp, w, ρ⟩ ← opener.val
        let separated ←
          (pp.protocol.checkSeparators pp.separators 0).toRandomized
        let made ← withWorkFallback do
          (S pp).commit ofSafeguard (← pp.iop.drawString) w ρ
        pure (separated = true ∧ made = C ∧ E C Q ≠ some (tensors pp w)))
      {won | won} ≤ ε (n + n')

/-! **Proofs under any protocol.** For a protocol family, a _proof under any protocol_ consists of a separated protocol (`ProtocolFamily.Separated`), a request to prove, a proof for its IOP (`HolographicProtocol.Proof`) and an opening. Its _length variant_ is that of the proof's batch layout, and it _names_ the digest for the constraints that the proof's proof-string tuple (`ProofStrings`) contains. -/
abbrev ProtocolFamily.AnyProof (F : ProtocolFamily) : Type :=
  Σ pp : F.Separated, ProofRequest × pp.iop.Proof × Bytes
abbrev ProtocolFamily.AnyProof.parameters : F.AnyProof → F.Separated :=
  fun ⟨pp, _⟩ => pp
abbrev ProtocolFamily.AnyProof.request : F.AnyProof → ProofRequest :=
  fun ⟨_, r, _⟩ => r

/-! **Accepted proofs.** A proof under any protocol is _accepted_ under a digest $C$ for the model if its domain separators pass for its length variant (`InferenceProtocol`), and the full request check (`HolographicProtocol.checkAll`) decides yes (`decides`) for $C$ and the digest that it names. -/
def ProtocolFamily.AnyProof.accepted (C : Commitment) :
    F.AnyProof → DeterministicAlgorithm Bool
  | ⟨pp, r, proof, opening⟩ => do
    let separated ← pp.protocol.checkSeparators pp.separators
      (pp.iop.indexOf proof.layout)
    pure (separated && (← decides (pp.iop.checkAll C
      proof.strings.safeguardCommitment r proof opening)))

/-! **Proofs whose request is satisfied.** Take a condition $\mathrm{Holds}$ as in `ProtocolFamily.SoundForAnyProofs`, extractors $\mathcal E$ and $\mathcal E'$, a digest $C$ for the model, a set of digests for constraints and a query log $Q$. Take a proof under any protocol, with model class on tensors $s$ and request $r$. Let $C'$ be the digest that the proof names. _Its request is satisfied_ for $C$ and the set if $C'$ lies outside the set, in which case nothing is claimed, or if both of the following are true.

- The request $r$ is well formed (`SpecOnTensors.WellFormed`) up to the length bound of the proof's length variant (`BatchShapes.longest`).
- Some secrets of the IOP have tensors $W$ and $G$ with $\mathcal E(C, Q) = W$, $\mathcal E'(C', Q) = G$ and $\mathrm{Holds}(s, W, G, r)$. -/
def ProtocolFamily.AnyProof.RequestHolds
    (Holds : SpecOnTensors → Tensors → Tensors → ProofRequest → Prop)
    (E E' : TensorExtractor) (C : Commitment)
    (named : Set Commitment) (Q : Trace) : F.AnyProof → Prop
  | ⟨pp, r, proof, _⟩ =>
    let (s, I) := (pp.onTensors, pp.keyed)
    let C' := proof.strings.safeguardCommitment
    C' ∈ named →
      s.WellFormed r
        (pp.protocol.shapes.longest (pp.iop.indexOf proof.layout)) ∧
      ∃ w g, I.weights w ∈ E C Q ∧ I.safeguard g ∈ E' C' Q ∧
        Holds s (I.weights w) (I.safeguard g) r

/-! **Soundness for many proofs, with any protocols, separators, keys and link proofs.** Take a protocol family, and a condition $\mathrm{Holds}$ on a model class on tensors, two families of tensors and a request to prove. Two tensor extractors (`TensorExtractor`) are _sound for any proofs_, for this condition and with error $\varepsilon$, if for each $l$ the following check is rarely fooled over many submissions (`RarelyFooledRepeatedly`) with error $\varepsilon(l, \cdot, \cdot)$.

- The commitments are a digest $C$ for the model and $l$ digests for constraints.
- A submission is a proof under any protocol (`ProtocolFamily.AnyProof`), and the check's response says whether it is accepted under $C$ (`ProtocolFamily.AnyProof.accepted`).
- A submission is wrong if it is accepted, names one of the $l$ digests, and its request isn't satisfied for $C$ and these digests (`ProtocolFamily.AnyProof.RequestHolds`). -/
def ProtocolFamily.SoundForAnyProofs (F : ProtocolFamily)
    (Holds : SpecOnTensors → Tensors → Tensors → ProofRequest → Prop)
    (E E' : TensorExtractor)
    (ε : (l queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ l, RarelyFooledRepeatedly
    (fun (C, (_ : Fin l → Commitment)) (π : F.AnyProof) => π.accepted C)
    (fun (C, named) Q π accepted =>
      accepted ∧ ¬ π.RequestHolds Holds E E' C (.range named) Q) (ε l)

/-! **Binding and soundness with two extractors.** Let $F$ be a protocol family (`ProtocolFamily`), and let $\mathcal E$ and $\mathcal E'$ be tensor extractors (`TensorExtractor`), the first for the model and the second for the constraints. The family $F$ _binds and is sound on tensors_ with $\mathcal E$ and $\mathcal E'$ if the following conditions hold.

- It is binding on digests alone (`ProtocolFamily.BindsDigests`) with the soundness error (`adaptiveSoundnessError`).
- $\mathcal E$ binds openings (`ProtocolFamily.BindsOpenings`) of weights, and $\mathcal E'$ of safeguards, both with the binding error for any protocol (`bindingErrorForAnyProtocol`).
- $\mathcal E$ and $\mathcal E'$ are sound for any proofs (`ProtocolFamily.SoundForAnyProofs`), for the condition that a request is satisfied on tensors (`SpecOnTensors.IsValid`), with the error for several commitments (`errorForManyCommitments`).
- The map from a digest and a query log to the results of $\mathcal E$ and $\mathcal E'$ is stable (`IsStable`) with the binding error for any protocol. -/
def ProtocolFamily.BindsAndIsSound (F : ProtocolFamily)
    (E E' : TensorExtractor) : Prop :=
  let b := bindingErrorForAnyProtocol
  F.BindsDigests E E' adaptiveSoundnessError ∧
  F.BindsOpenings E (·.iop.weights) (ofSafeguard := false)
    (·.keyed.weights) b ∧
  F.BindsOpenings E' (·.iop.safeguard) (ofSafeguard := true)
    (·.keyed.safeguard) b ∧
  F.SoundForAnyProofs SpecOnTensors.Holds E E' errorForManyCommitments ∧
  IsStable (fun C Q => (E C Q, E' C Q)) b

/-! **Proofs that meet their score.** Take a tensor extractor $\mathcal E$, a digest $C$ for the model and a query log $Q$. A proof under any protocol (`ProtocolFamily.AnyProof`), with model class on tensors $s$ and request $r$, _meets its score_ if both of the following hold.

- The request $r$ is well formed (`SpecOnTensors.WellFormed`) up to the length bound of the proof's length variant.
- Some weights of the IOP have tensors $W$ such that $\mathcal E(C, Q) = W$ and $r$ meets its score for $W$ (`SpecOnTensors.MeetsScore`). -/
def ProtocolFamily.AnyProof.MeetsScore (E : TensorExtractor) (C : Commitment)
    (Q : Trace) : F.AnyProof → Prop
  | ⟨pp, r, proof, _⟩ =>
    pp.onTensors.WellFormed r
      (pp.protocol.shapes.longest (pp.iop.indexOf proof.layout)) ∧
    ∃ w, let W := pp.keyed.weights w
      W ∈ E C Q ∧ pp.onTensors.MeetsScore W r

/-! **Non-vacuous protocols: secrets and valid requests exist.** A separated protocol is _non-vacuous_ if the following holds.

The IOP has weights and a safeguard, and the model class permits a score. Take any length variant, secrets with tensors $W$ and $G$, and permitted score number $c$. Consider the permitted requests (`SpecOnTensors.MeetsScore`) with score number $c$ that are well formed up to the length bound of the length variant and have the safeguard bits for $W$ and $G$ (`SpecOnTensors.bits`). Some such request is valid (`SpecOnTensors.IsValid`), and if $7 \mid c$, some such request isn't valid. -/
structure ProtocolFamily.Separated.HasSecrets (pp : F.Separated) :
    Prop where
  someSecrets : Nonempty pp.iop.Secrets
  someScore : pp.onTensors.scores ≠ []
  both : ∀ i < pp.protocol.shapes.variants, ∀ w g,
    ∀ c ∈ pp.onTensors.scores,
    let W := pp.keyed.weights w
    let G := pp.keyed.safeguard g
    let Fits r := r.score = c ∧ pp.onTensors.Permits r ∧
      pp.onTensors.WellFormed r
        (pp.protocol.shapes.longest i) ∧
      r.bits = pp.onTensors.bits W G r
    (∃ r, Fits r ∧ pp.onTensors.IsValid W G r) ∧
      (7 ∣ c → ∃ r, Fits r ∧ ¬ pp.onTensors.IsValid W G r)

/-! **Weights that represent a model.** Take a separated protocol (`ProtocolFamily.Separated`), and read tensors at its resolved class definition (`TensorReaders`). Weights $w$ of the IOP _represent_ a model $M$ if the following holds for the model $M'$ that is read off their tensors.

- If $M$ isn't in bf16, then $M'$ has the written form of $M$ (`KL.Eval.Network.written`).
- For all constraints that are members of the served part of the model class (`Spec.served`), there is a safeguard $g$ of the IOP such that $M$ with these constraints is equivalent (`Spec.Equivalent`) to $M'$ with what is read off the tensors of $g$. -/
def ProtocolFamily.Separated.Represents (pp : F.Separated)
    (w : pp.iop.Weights) (M : KL.Eval.LanguageModel) : Prop :=
  let s := pp.protocol.spec.served
  let text := pp.protocol.spec.resolvedText
  let M' := pp.protocol.read.model text (pp.keyed.weights w)
  let written : KL.Eval.LanguageModel → KL.Dsl.Model := fun
    | .transformer N | .hybrid N | .general N | .bf16 N => N.written
  ((written M).scheme ≠ .bf16 → written M' = written M) ∧
  ∀ values, specRelation.AreConstraints s values → ∃ g,
    s.Equivalent M values M'
      { set := pp.protocol.read.constraints text (pp.keyed.safeguard g)
        judges := [] }

/-! **Passing without a collision.** Take a hash function and two separated protocols (`ProtocolFamily.Separated`), each with the number of a length variant. Their domain separators _pass without a collision_ if both pass their check for these length variants (`InferenceProtocol`), and the hash function is injective on the queries of the two checks (`DeterministicAlgorithm.asked`). -/
def SeparatorsPassWithoutCollision (hash : Hash) (pp pp' : F.Separated)
    (i i' : ℕ) : Prop :=
  let A := pp.protocol.checkSeparators pp.separators i
  let A' := pp'.protocol.checkSeparators pp'.separators i'
  A.evaluate hash ∧ A'.evaluate hash ∧
    Set.InjOn hash (A.asked hash ∪ A'.asked hash)

end Statements
