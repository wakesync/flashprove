-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Checkers
import Statements.Code.DescriptionTools
import Statements.Code.PickedDescriptions
import Statements.Core
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K} {D : Type}

/-! **Public parameters.** _Public parameters_ for a validity checker $K$ (`ValidityChecker`) consist of a model class, protocol parameters and a verifier description that passes the validity check for them. -/
structure PublicParameters (K : ValidityChecker) where
  spec : Spec
  parameters : ProtocolParameters
  description : K.VerifierDescription
  passes : K.checkVerifierDescription spec parameters description

/-! **Separated parameters.** For a translator $T$ (`Translator`), _separated parameters_ add any domain separators (`DomainSeparators`) to public parameters (`PublicParameters`). -/
structure SeparatedParameters (K) (T : Translator K)
    extends toPublicParameters : PublicParameters K where
  separators : DomainSeparators

/-! **The model class on tensors of separated parameters.** It is the model class under the tensor readers of $T$ (`Spec.onTensors`). -/
abbrev SeparatedParameters.onTensors (pp : SeparatedParameters K T) :
    SpecOnTensors :=
  pp.spec.onTensors T.read

/-! **The batch shapes of separated parameters.** They are read off the verifier description. -/
abbrev SeparatedParameters.shapes (pp : SeparatedParameters K T) :
    BatchShapes :=
  T.shapes pp.description

/-! **The keyed IOP of separated parameters.** It is read off the verifier description (`Translator`), and taken under the domain separators (`KeyedIOP.under`). -/
abbrev SeparatedParameters.translated (pp : SeparatedParameters K T) :
    KeyedIOP K.ProverDescription :=
  (T.translate pp.description).under pp.separators

/-! **The IOP of separated parameters.** This is the IOP of their keyed IOP. -/
abbrev SeparatedParameters.iop (pp : SeparatedParameters K T) :
    HolographicProtocol :=
  pp.translated.iop

/-! **Passing domain separators.** The domain separators _pass_ if they pass their check for each length variant (`Translator`). -/
def SeparatedParameters.separatorsPass (pp : SeparatedParameters K T) :
    DeterministicAlgorithm Bool :=
  (List.range pp.shapes.variants).allM
    (T.checkSeparators pp.description pp.separators)

/-! **Checked keys.** This indexer refuses unless the domain separators pass, and then makes all keys (`HolographicProtocol.generateKeys`), the _checked keys_. -/
def SeparatedParameters.checkedKeys (pp : SeparatedParameters K T) :
    DeterministicAlgorithm (Option pp.iop.Keys) := do
  unless ← pp.separatorsPass do return none
  pp.iop.generateKeys

/-! **Separated parameters under the published separators.** These have the domain separators that the verifier description contains (`ValidityChecker`). -/
def SeparatedParameters.published (pp : SeparatedParameters K T) :
    SeparatedParameters K T :=
  { pp with separators := K.publishedSeparators pp.description }

/-! **Public parameters for a prover.** These add to public parameters a prover description that passes the prover-description check, with the proof bound that the check returns (`ValidityChecker`). -/
structure ProverParameters (K : ValidityChecker)
    extends toPublicParameters : PublicParameters K where
  proverDescription : K.ProverDescription
  bound : ProofBound
  proverPasses : K.checkProverDescription description proverDescription =
    some bound

/-! **Separated parameters for a prover.** These are separated parameters that are also public parameters for a prover (`ProverParameters`). -/
structure SeparatedProverParameters (K) (T : Translator K)
    extends SeparatedParameters K T, unseparated : ProverParameters K

/-! **Binding on digests alone.** Two tensor extractors, one for each secret, are _binding on digests alone_ with error $\varepsilon$ if the following holds for either secret. After the checked keys of separated parameters (`SeparatedParameters.checkedKeys`), the check that a commit string passes for a digest (`Encoding.passes`) is rarely fooled (`RarelyFooled`). A candidate forgery is wrong unless the tensors of a secret of the IOP are extracted from the digest. -/
def BindsDigests (T : Translator K) (E E' : TensorExtractor)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  RarelyFooled (·.checkedKeys) ε
    (fun (pp : SeparatedParameters K T) _ C =>
      pp.iop.weights.passes (ofSafeguard := false) pp.iop.drawString C)
    (fun pp C Q _ => ¬ ∃ w, pp.translated.weights w ∈ E C Q) ∧
  RarelyFooled (·.checkedKeys) ε
    (fun (pp : SeparatedParameters K T) _ C =>
      pp.iop.safeguard.passes (ofSafeguard := true) pp.iop.drawString C)
    fun pp C Q _ => ¬ ∃ g, pp.translated.safeguard g ∈ E' C Q

/-! **Binding to openings, under any parameters.** Take an encoding for each choice of separated parameters, with a map from its secrets to tensors. A tensor extractor _binds openings_ with error $\varepsilon$ if the following holds. Let a committer make at most $n$ hash queries, and return a digest $C$ and an opener. The opener makes at most $n'$ queries and returns separated parameters, a secret, and randomness with salts.
Let $Q$ be the committer's query log. With probability at most $\varepsilon(n + n')$, the domain separators pass for length variant $0$ (`Translator`), $C$ is the commitment to the secret (`Encoding.commit`, `withWorkFallback`), and its tensors aren't what is extracted from $C$ and $Q$. -/
def BindsOpenings (T : Translator K) (E : TensorExtractor)
    {Secret : SeparatedParameters K T → Type} (S : ∀ pp, Encoding (Secret pp))
    (ofSafeguard : Bool) (tensors : ∀ pp, Secret pp → Tensors)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' : ℕ) (committer : Bounded n (Commitment × Bounded n'
      (Σ pp, Secret pp × (S pp).EncodingRandomness × Salts))),
    Prob (do
        let ((C, opener), Q) ← committer.val.withTrace
        let ⟨pp, w, ρ⟩ ← opener.val
        let separated ←
          (T.checkSeparators pp.description pp.separators 0).toRandomized
        let made ← withWorkFallback do
          (S pp).commit ofSafeguard (← pp.iop.drawString) w ρ
        pure (separated = true ∧ made = C ∧ E C Q ≠ some (tensors pp w)))
      {won | won} ≤ ε (n + n')

/-! **Proofs under any parameters.** For a translator, a _proof under any parameters_ consists of separated parameters (`SeparatedParameters`), a request to prove, a proof for their IOP (`HolographicProtocol.Proof`) and an opening. Its _length variant_ is that of the proof's batch layout, and it _names_ the digest for the constraints that the proof's proof-string tuple (`ProofStrings`) contains. -/
abbrev AnyProof (T : Translator K) : Type :=
  Σ pp : SeparatedParameters K T, ProofRequest × pp.iop.Proof × Bytes
abbrev AnyProof.parameters : AnyProof T → SeparatedParameters K T :=
  fun ⟨pp, _⟩ => pp
abbrev AnyProof.request : AnyProof T → ProofRequest :=
  fun ⟨_, r, _⟩ => r

/-! **Accepted proofs.** A proof under any parameters is _accepted_ under a digest $C$ for the model if its domain separators pass for its length variant (`Translator`), and the full request check (`HolographicProtocol.checkAll`) decides yes (`decides`) for $C$ and the digest that it names. -/
def AnyProof.accepted (C : Commitment) :
    AnyProof T → DeterministicAlgorithm Bool
  | ⟨pp, r, proof, opening⟩ => do
    let separated ← T.checkSeparators pp.description pp.separators
      (pp.iop.indexOf proof.layout)
    pure (separated && (← decides (pp.iop.checkAll C
      proof.strings.safeguardCommitment r proof opening)))

/-! **Proofs whose request is satisfied.** Take a condition $\mathrm{Holds}$ as in `SoundForAnyProofs`, extractors $\mathcal E$ and $\mathcal E'$, a digest $C$ for the model, a set of digests for constraints and a query log $Q$. Take a proof under any parameters, with model class on tensors $s$ and request $r$. Let $C'$ be the digest that the proof names. _Its request is satisfied_ for $C$ and the set if $C'$ lies outside the set, in which case nothing is claimed, or if both of the following are true.

- The request $r$ is well formed (`SpecOnTensors.WellFormed`) up to the length bound of the proof's length variant (`BatchShapes.longest`).
- Some secrets of the IOP have tensors $W$ and $G$ with $\mathcal E(C, Q) = W$, $\mathcal E'(C', Q) = G$ and $\mathrm{Holds}(s, W, G, r)$. -/
def AnyProof.RequestHolds
    (Holds : SpecOnTensors → Tensors → Tensors → ProofRequest → Prop)
    (E E' : TensorExtractor) (C : Commitment)
    (named : Set Commitment) (Q : Trace) : AnyProof T → Prop
  | ⟨pp, r, proof, _⟩ =>
    let (s, I) := (pp.onTensors, pp.translated)
    let C' := proof.strings.safeguardCommitment
    C' ∈ named →
      s.WellFormed r (pp.shapes.longest (pp.iop.indexOf proof.layout)) ∧
      ∃ w g, I.weights w ∈ E C Q ∧ I.safeguard g ∈ E' C' Q ∧
        Holds s (I.weights w) (I.safeguard g) r

/-! **Soundness for many proofs, with any parameters, keys and link proofs.** Take a translator, and a condition $\mathrm{Holds}$ on a model class on tensors, two families of tensors and a request to prove. Two tensor extractors (`TensorExtractor`) are _sound for any proofs_, for this condition and with error $\varepsilon$, if for each $l$ the following check is rarely fooled over many submissions (`RarelyFooledRepeatedly`) with error $\varepsilon(l, \cdot, \cdot)$.

- The commitments are a digest $C$ for the model and $l$ digests for constraints.
- A submission is a proof under any parameters (`AnyProof`), and the check's response says whether it is accepted under $C$ (`AnyProof.accepted`).
- A submission is wrong if it is accepted, names one of the $l$ digests, and its request isn't satisfied for $C$ and these digests (`AnyProof.RequestHolds`). -/
def SoundForAnyProofs (T : Translator K)
    (Holds : SpecOnTensors → Tensors → Tensors → ProofRequest → Prop)
    (E E' : TensorExtractor)
    (ε : (l queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ l, RarelyFooledRepeatedly
    (fun (C, (_ : Fin l → Commitment)) (π : AnyProof T) => π.accepted C)
    (fun (C, named) Q π accepted =>
      accepted ∧ ¬ π.RequestHolds Holds E E' C (.range named) Q) (ε l)

/-! **Non-vacuous parameters: secrets and valid requests exist.** Separated parameters are _non-vacuous_ if the following holds.

The IOP has weights and a safeguard, and the model class permits a score. Take any length variant, secrets with tensors $W$ and $G$, and permitted score number $c$. Consider the permitted requests (`SpecOnTensors.MeetsScore`) with score number $c$ that are well formed up to the length bound of the length variant and have the safeguard bits for $W$ and $G$ (`SpecOnTensors.bits`). Some such request is valid (`SpecOnTensors.IsValid`), and if $7 \mid c$, some such request isn't valid. -/
structure SeparatedParameters.HasSecrets (pp : SeparatedParameters K T) :
    Prop where
  someSecrets : Nonempty pp.iop.Secrets
  someScore : pp.onTensors.scores ≠ []
  both : ∀ i < pp.shapes.variants, ∀ w g, ∀ c ∈ pp.onTensors.scores,
    let W := pp.translated.weights w
    let G := pp.translated.safeguard g
    let Fits r := r.score = c ∧ pp.onTensors.Permits r ∧
      pp.onTensors.WellFormed r (pp.shapes.longest i) ∧
      r.bits = pp.onTensors.bits W G r
    (∃ r, Fits r ∧ pp.onTensors.IsValid W G r) ∧
      (7 ∣ c → ∃ r, Fits r ∧ ¬ pp.onTensors.IsValid W G r)

end Statements
