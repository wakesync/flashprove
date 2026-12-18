-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Equality
import Statements.Code.JudgeRelation
import Statements.Code.PartialProving
import Statements.Code.Shared
import Statements.Deployments
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The checkers and translators of a multi-protocol system.** Multi-protocol systems are defined for any choice of the following.

- For batch provers: a validity checker, a translator and an extended prover check (`ValidityChecker`, `Translator`, `ExtendedProverCheck`).
- For judge models: a validity checker and a translator.
- For same-weights proofs: a same-weights validity checker and a same-weights translator (`SameWeightsChecker`, `SameWeightsTranslator`). -/
structure SystemTools where
  {K J : ValidityChecker}
  models : Translator K
  extended : ExtendedProverCheck K
  judges : Translator J
  {L : SameWeightsChecker K}
  comparisons : SameWeightsTranslator L

/-! **Compatibility checks.** A _compatibility check_ refuses or returns a bit. It is given the following.

- A sharing map.
- For each batch prover and each judge model, the verifier description, the prover description and the chosen proof bound.
- For each same-weights proof, the same-weights description and the prover description. -/
abbrev CompatibilityCheck (X : SystemTools) : Type :=
  ∀ w : SharingMap, (Fin w.batchProvers → X.K.VerifierDescription ×
      X.K.ProverDescription × ChosenProofBound) →
    (Fin w.judges → X.J.VerifierDescription ×
      X.J.ProverDescription × ChosenProofBound) →
    (Fin w.comparisons → X.L.Description × X.L.ProverDescription) → Option Bool

/-! **Multi-protocol systems.** A _multi-protocol system_, for given checkers and translators (`SystemTools`), consists of a sharing map (`SharingMap`) and the following.

- Extended parameters for each batch prover (`ExtendedParameters`), and parameters of a batch prover for each judge model (`BatchProverParameters`).
- For each same-weights proof, a same-weights description, a prover description and three domain separators (`ReferenceSeparators`). The two descriptions pass their validity checks together with the protocol descriptions of the proof's batch prover (`SameWeightsChecker`).
All these pass a compatibility check (`CompatibilityCheck`). The system is _encoding-uniform_ if the check returns the bit $1$. If it isn't, no length variant is marked as restricted.
Batch provers that share weights, or a safeguard, have the same commit-key label for it (`Encoding`). Same-weights proofs for one reference weight set have the same two labels for it. Of the batch labels of a same-weights proof and of a batch prover, neither is a prefix of the other. -/
structure MultiProtocolSystem (X : SystemTools) (check : CompatibilityCheck X)
    extends SharingMap where
  batchProver : Fin batchProvers → ExtendedParameters X.models X.extended
  judge : Fin judges → BatchProverParameters X.J X.judges
  comparison : Fin comparisons →
    Descriptions X.L.Description X.L.ProverDescription
  separators : Fin comparisons → ReferenceSeparators
  comparisonPasses : ∀ e, let pp := batchProver (batchProverOf e)
    (X.L.check pp.description (comparison e).verifier).isSome ∧
    (X.L.checkProver pp.description pp.proverDescription
      (comparison e).verifier (comparison e).prover).isSome
  uniform : Bool
  passes : uniform ∈ check toSharingMap
    (fun i => ((batchProver i).description, (batchProver i).proverDescription,
      (batchProver i).chosen))
    (fun j => ((judge j).description, (judge j).proverDescription,
      (judge j).chosen))
    comparison
  unrestricted : ¬ uniform → ∀ i c, ¬ (batchProver i).isRestricted c
  oneLabel : ∀ i j g, commitmentOf i g = commitmentOf j g →
    let label i := bif g then (batchProver i).iop.safeguard.label
      else (batchProver i).iop.weights.label
    label i = label j
  oneReference : ∀ e e', referenceOf e = referenceOf e' →
    (separators e).label = (separators e').label ∧
      (separators e).proofLabel = (separators e').proofLabel
  apart : ∀ e i p, let pp := batchProver i
    let label := pp.separators.batchLabel (pp.iop.indexOf p)
    let own := (separators e).batchLabel
    ¬ own <+: label ∧ ¬ label <+: own

/-! **The keyed system of a multi-protocol system.** A multi-protocol system gives a keyed system with the same sharing map.

- The proving component of a batch prover has the keyed IOP, the chosen proof bound and the restriction marks of its parameters. Its valid requests are those of its model class on tensors (`SpecOnTensors.IsValid`).
- The proving component of a judge model has the keyed IOP of its parameters, its chosen proof bound and no restriction marks. Its valid requests are the judged requests (`SpecOnTensors.IsJudged`).
- The IOP of a same-weights proof is translated from its same-weights description and the verifier description of its batch prover. It is taken under the domain separators of this batch prover, combined with the proof's own three (`DomainSeparators.withReference`). -/
abbrev MultiProtocolSystem.translated {X check}
    (z : MultiProtocolSystem X check) : KeyedSystem :=
  { z with
    component
      | .inl i => let pp := z.batchProver i
        ⟨pp.translated, pp.onTensors.IsValid, pp.chosen, pp.isRestricted⟩
      | .inr j => let pp := z.judge j
        ⟨pp.translated, pp.onTensors.IsJudged, pp.chosen, ⊥⟩
    comparison e := let pp := z.batchProver (z.batchProverOf e)
      (X.comparisons.translate pp.description
        (z.comparison e).verifier).iop.under
        (pp.separators.withReference (z.separators e)) }

/-! **System translators.** A _system translator_ is given a multi-protocol system, a set of secrets (`KeyedSystem.Secrets`) and a provability condition for each proving component (`HolographicProtocol.Provability`). It returns a set of provers (`KeyedSystem.Provers`), the _specified provers_. -/
structure SystemTranslator {X} (check : CompatibilityCheck X) where
  provers : ∀ z : MultiProtocolSystem X check, Set z.translated.Secrets →
    (∀ i, (z.translated.iop i).Provability) → Set z.translated.Provers

end Statements
