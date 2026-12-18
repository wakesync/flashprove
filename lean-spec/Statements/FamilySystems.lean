-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Deployments
import Statements.FamilyExtended
import Statements.FamilySameWeights
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The families of a multi-protocol system.** Multi-protocol systems are defined for any choice of two protocol families (`ProtocolFamily`), one for batch provers and one for judge models, with extended provers (`ExtendedProvers`) and a same-weights family (`SameWeightsFamily`) for the first. -/
structure SystemFamilies where
  (served judges : ProtocolFamily)
  extended : ExtendedProvers served
  comparisons : SameWeightsFamily served

/-! **Compatibility rules.** A _compatibility rule_ returns a bit or nothing, and _allows_ its input if it returns a bit. It is given the following.

- A sharing map.
- For each batch prover and each judge model, the protocol, the prover file and the chosen proof bound.
- For each same-weights proof, the same-weights protocol and the further prover file. -/
abbrev SystemFamilies.Compatibility (X : SystemFamilies) : Type :=
  ∀ w : SharingMap, (Fin w.batchProvers → X.served.Name ×
      X.served.Prover × ChosenProofBound) →
    (Fin w.judges → X.judges.Name × X.judges.Prover × ChosenProofBound) →
    (Fin w.comparisons → (Σ i, X.comparisons.Name i) ×
      X.comparisons.Prover) → Option Bool

/-! **Multi-protocol systems.** A _multi-protocol system_, for given families (`SystemFamilies`) and a compatibility rule, consists of a sharing map (`SharingMap`) and the following.

- Extended parameters for each batch prover (`ExtendedProvers.ForBatches`), and parameters of a batch prover for each judge model (`ProtocolFamily.ForBatches`).
- For each same-weights proof, a same-weights protocol over the protocol of its batch prover (`SameWeightsFamily`), a further prover file and three domain separators (`ReferenceSeparators`). The pair of the batch prover's prover file and the further one has a number of same-weights proofs (`SameWeightsProtocol`).
The compatibility rule (`SystemFamilies.Compatibility`) returns a bit on these. The system is _encoding-uniform_ if this bit is $1$. If it isn't, no length variant is marked as restricted.
Batch provers that share weights, or a safeguard, have the same commit-key label for it (`Encoding`). Same-weights proofs for one reference weight set have the same two labels for it. Of the batch labels of a same-weights proof and of a batch prover, neither is a prefix of the other. -/
structure ProtocolSystem (X : SystemFamilies) (check : X.Compatibility)
    extends SharingMap where
  batchProver : Fin batchProvers → X.extended.ForBatches
  judge : Fin judges → X.judges.ForBatches
  comparison : ∀ e,
    X.comparisons.Name (batchProver (batchProverOf e)).name
  comparisonProver : Fin comparisons → X.comparisons.Prover
  separators : Fin comparisons → ReferenceSeparators
  hasProofs : ∀ e, ((X.comparisons.protocol (comparison e)).proofs
    ((batchProver (batchProverOf e)).prover, comparisonProver e)).isSome
  uniform : Bool
  passes : uniform ∈ check toSharingMap
    (fun i => ((batchProver i).name, (batchProver i).prover,
      (batchProver i).chosen))
    (fun j => ((judge j).name, (judge j).prover,
      (judge j).chosen))
    fun e => (⟨_, comparison e⟩, comparisonProver e)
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
- The IOP of a same-weights proof is that of its same-weights protocol. It is taken under the domain separators of its batch prover, combined with the proof's own three (`DomainSeparators.withReference`). -/
abbrev ProtocolSystem.keyed {X check}
    (z : ProtocolSystem X check) : KeyedSystem :=
  { z with
    component
      | .inl i => let pp := z.batchProver i
        ⟨pp.keyed, pp.onTensors.IsValid, pp.chosen, pp.isRestricted⟩
      | .inr j => let pp := z.judge j
        ⟨pp.keyed, pp.onTensors.IsJudged, pp.chosen, ⊥⟩
    comparison e := let pp := z.batchProver (z.batchProverOf e)
      (X.comparisons.protocol (z.comparison e)).iop.under
        (pp.separators.withReference (z.separators e)) }

/-! **Specified provers of multi-protocol systems.** This is a map that is given a multi-protocol system (`ProtocolSystem`), a set of secrets (`KeyedSystem.Secrets`) and a provability condition for each proving component (`HolographicProtocol.Provability`). It returns a set of provers (`KeyedSystem.Provers`), the _specified provers_. -/
structure SystemProvers {X : SystemFamilies} (check : X.Compatibility) where
  provers : ∀ z : ProtocolSystem X check, Set z.keyed.Secrets →
    (∀ i, (z.keyed.iop i).Provability) → Set z.keyed.Provers

end Statements
