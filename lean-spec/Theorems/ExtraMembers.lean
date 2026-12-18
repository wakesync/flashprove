-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Represented
import Proofs.Further.Members
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **Up to equivalence, each member can be committed, also with renewed working copies and on shared commitments.** Here a _member_ is a model that is a member of the served part of a model class (`Spec.served`). Take two values of the separated parameters (`SeparatedParameters`), a member $M$ for the first and weights for the second. The weights _cross-represent_ $M$ if the two model classes differ in their committed parts for the weights (`Spec.part`), or if both of the following hold.

- If both model classes name the same model variant (`KL.Dsl.Model`), or both name none, the weights represent $M$ (`SeparatedParameters.Represents`).
- Let $M$ be in bf16, and let its model class not name model variant $1$, counted from $0$, which is the one for long token sequences. Then the weights represent a network that differs from $M$ at most in its context length and its softmax rule (`KL.Eval.Bf16.variant`).
For the parameters of a batch prover (`BatchProverParameters`), with any number of link proofs that the proof bound allows (`ProofBound.Covers`), there is a specified batch prover for the set of all secrets (`BatchProverParameters.batchProvers`). Each member is represented by some weights.
Take co-committed batch provers (`SharedParameters`) and a member $M$ for one of them. There are weights for each of the batch provers, for which some joint provers are specified with all safeguards (`SharedParameters.provers`). The weights of each batch prover cross-represent $M$, so those of the batch prover of $M$ represent it. The weights of each batch prover also represent some member for its own model class.
For extended parameters (`ExtendedParameters`), each member is represented by some weights. Provers for all secrets are in `extendedProversExist`.
Take a multi-protocol system (`MultiProtocolSystem`) that is encoding-uniform, or in which each reference weight set has one same-weights proof. Take secrets for its judge models, and a member $M$ for one batch prover. Some weights of this batch prover represent $M$, and with each of its safeguards they extend to secrets $x$ of the system that include those of the judge models. Provers are specified for $\{x\}$ under the provability conditions that no batch meets (`SystemTranslator`). In $x$, the weights of each batch prover that shares weights with the batch prover of $M$ cross-represent $M$. -/
theorem batchProversCommitAllMembers :
    let K := validityChecker.core
    let T := translator.core
    let IsMember (pp : SeparatedParameters K T) :=
      specRelation.IsModel pp.spec.served
    let Carry (pp : SeparatedParameters K T) M
        (pp' : SeparatedParameters K T) w :=
      pp'.spec.part .model = pp.spec.part .model →
        (pp'.spec.proves = pp.spec.proves → pp'.Represents w M) ∧
        ∀ N, M = .bf16 N → pp.spec.proves ≠ some 1 → ∃ context softmax,
          pp'.Represents w (.bf16 (KL.Eval.Bf16.variant N context softmax))
    (∀ pp : BatchProverParameters K T, (pp.batchProvers .univ).Nonempty ∧
      ∀ M, IsMember pp.toSeparatedParameters M → ∃ w, pp.Represents w M) ∧
    (∀ (z : SharedParameters K T) i M,
      let pp j := (z.member j).toSeparatedParameters
      IsMember (pp i) M → ∃ weights : ∀ j, (pp j).iop.Weights,
        (z.provers {x | ∀ j, (x j).weights = weights j}).Nonempty ∧
        ∀ j, Carry (pp i) M (pp j) (weights j) ∧
          ∃ M', IsMember (pp j) M' ∧ (pp j).Represents (weights j) M') ∧
    (∀ (pp : ExtendedParameters T validityChecker.extendedCheck) M,
      IsMember pp.toSeparatedParameters M → ∃ w, pp.Represents w M) ∧
    ∀ z : MultiProtocolSystem translator.systemTools
        validityChecker.compatibility,
      z.uniform ∨ z.referenceOf.Injective → ∀ (judges : ∀ _, _) i M,
      let pp j := (z.batchProver j).toSeparatedParameters
      let c := (z.commitmentOf · (ofSafeguard := false))
      IsMember (pp i) M → ∃ w, (pp i).Represents w M ∧ ∀ g,
        ∃ x : z.translated.Secrets, x.own (.inl i) = (w, g) ∧
          (∀ j, x.own (.inr j) = judges j) ∧
          (translator.system.provers z {x} ⊥).Nonempty ∧
          ∀ j, c j = c i →
            Carry (pp i) M (pp j) (x.own (.inl j)).weights := by
  with_reducible_and_instances exact @Proved.batchProversCommitAllMembers

end Statements
