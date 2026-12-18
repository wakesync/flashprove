-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveDeploymentInterpreter
import Statements.Code.Represented
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.PickedMasters
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
namespace Statements

def Goal.batchProversCommitAllMembers : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
    (∀ (pp : ExtendedParameters T flashProveExtendedProverCheck) M,
      IsMember pp.toSeparatedParameters M → ∃ w, pp.Represents w M) ∧
    ∀ z : MultiProtocolSystem (@SystemTools.mk K judgeModelChecker T
        flashProveExtendedProverCheck judgeModelTranslator
        flashProveSameWeightsChecker flashProveSameWeightsTranslator)
        flashProveCompatibilityCheck,
      z.uniform ∨ z.referenceOf.Injective → ∀ (judges : ∀ _, _) i M,
      let pp j := (z.batchProver j).toSeparatedParameters
      let c := (z.commitmentOf · (ofSafeguard := false))
      IsMember (pp i) M → ∃ w, (pp i).Represents w M ∧ ∀ g,
        ∃ x : z.translated.Secrets, x.own (.inl i) = (w, g) ∧
          (∀ j, x.own (.inr j) = judges j) ∧
          (flashProveSystemTranslator.provers z {x} ⊥).Nonempty ∧
          ∀ j, c j = c i →
            Carry (pp i) M (pp j) (x.own (.inl j)).weights

end Statements
