-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.BlockTest
import Statements.Code.Derive
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.blocksHaveSecrets [KL.Final.Intake] : Prop :=
  ∀ (pp : ProverParameters flashProveChecker)
    (passes : testModelBlocks pp.spec.resolvedText),
    let A := flashProveArgument flashProveTranslator pp.toPublicParameters
    ∀ P ∈ pp.providers flashProveTranslator .univ,
      ∃ g key, ∃ request : Request, ∃ first second,
      ∀ block ∈ pp.spec.resolvedText.families,
        let Gives bits :=
          let r : Request := { request with bits }
          A.Serves key r ∧ ∃ w, P.Holds w g ∧
            (match P.model w with
              | .transformer N | .hybrid N | .general N | .bf16 N =>
                N.Instantiates block) ∧
            specRelation.IsValid pp.spec.served
              (P.model w) (P.constraints g) r
        (∃ bits ∈ [first, second], Gives bits) ∧
        (block.scheme = .hybrid →
          ∀ bits ∈ [first, second], Gives bits) ∧
        ((∀ other ∈ pp.spec.resolvedText.families, ∀ v ∈ other.value.parts,
            v.field "residual_gain" ∈ [.secret, .word "none"]) →
          Gives first)

end Statements
