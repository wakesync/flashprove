-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Derive
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL.Eval

def Goal.sublayerKindsHaveSecrets [KL.Final.Intake] : Prop :=
  ∀ (pp : ProverParameters flashProveChecker),
    let A := flashProveArgument flashProveTranslator pp.toPublicParameters
    let s := pp.spec.served
    ∀ P ∈ pp.providers flashProveTranslator .univ,
      ∃ g key r, A.Serves key r ∧
      ∀ N, specRelation.IsModel s (.bf16 N) →
        ∃ w N', P.Holds w g ∧ P.model w = .bf16 N' ∧
          (let ends : Bf16.Ends := N.ends
          let head := mat ends.vocab ends.d_model fun _ _ => 0
          (eval s.resolvedText (.bf16 N')).Equivalent (eval s.resolvedText
            (.bf16 { N with ends := { ends with head } }))) ∧
          (let block (N : Network Bf16.scheme) (i k : ℕ) : Option Bf16.Block :=
            N.layers[i]?.bind (·[k]?)
          let kind : Bf16.Sublayer → String
            | .attention _ => "attention" | .mamba2 _ => "mamba2"
            | .latentMoE _ => "latent" | .mlp _ | .moe _ => "gated"
          ∀ i k, ∀ b ∈ block N i k, ∃ b' ∈ block N' i k,
            kind b'.sublayer = kind b.sublayer) ∧
          specRelation.IsValid s (.bf16 N') (P.constraints g) r

end Statements
