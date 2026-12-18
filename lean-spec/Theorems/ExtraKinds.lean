-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Derive
import Proofs.Further.BitsBf16
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL.Eval

/-! **In bf16, each member has a committed model with its types of sublayers, and one request with its safeguard bits is valid for all.** Take public parameters for a prover (`ProverParameters`), and a specified provider for the set of all secrets (`ProverParameters.providers`). There are constraints, a key and a request with its safeguard bits, which the key supports, such that the following holds for each member $N$ in bf16 of the served part of the model class (`Spec.served`). The provider's domain (`PreprocessingArgument.Provider`) has a pair of these constraints and a model $N'$ in bf16 with the following properties.

Its model behavior (`KL.Eval.eval`) is equivalent (`KL.Eval.Run.Equivalent`) to that of $N$ with the output head set to $0$ (`KL.Eval.Bf16.Ends`).
If layer $i$ of $N$ has a residual block at position $k$, then so has layer $i$ of $N'$, with a sublayer of the same type (`KL.Eval.Bf16.Sublayer`). Perceptrons and single-expert mixtures count as one type.
The request is valid for $N'$ and the constraints in the served part (`specRelation`). -/
theorem sublayerKindsHaveSecrets (pp : ProverParameters validityChecker.core) :
    let A := flashProveArgument translator.core pp.toPublicParameters
    let s := pp.spec.served
    ∀ P ∈ pp.providers translator.core .univ,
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
          specRelation.IsValid s (.bf16 N') (P.constraints g) r := by
  with_reducible_and_instances exact @Proved.sublayerKindsHaveSecrets _ pp

end Statements
