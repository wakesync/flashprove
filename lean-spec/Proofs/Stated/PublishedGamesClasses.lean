-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedGamesClasses.lean as the page states them, for the proofs in Proofs/Family. -/
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedBlocksShareValidRequest : Prop :=
  ∀
    (files : AuxiliaryFiles),
    ∀ name ∈ Published.withSeveralBlocks,
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    2 ≤ s.families.length ∧
    ∃ g key r, P.batchArgument.Serves key [some r] ∧
      ∀ block ∈ s.families, ∃ w,
      (match P.model w with
        | .transformer N | .hybrid N | .general N | .bf16 N =>
          N.Instantiates block) ∧
      classRelation.IsValid s (P.model w) (P.constraints g) r

def Stated.publishedSublayerTypesShareValidRequest : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    open KL.Eval in
    name ∉ Published.restricted →
    ∃ g key r, P.batchArgument.Serves key [some r] ∧
      ∀ N, IsMember s (.bf16 N) → ∃ w N', P.model w = .bf16 N' ∧
        (let ends : Bf16.Ends := N.ends
        let head := mat ends.vocab ends.d_model fun _ _ => 0
        (eval s (.bf16 N')).Equivalent
          (eval s (.bf16 { N with ends := { ends with head } }))) ∧
        (let block (N : Network Bf16.scheme) (i k : ℕ) : Option Bf16.Block :=
          N.layers[i]?.bind (·[k]?)
        let kind : Bf16.Sublayer → String
          | .attention _ => "attention" | .mamba2 _ => "mamba2"
          | .latentMoE _ => "latent" | .mlp _ | .moe _ => "gated"
        ∀ i k, ∀ b ∈ block N i k, ∃ b' ∈ block N' i k,
          kind b'.sublayer = kind b.sublayer) ∧
        classRelation.IsValid s (.bf16 N') (P.constraints g) r

end Statements
