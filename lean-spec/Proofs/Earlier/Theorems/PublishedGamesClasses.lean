-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesClasses
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **One request is valid for a committed model of each model block.** Let $P$ be a published protocol with several model blocks (`Published.withSeveralBlocks`), with model class $s$. Let $M_w$ be the model of weights $w$ and $B_g$ the constraint set of a safeguard $g$ (`ExplicitProtocol`), and let $\mathsf{Val}(s, M, B, r)$ say that a request $r$ with safeguard bits is valid for a model $M$ and a constraint set $B$ (`classRelation`). Then $s$ has at least two model blocks (`KL.Dsl.Model`). There are $g$, $r$ and a key name of the argument (`ExplicitProtocol.batchArgument`) that supports $(r)$, the batch of $r$ alone, such that for each model block $m$ of $s$ (`KL.Eval.Network.Instantiates`)
$$\begin{array}{l} \exists w :\ M_w \text{ is an instance of } m \\ \quad \wedge\ \mathsf{Val}(s, M_w, B_g, r). \end{array}$$ -/
theorem publishedBlocksShareValidRequest
    (files : AuxiliaryFiles) :
    ∀ name ∈ Published.withSeveralBlocks,
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    2 ≤ s.families.length ∧
    ∃ g key r, P.batchArgument.Serves key [some r] ∧
      ∀ block ∈ s.families, ∃ w,
      (match P.model w with
        | .transformer N | .hybrid N | .general N | .bf16 N =>
          N.Instantiates block) ∧
      classRelation.IsValid s (P.model w) (P.constraints g) r := by
  with_reducible_and_instances exact @Bridged.publishedBlocksShareValidRequest _ files

/-! **In bf16, one request is valid for a committed model with the sublayer types of each member.** Let $P$ be a published protocol that isn't restricted (`Published.restricted`), with model class $s$. There are a safeguard $g$ with constraint set $B_g$ (`ExplicitProtocol`), a request $r$ with safeguard bits, and a key name of the argument (`ExplicitProtocol.batchArgument`) that supports $(r)$, the batch of $r$ alone, such that the following holds. For each member $M$ of $s$ in bf16 (`KL.Eval.IsMember`) there are weights whose model $M'$ is in bf16 and has the following properties. In integer arithmetic there is no such $M$, and the rows are empty.

The model behavior of $M'$ under $s$ (`KL.Eval.eval`) is equivalent (`KL.Eval.Run.Equivalent`) to that of $M$ with the output head set to $0$ (`KL.Eval.Bf16.Ends`).
For all $i, j \in \mathbb N$, if layer $i$ of $M$ has a residual block at position $j$, then so has layer $i$ of $M'$, with a sublayer of the same type (`KL.Eval.Bf16.Sublayer`). Perceptrons and single-expert mixtures count as one type.
$r$ is valid for $M'$ and $B_g$ (`classRelation`). -/
theorem publishedSublayerTypesShareValidRequest
    (files : AuxiliaryFiles) (name : Published) :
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
        classRelation.IsValid s (.bf16 N') (P.constraints g) r := by
  with_reducible_and_instances exact @Bridged.publishedSublayerTypesShareValidRequest _ files name

end Statements
