-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Proofs.Family.ClosedRunning
import Proofs.Family.Expand
import Proofs.Family.PublishedRunning
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Disclosure needs no hash queries.** Let $t \in \mathbb{N}$, and let the idle instances be the disclosure instructions. The following provers have the activity bound $t$ (`StatefulProver.WorksAtMost`):

- every bound-enforcing batch prover for $t$ proving steps (`HolographicProtocol.boundEnforcingProver`);
- every prover with delayed disclosure for $t$ proving steps (`StatefulProver.disclosingLater`). -/
theorem disclosureNeedsNoQueries (t : ℕ) :
    (∀ (P : HolographicProtocol) IsValid H bound secrets,
      (P.boundEnforcingProver IsValid H bound secrets t).WorksAtMost
        (.range .inr) t) ∧
    ∀ {Keys Published X Proof Common Item Common' Own : Type}
      (Z : StatefulProver Keys Published X Proof)
      (read : X → Divided Common Item) (split : Proof → Divided Common' Own),
      (Z.disclosingLater read split t).WorksAtMost (.range .inr) t := by
  with_reducible_and_instances exact @Bridged.disclosureNeedsNoQueries t

/-! **Each member can be committed on a shared commitment.** Take published protocols that run together (`Published.RunTogether`), and a member $M$ of the model class of protocol $i$ (`KL.Eval.IsMember`). There are weights for each protocol for which, with all safeguards, some joint provers are specified (`PublishedProtocols`). The weights for each protocol $j$ have the following properties.
If the class definitions of $i$ and $j$ name the same model variant (`KL.Dsl.Model`), or both name none, the weights represent $M$ (`ExplicitProtocol.Represents`).
Let $M$ be in bf16, and let the class definition of $i$ not name model variant $1$, counted from $0$, which is the one for long token sequences. Then the weights represent a network that differs from $M$ at most in its context length and its softmax rule (`KL.Eval.Bf16.variant`).
They represent some member of the model class of $j$. -/
theorem publishedSharedWeightsRepresentMembers
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen) :
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    let variant i := (name i).claim.definition.proves
    ∀ i M, KL.Eval.IsMember (name i).claim.spec M →
    ∃ weights : ∀ j, (P j).iop.Weights,
      ((publishedProtocols files).jointProvers name
        {x | ∀ j, (x j).weights = weights j}).Nonempty ∧ ∀ j,
      (variant j = variant i → (P j).Represents (weights j) M) ∧
      (∀ N, M = .bf16 N → variant i ≠ some 1 → ∃ context softmax,
        (P j).Represents (weights j)
          (.bf16 (KL.Eval.Bf16.variant N context softmax))) ∧
      ∃ M', KL.Eval.IsMember (name j).claim.spec M' ∧
        (P j).Represents (weights j) M' := by
  with_reducible_and_instances exact @Bridged.publishedSharedWeightsRepresentMembers _ files last name chosen

end Statements
