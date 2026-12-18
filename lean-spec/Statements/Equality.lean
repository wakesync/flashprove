-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Batches
import Statements.KeyedArgument
import Statements.ReferenceSeparators
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Tensor selections.** A _tensor selection_ $x$ is either $\mathrm{all}$, or a list of pairs of a layer and a name. The _compared tensors_ of $x$ are all tensors, or those in the list. -/
abbrev Compared : Type := Option (List (ℕ × String))

/-! **The same-weights relation.** The _same-weights relation_ is the following indexed relation (`IndexedRelation`). Tensor selections take the place of model classes. Its models are weights, and its constraints are _reference weights_. Both are named tensors (`Tensors`), and all are members. Every request is valid if the weights and the reference weights are equal at the compared tensors, and none otherwise. -/
def sameWeightsRelation : IndexedRelation :=
  ⟨Compared, Tensors, Tensors, ProofRequest, ⊤, ⊤, fun compared W M _ =>
    ∀ layer name, (∀ list ∈ compared, (layer, name) ∈ list) →
      W layer name = M layer name⟩

/-! **The empty request.** The _empty request_ (`ProofRequest`) has a prompt of ten zeros, an output of one zero, the score $0$ and the safeguard bits $0$. -/
def emptyRequest : ProofRequest := ⟨.replicate 10 0, [0], 0, 0⟩

/-! **Reference extractors.** A _reference extractor_ $\mathcal X$ has a tensor extractor (`TensorExtractor`) for each tensor selection $x$. Its result for a digest $M$ and a query log $Q$ is written $\mathcal X(x, M, Q)$. -/
abbrev ReferenceExtractor : Type := Compared → TensorExtractor

end Statements
