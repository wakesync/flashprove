-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/NamedLast.lean: the evaluation of a bind.
-/
import Face.CompilerTrees
import Face.Service
import FaceProof.UnionBound
import FaceProof.Games

set_option autoImplicit false
noncomputable section
open VerifiableInference MeasureTheory ManyProofsKit
open scoped ENNReal Classical

namespace FlashProve.Proof.NamedLast
variable {ι : Type} [Fintype ι] {α β : Type} {γ : ι → Type}

theorem evaluate_bind (h : Hash) (f : α → DeterministicOracleAlgorithm β) :
    ∀ a : DeterministicOracleAlgorithm α, (a >>= f).evaluate h = (f (a.evaluate h)).evaluate h
  | .done _ => rfl
  | .query x next => evaluate_bind h f (next (h x))

end FlashProve.Proof.NamedLast
