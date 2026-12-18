-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Parts adapted from cslib (Copyright (c) 2026 Samuel Schlesinger; Apache-2.0), modified by Anthropic, December 2026.
FaceProof/CodeToyHides.lean: a lemma on maps of uniform laws.
-/
import FaceProof.CodeToyWords
import FaceProof.UnsaltedTable
import Face.CodeToy

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.CodeToy
open VerifiableInference Finset

theorem map_uniform {α β : Type} {_ : Fintype α} {_ : Fintype β} [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a other => if_neg fun same => other (by simp [same])]
  simp [Fintype.card_congr e]

end FlashProve.Compiler.CodeToy
