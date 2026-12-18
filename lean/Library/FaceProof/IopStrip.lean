-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopStrip.lean: the toss of Prover.dress without its work.
-/
import Face.IopStrip

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler

variable {Name α : Type}

/-- The toss of Prover.dress without its work. -/
def tossOf (layout : Layout) (count : ℕ) (next : List Bytes → Prover Name α) (i j k : ℕ) (found : Bool) : Strategy Name (α × Bool) :=
  (layout.cells j).elim (.coins count fun coins => (next coins).dress layout i (j + 1) k found)
    fun cell => .draw ((List.range count).map cell) fun coins => (next coins).dress layout i (j + 1) k found

theorem dress_toss (layout : Layout) (count : ℕ) (next : List Bytes → Prover Name α) (i j k : ℕ) (found : Bool) :
    (Prover.toss count next).dress layout i j k found = if layout.work j = 0 then tossOf layout count next i j k found
      else .work (layout.work j) fun now => tossOf layout count next i j k (found && now) := by
  simp only [Prover.dress, tossOf, Bool.and_true]

end FlashProve.Iop.Proof
