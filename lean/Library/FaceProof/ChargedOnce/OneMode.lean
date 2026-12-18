-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/OneMode.lean: a lemma on the collision term (collisionAt_small).
-/
import FaceProof.ChargedOnce.Top
import FaceProof.ChargedOnce.Move
import FaceProof.IopCompile

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler.Proof.Once
open VerifiableInference

variable {Mode Weights Safeguard Verdict : Type} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {error : Errors} {total : ℝ≥0∞}
  {charge : FileKind → ℝ≥0∞}

variable {claim : Weights → List Token → List Token → Prop} {queries n : ℕ} {variants : List Token → List (List Token)}

section bare
variable {protocol : Protocol Weights Safeguard Verdict}

variable {S : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (K : S.Regular) (small : protocol.slots ≤ 2 ^ 32)
  (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
  (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries)
include K small fewVariants few

omit K small fewVariants few in
theorem collisionAt_small {fields : ℕ} (le : fields ≤ 5) (n : ℕ) : collisionErrorAt fields n = collisionError n := by
  rw [collisionErrorAt, collisionError, max_eq_left le, ← ENNReal.mul_div_mul_left (c := 2) (8 * _ * _) _ (by norm_num) (by norm_num), pow_succ' 2 256]
  push_cast
  congr 1
  ring

end bare

end FlashProve.Compiler.Proof.Once
