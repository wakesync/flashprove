-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Shares.lean: the input at which the compiler hashes bytes under a use.
-/
import Face.Simulator
import Face.Seed

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace FlashProve
open VerifiableInference Compiler
variable {I : Interface} {m : Type → Type} [Monad m]

variable (world : World m I)

/-- The input at which the compiler hashes these bytes under this use. -/
def hashInput (use : ℕ) (bytes : Bytes) : BitString :=
  (tagged use bytes).flatMap fun byte => (List.range 8).map byte.toNat.testBit

end FlashProve
