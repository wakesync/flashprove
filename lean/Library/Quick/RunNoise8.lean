-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Quick/RunNoise8.lean: pieces of the noise sum, 16 words a step.
-/
import Quick.RunNoise
namespace Quick.Run
open HashCore Quick.Nets

structure Ws where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 spare : UInt64)

@[noinline] def entU (tn : @& Array Nat) (W : UInt64) : UInt64 := tn[(slotQ W).toNat]!.toUInt64

end Quick.Run
