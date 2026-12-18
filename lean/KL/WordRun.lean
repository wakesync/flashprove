-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordRun.lean: the loops on words. No library. -/
import KL.Word
import KL.RunCore
namespace KL.Word
open KL.Run
@[noinline] def sumLong (g : Nat → W) (n lo : Nat) : W := sumFrom g n lo 0
@[always_inline] instance : Loops W where
  sum g n lo := if lo + n < 4294967295 then sumU (g ·.toNat) (lo + n).toUInt64 lo.toUInt64 0 0 0 else sumLong g n lo
  dot g h n := if n < 134217728 then dotU (g ·.toNat) (h ·.toNat) n.toUInt64 0 0 0 0 0 0 else sumLong (fun i => g i * h i) n 0
  some c g n := if n < 4294967295 then someU (c ·.toNat) (g ·.toNat) n.toUInt64 0 0 0 0 else sumLong (fun i => if c i then g i else 0) n 0
  sum64 g n := sumU g n 0 0 0 0
  dot64 g h n := dotU g h n 0 0 0 0 0 0
  sign t a := either t a (0 - a)
  keep c a := either c.toUInt64 0 a
  Tab := ByteArray
  get := get
  look b g n := lookU b g n 0 0 0 0
  make := make
end KL.Word
