-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
Quick/RunNoise.lean: a bit length that needs no loop, for the noise sum. Law: QuickProof/RunNoise.
-/
import Quick.NetsNoise
namespace Quick.Run
open HashCore Quick.Nets

@[noinline] def lenSlow (k : UInt64) : UInt64 := (k + k + 1).log2

/-- The bit length of k: a nibble's is read from a constant. -/
@[inline] def lenQ (k : UInt64) : UInt64 :=
  if k - 0x400000 < 0x3FC00000 then
    let s : UInt64 := if k < 0x4000000 then 22 else 26
    s + (((0x4444444433332210 : UInt64) >>> ((k >>> s) * 4)) &&& 15)
  else lenSlow k

@[inline] def slotQ (W : UInt64) : UInt64 :=
  let x := if W < 0x80000000 then W else 0xFFFFFFFF - W
  let side := x >>> 30
  let k := if side = 0 then x else 0x7FFFFFFF - x
  let e := lenQ k
  side * 32768 + e * 1024 + ((k * 2048) >>> e &&& 1023)

end Quick.Run
