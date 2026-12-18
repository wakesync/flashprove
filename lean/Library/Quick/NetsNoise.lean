-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
Quick/NetsNoise.lean: noiseSlot on machine words.
-/
import Quick.Lib
import Lean
import HashCore.Md.Noise
import HashCore.Cells
namespace Quick.Nets
open HashCore

/-- noiseSlot W for W below 2^32. -/
@[inline] def slotU (W : UInt64) : UInt64 :=
  let x := if W < 0x80000000 then W else 0xFFFFFFFF - W
  let side := x >>> 30
  let k := if side = 0 then x else 0x7FFFFFFF - x
  let e := (k + k + 1).log2
  side * 32768 + e * 1024 + ((k * 2048) >>> e &&& 1023)

end Quick.Nets
