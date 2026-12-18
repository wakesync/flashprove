-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryFlat.lean: the body of KL/Ten with the function at every length. -/
import KL.Every
import KL.TenBody
namespace KL.Every
open Spec Ints Ten
def flat (S : Settings) : Body := { Ten.body S with
  out w u t k := S.code.feature (fun c => (stream S w u S.layers.size t).code c / 8) (k / S.code.columns) (k % S.code.columns)
  probed w u i t c := halfSteps (S.code.bits + 3) (S.outer i).less ((stream S w u i t).code c)
  capped w u i t := if i = 0 then 0 else (stream S w u (i - 1) t).capped }
end KL.Every
