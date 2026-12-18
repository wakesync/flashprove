-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaCells.lean: the check of the cells of llama-5120-cells. -/
import KL.LlamaRules
import KL.SoftFill
namespace KL.Llama
open Spec Ints
variable [Reach] [Dial]
/-- The cells suit the frame. -/
def suits (c : Cells) : Bool := let most := c.most; let least := (soft c 0).least
  (∀ n ∈ [35, 32], (soft c n).ok ∧ (soft c n).full most) ∧ most ≤ 8355711 ∧ 2 ^ 23 ≤ 2 * least - 2 ^ 10
class Dial.Sound : Prop where
  out : ∀ c ∈ Dial.cells, suits c
instance : @Dial.Sound _ .plain := @Dial.Sound.mk _ .plain nofun
end KL.Llama
