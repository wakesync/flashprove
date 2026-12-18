-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's step in a rerun on hidden words. -/
import Prover.Mind
import Direct.Twins.Stack
noncomputable section
namespace Readable.Direct
variable [Setting] {ω : World}
@[den] theorem den_maskedWords {a : Coin × Secret × Leaf} {b} : den ω a b → den ω (hint "masked words" a)
    (V.ghost fun m => m.say fun h l => m.of b.2.1 h [l[1]!, 64 + l[0]!] + b.1.val 0 * b.2.2 l) := fun _ => den_hint
end Readable.Direct
