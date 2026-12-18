-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's signs. -/
import Prover.Mind
noncomputable section
open scoped Classical
namespace Readable.Direct.Mind
variable [Setting]
/-- Any signs serve. The witness picks them, by an array that nothing else reads. -/
def signs (h : Hid) : Values := fun l => (-1) ^ (h.leaves (2 ^ 24 + 15) l).val
at_hint "signs" b : Secret => (·.fill b signs)
end Readable.Direct.Mind
