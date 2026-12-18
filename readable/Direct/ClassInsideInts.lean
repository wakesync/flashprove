-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The families in integers read no own array. -/
import Direct.ClassBare
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Menu
attribute [local instance] Depth.reach
variable {T : Ends.Terms} [Depth] {B : Batch} {i : ℕ}
set_option maxHeartbeats 400000
theorem kinds_ints [D : Llama.Dial] : All (BareKind T) (Sized.kinds B i) := by obtain ⟨_ | _⟩ := D <;> bare
theorem kinds_wide : All (BareKind T) (Broad.kinds B i) := by bare
omit [Depth] in
theorem kinds_far [Reach.Deal] {c} : All (BareKind T) (Reach.Int.kinds c i) := by bare
end Readable.Roll
