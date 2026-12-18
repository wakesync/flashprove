-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- No one-time rule reads the last gains. -/
import Direct.Unread
import Consts.Frames
import Consts.Quote
open KL
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Floats.spares : ∀ Z ∈ [frame, alone], ∀ B b e n q, let X : Bf16.Whole := ⟨Z, B, b, e, n, q, false⟩; Proofs.Multiples.unread X.sets X.once X.onceData "last/gain" := by
  simp only [List.forall_mem_cons]; exact ⟨fun _ _ _ _ _ => Readable.Unread.whole _ (by kern), fun _ _ _ _ _ => Readable.Unread.whole _ (by kern), nofun⟩
