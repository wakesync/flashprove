-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.Hints
open Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
attribute [local irreducible] Reached
namespace Fastest.Digest
theorem blocks2 (h : Reached hashed 3072 state23) : Reached hashed 4608 state35 := by
  replace h : Reached hashed 3200 state24 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 3328 state25 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 3456 state26 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 3584 state27 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 3712 state28 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 3840 state29 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 3968 state30 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 4096 state31 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 4224 state32 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 4352 state33 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 4480 state34 := h.next 128 (by clear h; swift)
  exact h.next 128 (by clear h; swift)
end Fastest.Digest
