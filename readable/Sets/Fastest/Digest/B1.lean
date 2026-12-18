-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.Hints
open Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
attribute [local irreducible] Reached
namespace Fastest.Digest
theorem blocks1 (h : Reached hashed 1536 state11) : Reached hashed 3072 state23 := by
  replace h : Reached hashed 1664 state12 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 1792 state13 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 1920 state14 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2048 state15 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2176 state16 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2304 state17 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2432 state18 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2560 state19 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2688 state20 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2816 state21 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 2944 state22 := h.next 128 (by clear h; swift)
  exact h.next 128 (by clear h; swift)
end Fastest.Digest
