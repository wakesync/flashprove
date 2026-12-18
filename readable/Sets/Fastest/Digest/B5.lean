-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.Hints
open Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
attribute [local irreducible] Reached
namespace Fastest.Digest
theorem blocks5 (h : Reached hashed 7680 state59) : Reached hashed 9335 state72 := by
  replace h : Reached hashed 7808 state60 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 7936 state61 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8064 state62 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8192 state63 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8320 state64 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8448 state65 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8576 state66 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8704 state67 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8832 state68 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 8960 state69 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 9088 state70 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 9216 state71 := h.next 128 (by clear h; swift)
  exact h.next 119 (by clear h; swift)
end Fastest.Digest
