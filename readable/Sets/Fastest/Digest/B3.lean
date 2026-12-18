-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.Hints
open Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
attribute [local irreducible] Reached
namespace Fastest.Digest
theorem blocks3 (h : Reached hashed 4608 state35) : Reached hashed 6144 state47 := by
  replace h : Reached hashed 4736 state36 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 4864 state37 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 4992 state38 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 5120 state39 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 5248 state40 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 5376 state41 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 5504 state42 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 5632 state43 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 5760 state44 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 5888 state45 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 6016 state46 := h.next 128 (by clear h; swift)
  exact h.next 128 (by clear h; swift)
end Fastest.Digest
