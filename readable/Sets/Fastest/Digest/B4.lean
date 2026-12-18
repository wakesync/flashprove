-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.Hints
open Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
attribute [local irreducible] Reached
namespace Fastest.Digest
theorem blocks4 (h : Reached hashed 6144 state47) : Reached hashed 7680 state59 := by
  replace h : Reached hashed 6272 state48 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 6400 state49 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 6528 state50 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 6656 state51 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 6784 state52 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 6912 state53 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 7040 state54 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 7168 state55 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 7296 state56 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 7424 state57 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 7552 state58 := h.next 128 (by clear h; swift)
  exact h.next 128 (by clear h; swift)
end Fastest.Digest
