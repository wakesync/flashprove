-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.Hints
open Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
attribute [local irreducible] Reached
namespace Fastest.Digest
theorem blocks0 (h : Reached hashed 0 (Run.Blake2b.firstState 0 64)) : Reached hashed 1536 state11 := by
  replace h : Reached hashed 128 state0 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 256 state1 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 384 state2 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 512 state3 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 640 state4 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 768 state5 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 896 state6 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 1024 state7 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 1152 state8 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 1280 state9 := h.next 128 (by clear h; swift)
  replace h : Reached hashed 1408 state10 := h.next 128 (by clear h; swift)
  exact h.next 128 (by clear h; swift)
end Fastest.Digest
