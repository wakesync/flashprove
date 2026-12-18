-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Lineup
import Consts.Framed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Consts Consts.Small
namespace Hidden8
/-- Length, slots and spans of the keys. -/
def numbers : List (ℕ × ℕ × ℕ) := [(1024, 9216, 32), (4096, 6144, 128), (8191, 4096, 256)]
theorem meets : ∀ k ∈ numbers, Small.Meets lineup (Blend.terms k.1) k.2.1 k.2.2 256 := fun k m =>
  ⟨⟨by revert k; kern, rfl, @Framed.honest_ok P D _ _ (by revert k; quick)⟩, by revert k; kern⟩
attribute [local instance] P in
theorem stated : ∀ k ∈ numbers, @Framed.Suits P D (Blend.terms k.1) k.2.1 k.2.2 := by kern
end Hidden8
