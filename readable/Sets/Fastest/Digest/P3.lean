-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.Hints
open Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Fastest.Digest
theorem pieces3 (i) (h : 65 ≤ i ∧ i < 93) : piece i := by
  obtain ⟨a, b⟩ := h; interval_cases i <;> clear * - <;> exact ⟨by quick, by kern, by quick⟩
end Fastest.Digest
