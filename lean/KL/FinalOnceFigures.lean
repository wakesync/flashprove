-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceFigures.lean: errors in bits, and other names under all keys. -/
import KL.FinalOnceBeside
import KL.FinalRootOnceBits
noncomputable section
open scoped ENNReal
namespace KL.Final
open Lifetime
/-- Kits under all keys, at any number of turns. -/
theorem Beside.onceError_leTurns [Lifetime] {J : Beside} (kits : J.last ≤ 15) : (J.copies ≤ 112 → J.onceError ≤ turns / 2 ^ 150) ∧ (J.copies ≤ 908 → J.onceError ≤ turns / 2 ^ 147) ∧ (J.copies ≤ 1817 → J.onceError ≤ turns / 2 ^ 146) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals rw [onceError, keyedError]; grw [h, kits]; over_turns
end KL.Final
