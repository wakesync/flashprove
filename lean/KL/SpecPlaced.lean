-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecPlaced.lean: where the entries of an axis in parts lie. -/
import KL.Spec
namespace KL.Spec
/-- Of P parts with G entries each, entry j lies in part j / G. The dead places follow in order. -/
def placed (P G j : ℕ) : ℕ := if j < P * G then 64 * (j / G) + j % G else if j < P * 64 then let r := j - P * G; 64 * (r / (64 - G)) + G + r % (64 - G) else j
def unplaced (P G x : ℕ) : ℕ := if x < P * 64 then if x % 64 < G then x / 64 * G + x % 64 else P * G + x / 64 * (64 - G) + (x % 64 - G) else x
theorem placed_ok : ∀ P < 5, ∀ G < 65, ∀ j < 256, (placed P G j < 256 ∧ unplaced P G j < 256) ∧ (unplaced P G (placed P G j) = j ∧ placed P G (unplaced P G j) = j) ∧ (j < P * G ↔ placed P G j / 64 < P ∧ placed P G j % 64 < G) := by decide +kernel
end KL.Spec
