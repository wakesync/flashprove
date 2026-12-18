-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecReach.lean: how long a function's requests may be. -/
import KL.Spec
namespace KL.Spec
/-- Requests have up to 1,024 rows, or up to 8,192. -/
class Reach where
  long : Bool
namespace Reach
instance short : Reach := ⟨false⟩
@[reducible] def far : Reach := ⟨true⟩
variable [R : Reach]
def spans : ℕ := cond long 256 32
/-- Further bits of attention's divisor. -/
def more : ℕ := cond long 3 0
theorem is : long = false ∧ spans = 32 ∧ more = 0 ∨ long = true ∧ spans = 256 ∧ more = 3 := by obtain ⟨_ | _⟩ := R <;> simp [spans, more, long]
omit R
@[simp] theorem short_long : short.long = false := rfl
@[simp] theorem short_spans : short.spans = 32 := rfl
@[simp] theorem short_more : short.more = 0 := rfl
end Reach
end KL.Spec
