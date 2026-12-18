-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.ModelSpecClaims
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Strings for further models.** A string is _further_ if it begins with `menu`, but not with `menu round 24 256`, `menu long 24 256` or `menu far 24 256` and a space. -/
def IsFurther (x : String) : Prop :=
  x.startsWith "menu" ∧ ¬ x.startsWith "menu round 24 256 " ∧
    ¬ x.startsWith "menu long 24 256 " ∧ ¬ x.startsWith "menu far 24 256 "

end Statements
