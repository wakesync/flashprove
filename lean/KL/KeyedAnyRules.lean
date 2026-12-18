-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedAnyRules.lean: rules for any number of keys exist. -/
import KL.KeyedAny
namespace KL.Keyed.Any
variable [Lifetime]
theorem rulesExist : Nonempty Rule := ⟨fun _ passes some => let staff := passes.staff some
  ⟨fun _ => staff.tables.model, fun _ _ => ⟨staff.tables, (staff.meets.at _).less nofun, staff.fill⟩, fun _ _ => rfl⟩⟩
end KL.Keyed.Any
