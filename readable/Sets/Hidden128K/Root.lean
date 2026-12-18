-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Family
namespace Sets.Hidden128K
noncomputable def rooted : Readable.Rooted := (at' 0).root.get rfl
theorem hasName : let r := at' 0; r.root = some rooted ∧ r.parts rooted := let ⟨_, a, b⟩ := named; by cases a; exact ⟨rfl, b⟩
end Sets.Hidden128K
