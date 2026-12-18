-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf1616K128K.Root
import Sets.Bf1616K128KTotals.Rooms
open Readable
namespace Sets.Bf1616K128KTotals
noncomputable def family : OpenFamily := Bf1616K128K.family.first (last := 3) (by decide) fun k => (Bf1616K128K.entries k).trans
  ⟨fun ⟨i, e⟩ => ⟨.ofNat 4 i, (by fin_cases i <;> rfl : _ = Bf1616K128K.key i).trans e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩
theorem at_eq (i : Fin 4) : type_of% (Bf1616K128K.at_eq (i.castLE (by decide))) := Bf1616K128K.at_eq _
theorem owes : family.Long (Bf1616K128K.shape <| ·.castLE (by decide)) := have h := Bf1616K128K.owes
  ⟨fun i => (h.inputs (i.castLE (by decide))).imp_right (.imp_right fun _ => by fin_cases i <;> rfl), ⟨rfl, fun _ => h.job.2 _⟩, h.asked,
    fun i files passes K t => h.constants (i.castLE (by decide)) files passes K (by fin_cases i <;> exact t)⟩
end Sets.Bf1616K128KTotals
