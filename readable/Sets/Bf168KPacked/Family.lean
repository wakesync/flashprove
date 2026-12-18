-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf168KPacked.Counts
import Sets.Bf168KPacked.Tied
import Sets.Bf168KPacked.Rooms
import Consts.Laid.Bf16Placed
open KL Readable Consts
set_option maxRecDepth 100000
namespace Sets.Bf168KPacked
def at' (i : Fin count) : Room := (rooms.get i).2
theorem at_eq (i) : (at' i).inputs = inputs i ∧ (at' i).text = text i ∧ (at' i).Apart ∧ (inputs i).lineup = lineup i := by
  fin_cases i <;> exact ⟨rfl, rfl, by kern, rfl⟩
noncomputable def tested : Floating := have l : Room.Framed Floats.frame 51 := ⟨Floats.cut, Floats.laid_fits, Floats.tests, Floats.small⟩
  have m i : Room.Numbered (at' i).inputs .. := (at_eq i).1 ▸ numbered i
  { last := 3, few := by decide, room := at', spec := ⟨Bf16.spec, Bf16.contents, []⟩, parameters := ⟨parameters⟩, entry i := key i
    most := 52, places g := bif g then (1044480, 46, 46) else (1044480, 101, 101), further := none
    plain := Room.plain Bf16.plain Bf16.paired.2, entries, apart := by decide +kernel
    frame := _, turn, papers i := Z i, bound := _, framed := l, numbered := m, labels i := (at_eq i).2.2.1, whole := rfl
    like i := ⟨by fin_cases i <;> rfl, by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩), by fin_cases i <;> exact ⟨rfl, rfl⟩,
      by fin_cases i <;> exact ⟨by kern, rfl, rfl⟩, by fin_cases i <;> rfl,
      by rw [(at_eq i).2.1, (at_eq 0).2.1]; exact texts_alike (wholes i i.2) (wholes 0 (by decide)) (made i)⟩
    once i := ⟨by fin_cases i <;> rfl, by fin_cases i <;> rfl⟩
    constants i _ _ _ h := by
      obtain ⟨a, b, -, d⟩ := at_eq i; have room := ties i i.2; rw [← d, ← b, ← a] at room
      exact (m i).stocked l h rfl room }
/-- **The set.** -/
noncomputable def family : OpenFamily := tested.family
@[reducible] def floats (i : Fin count) : Bfloat := (at' i).inputs.floats Floats.frame (turn i)
theorem owes : family.Exact floats := tested.owes
end Sets.Bf168KPacked
