-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf164KClassifier.Counts
import Sets.Bf164KClassifier.Tied
import Sets.Bf164KClassifier.Rooms
import Consts.Laid.Bf16Placed
open KL Readable Consts
set_option maxRecDepth 100000
namespace Sets.Bf164KClassifier
def at' (i : Fin count) : Room := (rooms.get i).2
theorem at_eq (i) : (at' i).inputs = inputs i ∧ (at' i).text = text i ∧ (at' i).Apart ∧ (inputs i).lineup = lineup i := by
  fin_cases i <;> exact ⟨rfl, rfl, by kern, rfl⟩
noncomputable def tested : Floating := have l : Room.Framed Floats.frame 51 := ⟨Floats.cut, Floats.laid_fits, Floats.tests, Floats.small⟩
  have m i : Room.Numbered (at' i).inputs .. := (at_eq i).1 ▸ numbered i
  { last := 2, few := by decide, room := at', spec := ⟨Bf16Classifier.spec, Bf16Classifier.contents, []⟩, parameters := ⟨parameters⟩, entry i := key i
    most := 52, places g := bif g then (1044480, 46, 46) else (1044480, 101, 101), further := some (_root_.Texts.told true (unfiledAt 32768 4))
    plain := Room.plain Bf16Classifier.plain Bf16Classifier.paired.2, entries, apart := by decide +kernel
    frame := _, turn, papers i := Z i, bound := _, framed := l, numbered := m, labels i := (at_eq i).2.2.1, whole := rfl
    like i := ⟨by fin_cases i <;> rfl, by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩), by fin_cases i <;> exact ⟨rfl, rfl⟩,
      by fin_cases i <;> exact ⟨by kern, rfl, rfl⟩, by fin_cases i <;> rfl,
      by rw [(at_eq i).2.1, (at_eq 0).2.1]; exact texts_alike (wholes i i.2) (wholes 0 (by decide)) (made i)⟩
    once i := ⟨by fin_cases i <;> rfl, _, ((at_eq i).1 ▸ rowed i : (at' i).inputs.Rowed ..).2.2.2.2⟩
    constants i _ _ _ h := by
      obtain ⟨a, b, -, d⟩ := at_eq i; have room := ties i i.2; rw [← d, ← b, ← a] at room
      refine (m i).classed (length := (terms i).rows) h l ?_ ?_ (a ▸ rowed i) room (by rw [a, b, d]; exact settings i i.2) <;> clear * - <;> fin_cases i
      all_goals first | exact ⟨rfl, rfl⟩ | decide }
/-- **The set.** -/
noncomputable def family : OpenFamily := tested.family
@[reducible] def floats (i : Fin count) : Bfloat := (at' i).inputs.floats Floats.frame (turn i)
theorem owes : family.Exact floats := tested.owes
end Sets.Bf164KClassifier
