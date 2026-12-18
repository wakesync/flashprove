-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest8KPacked.Counts
import Sets.Fastest8KPacked.Tied
import Sets.Fastest8KPacked.Rooms
import Sets.Fastest.Fits
import Consts.Family
open KL Readable Consts
set_option maxRecDepth 100000
namespace Sets.Fastest8KPacked
def at' (i : Fin count) : Room := (rooms.get i).2
theorem at_eq (i) : (at' i).inputs = inputs i ∧ (at' i).text = text i ∧ (at' i).Apart ∧ (inputs i).lineup = lineup i := by fin_cases i <;> exact ⟨rfl, rfl, by kern, rfl⟩
theorem fits (i) : (inputs i).fits := by fin_cases i <;> exact _root_.Fastest.fits_at rfl (.head _) rfl (.inl rfl)
theorem meets (i : Fin count) : Meets _root_.Fastest.Z _root_.Fastest.G 500000 _root_.Fastest.ending (terms i) (slots i) (spans i) 256 := by
  have := _root_.Fastest.shared ((terms i).rows, slots i / spans i) (by revert i; decide); fin_cases i <;> exact this
/-- **The set.** -/
noncomputable def family : Family :=
  { last := 3, few := by decide, room := at', spec := ⟨Fastest.spec, Fastest.contents, []⟩, parameters := ⟨parameters⟩, entry i := key i, most := 54, places := _root_.Fastest.places, whole := rfl
    ends _ := (.ofTen _root_.Fastest.Z, honesty _root_.Fastest.Z), further := none
    plain := Room.plain Fastest.plain Fastest.paired.2, entries, apart := by decide +kernel
    inputs i := (at_eq i).1 ▸ ⟨fits i, by fin_cases i <;> rfl⟩
    like i := ⟨by fin_cases i <;> rfl, by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩), by fin_cases i <;> exact ⟨rfl, rfl⟩,
      by fin_cases i <;> exact ⟨rfl, rfl, rfl⟩, by fin_cases i <;> rfl,
      by rw [(at_eq i).2.1, (at_eq 0).2.1]; exact texts_alike (wholes i i.2) (wholes 0 (by decide)) (counts i).2⟩
    constants i files passes K e t := by
      obtain ⟨a, b, c, d⟩ := at_eq i; have h := Room.ran e t (a ▸ fits i) c
      have room := ties i i.2; have n := (counts i).1; rw [← d, ← b, ← a] at room; rw [← a] at n d
      refine .imp_right (fun k _ => k) ?_
      exact h.stock_ten _root_.Fastest.fine _root_.Fastest.tests d room n (meets i) (a ▸ by fin_cases i <;> decide) }
end Sets.Fastest8KPacked
