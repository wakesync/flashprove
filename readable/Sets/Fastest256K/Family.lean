-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Counts
import Sets.Fastest256K.Tied
import Sets.Fastest256K.Rooms
import Sets.Fastest.Fits
import Consts.Family
import Sets.Fastest256K.Spread
open KL Readable Consts
set_option maxRecDepth 100000
namespace Sets.Fastest256K
def at' (i : Fin count) : Room := (rooms.get i).2
theorem at_eq (i) : (at' i).inputs = inputs i ∧ (at' i).text = text i ∧ (at' i).Apart ∧ (inputs i).lineup = lineup i := by fin_cases i <;> exact ⟨rfl, rfl, by kern, rfl⟩
theorem fits (i) : (inputs i).fits := by fin_cases i <;> exact _root_.Fastest.fits_at rfl (.head _) rfl (.inr ⟨_, _, _, rfl⟩)
/-- **The set.** -/
noncomputable def family : Family :=
  { last := 4, few := by decide, room i := at' i.rev, spec := ⟨Fastest.spec, Fastest.contents, []⟩, parameters := ⟨parameters⟩, entry i := key i.rev, most := 55, places := _root_.Fastest.places, whole := rfl
    ends i := (.ofEvery _root_.Fastest.Z (plan i.rev).2.2.1 (plan i.rev).2.2.2, _root_.Fastest256K.honest (plan i.rev).2.2.1), further := none
    plain := Room.plain Fastest.plain Fastest.paired.2, entries k := (entries k).trans Fin.rev_surjective.exists
    apart := by decide +kernel
    inputs i := (at_eq i.rev).1 ▸ ⟨fits _, by fin_cases i <;> rfl⟩
    like i := ⟨by fin_cases i <;> rfl, by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩), by fin_cases i <;> exact ⟨rfl, rfl⟩,
      by fin_cases i <;> exact ⟨rfl, rfl, rfl⟩, by fin_cases i <;> rfl,
      by rw [(at_eq _).2.1, (at_eq _).2.1]; exact texts_alike (wholes _ i.rev.2) (wholes 4 (by decide)) ((counts i.rev).2.trans (counts 4).2.symm)⟩
    constants j files passes K e t := by
      generalize j.rev = i at e t ⊢
      obtain ⟨a, b, c, d⟩ := at_eq i; have h := Room.ran e t (a ▸ fits i) c
      have room := ties i i.2; have n := (counts i).1; rw [← d, ← b, ← a] at room; rw [← a] at n d
      refine .imp_right (fun k _ => k) ?_
      exact _root_.Fastest256K.constant h (List.getElem_mem _) (d.trans (by fin_cases i <;> rfl)) room n (by fin_cases i <;> exact ⟨rfl, rfl⟩) (a ▸ by fin_cases i <;> rfl) }
end Sets.Fastest256K
