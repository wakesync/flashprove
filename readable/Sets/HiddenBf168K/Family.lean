-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Emit.Room
import Sets.HiddenBf168K.Rooms
import Sets.HiddenBf168K.Tied
import Mixed.Constant
import Mixed.Key
import Consts.Family
import Consts.Laid.HiddenBf16Placed
import Consts.Blend.All
open KL Readable
set_option maxRecDepth 100000
namespace Sets.HiddenBf168K
def turn (i : Fin count) : ℕ := [7, 6, 4, 8].getD i 0
@[reducible] def mixed (i : Fin count) : Mixed := (inputs i).mixed Blend.frame Blend.sizes (turn i)
def at' (i : Fin count) : Room := (rooms.get i).2
theorem at_eq (i) : (at' i).inputs = inputs i ∧ (at' i).text = text i ∧ (at' i).Apart ∧ (inputs i).lineup = lineup i := by
  fin_cases i <;> exact ⟨rfl, rfl, by kern, rfl⟩
theorem mixes (i) : (at' i).Mixes (Z i) Blend.frame Blend.sizes (turn i) (@Mixed.blend (mixed i)) := by
  have k : (lineup i, terms i, slots i, 1) ∈ Blend.keys := List.mem_of_getElem? (i := i) (by fin_cases i <;> kern)
  have b := Floats.meets _ (List.mem_append_right _ k); have c := Blend.suits _ k
  refine ⟨?_, ⟨?_, (at_eq i).2.2.1⟩, ?_, ?_, ?_, ?_⟩ <;> rw [(at_eq i).1] <;> fin_cases i
  all_goals first | exact ⟨b, c⟩ | rfl | (clear * -; kern) | exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by decide⟩
theorem lies (i) : Room.Lies (at' i).inputs.rowLength Blend.frame Blend.sizes 48 := by
  rw [(at_eq i).1]; fin_cases i <;> exact ⟨Blend.cut, Blend.laid_fits, Blend.tests, Blend.small, Blend.served 0⟩
theorem blends (i) : @Inputs.Blends (mixed i) (at' i).inputs 64 16 (turn i) := by
  have s := (lies i).fits (mixes i).stock; rw [(at_eq i).1] at s ⊢
  exact ⟨by fin_cases i <;> exact ⟨rfl, rfl⟩, decide_eq_true ⟨s .., by clear s; fin_cases i <;> kern⟩⟩
theorem ready (i) : (at' i).Ready := let _ := mixed i; (blends i).ready
theorem once (i) : (mixed i).once' = (mixed 0).once' := by fin_cases i <;> rfl
variable (most : ℕ) (places : Bool → ℕ × ℕ × ℕ)
/-- **The set**. -/
noncomputable def family : OpenFamily :=
  { last := 3, few := by decide, room := at', spec := ⟨HiddenBf16.spec, HiddenBf16.contents, []⟩, parameters := ⟨parameters⟩
    entry i := key i, most, places, further := none, plain := Room.plain HiddenBf16.plain HiddenBf16.paired.2, entries
    apart := by decide +kernel, format := @Mixed.inFormat (mixed 0), shape := let _ := mixed 0; Readable.inShape
    job i K N := (K.mixJob N (@Mixed.blend (mixed i)), Bridge.pairMeaning (K.slim N).unfed (at' i).setup)
    ready
    akin i := have files : (at' i).inputs.modelFile = (at' 0).inputs.modelFile ∧ (at' i).inputs.guardFile = _ := by fin_cases i <;> exact ⟨rfl, rfl⟩
      ⟨⟨by fin_cases i <;> rfl, by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩), files,
        by fin_cases i <;> exact ⟨by kern, rfl, rfl⟩, by fin_cases i <;> rfl, by
          rw [(at_eq i).2.1, (at_eq 0).2.1]; exact texts_alike (wholes i i.2) (wholes 0 (by decide)) (by fin_cases i <;> kern)⟩,
        (blends i).akin (blends 0) (once i) files⟩
    tied i _ _ _ e t := (mixes i).tied t (ready i).1 (ready i).2.1 e }
theorem owes : (family most places).Blends mixed := ⟨fun i => ⟨⟨_, _, _, blends i⟩, once i⟩, ⟨rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl, rfl⟩, fun i _ _ _ t => by
  obtain ⟨a, b, -, d⟩ := at_eq i; have room := ties i i.2; rw [← d, ← b, ← a] at room
  exact (mixes i).constant t (lies i) room⟩
end Sets.HiddenBf168K
