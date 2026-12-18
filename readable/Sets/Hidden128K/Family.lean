-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Counts
import Sets.Hidden128K.Tied
import Sets.Hidden128K.Rooms
import Sets.Hidden128K.Room
import Sets.Hidden128K.Inside
import Sets.Hidden128K.Entered
import Sets.Hidden128K.Sited
import Consts.Family
import Emit.ClassTwin
open KL Readable Consts
set_option maxRecDepth 100000
noncomputable section
namespace Sets.Hidden128K
def at' (i : Fin count) : Room := (rooms.get i).2
def published : Bridge.Layout := ⟨[], [_root_.Hidden128.filed.map (·.1) ++ @guardLaid (_root_.Hidden128.onceClass.outline Menu.allChannels)]⟩
theorem laid_eq : laid = published := by rw [laid, _root_.Hidden128.entries_eq]; rfl
theorem at_eq (i) : (at' i).inputs = inputs i ∧ (at' i).text = text i ∧ (at' i).Apart ∧ (at' i).laid = published ∧ (inputs i).lineup = lineup i := by
  fin_cases i <;> exact ⟨rfl, rfl, by kern, laid_eq, rfl⟩
theorem setup (i) : (at' i).setup = ⟨published, lineup 0⟩ := by obtain ⟨a, -, -, b, c⟩ := at_eq i; rw [Room.setup_menu (a ▸ (kinds i).1), a, b, c]; rfl
theorem within : ∀ x ∈ _root_.Hidden128.filed.map (·.1), x.n.kind = .weight ∧ x.inside [268435455, 3151] :=
  List.forall_mem_map.2 fun q m => ⟨of_decide_eq_true (List.all_eq_true.1 weights q m), List.all_eq_true.1 _root_.Hidden128.«inside» q m⟩
theorem classed (i) : (at' i).Classed (kind i).1 (kind 0).2 := by
  obtain ⟨a, -, -, -, c⟩ := at_eq i; obtain ⟨m, -, d, -, g⟩ := kinds i
  refine ⟨a ▸ m, by rw [a, c, d]; fin_cases i <;> exact ⟨rfl, rfl⟩, by fin_cases i <;> kern, (counts i).1.2.2.2.2.2, ?_⟩
  rw [setup, published, g]; exact @only_guard' (_) _ (within · · |>.1)
/-- **The set.** -/
def family : ClassFamily :=
  { last := 3, few := by decide, room := at', spec := ⟨spec, contents, []⟩, parameters := ⟨parameters⟩, entry i := key i, most := 54, places := Hidden.places
    further := none, whole := ⟨rfl, rfl⟩, kind i := (kind i).1, lines := (kind 0).2, ends := (_, _), inputs := classed
    plain := Room.plain plain paired.2, entries, apart := by decide +kernel
    like i := ⟨⟨by fin_cases i <;> rfl, by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩), by fin_cases i <;> exact ⟨rfl, rfl⟩,
      by fin_cases i <;> exact ⟨rfl, rfl, rfl⟩, by fin_cases i <;> rfl,
      by rw [(at_eq i).2.1, (at_eq 0).2.1]; exact texts_alike (wholes i i.2) (wholes 0 (by decide)) (counts i).2⟩, (kinds i).2.1.trans (kinds 0).2.1.symm, (setup i).trans (setup 0).symm⟩
    constants i files passes K e t :=
      have ⟨a, b, c, l, d⟩ := at_eq i; have ⟨_, once, _, depth, g⟩ := kinds i
      ((classed i).constant (P := _root_.Hidden128.P) (D := _root_.Hidden128.D) e t c (a ▸ (counts i).1) (a ▸ d)
        (by rw [a, b, d]; exact ties _root_.Hidden128.lines_eq _root_.Hidden128.fulfilled _root_.Hidden128.ok i i.2) (g ▸ l) within
        (fun Y y => by rw [once] at y ⊢; obtain ⟨_, u, v⟩ := shaped; cases u.symm.trans y; rw [v]; decide)
        (by have := _root_.Hidden128.meets (_root_.Hidden128.numbers.getD i default) (by clear * -; revert i; decide); clear * - this; fin_cases i <;> exact this)
        ⟨_root_.Hidden128.served, by clear * -; fin_cases i; exacts [_root_.Hidden128.N2.suits, _root_.Hidden128.N4.suits, _root_.Hidden128.N8.suits, _root_.Hidden128.N16.suits]⟩
        fun T door shape terms => _root_.Hidden128.checks door rfl l (@guard_leaves (_)) shape (by rw [terms]; exact _root_.Hidden128.ended ..) (by rw [terms]; clear * -; revert i; decide)).imp_right
      fun k u => ⟨by rw [Inputs.Sited, depth, once, setup, ← laid_eq]; exact sited, k u⟩ }
theorem roots (i) : (at' i).root = (at' 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (at' i).inputs.choices a = (at' 0).inputs.choices a := by
  fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩)
theorem named : let r := at' 0; ∃ R, r.root = some R ∧ r.parts R := ⟨_, rfl, by kern⟩
end Sets.Hidden128K
