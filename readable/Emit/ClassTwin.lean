-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rooms of a class write the same twin. -/
import Direct.ClassFamily
import Emit.TwinRoom
namespace Readable
open KL
theorem Room.Classed.laidLike {r r' : Room} {C C' lines} (c : r.Classed C lines) (c' : r'.Classed C' lines) (once : C.once = C'.once)
    (same : r.setup = r'.setup) {T T'} (t : r.inputs.texts = .ok T) (t' : r'.inputs.texts = .ok T') : r.LaidLike r' := by
  have q : r.inputs.terms.toManner = r'.inputs.terms.toManner := (Inputs.menu_terms c.menu).1 ▸ (Inputs.menu_terms c'.menu).1 ▸ congrArg (·.terms.toManner) once
  obtain ⟨_, f, rfl⟩ := Inputs.texts_menu c.menu t; obtain ⟨_, f', rfl⟩ := Inputs.texts_menu c'.menu t'; cases (once ▸ f).symm.trans f'
  exact ⟨by rw [t, t', once]; rfl, by rw [same], fun _ => by rw [laidAs, laidAs, same, q]⟩
theorem ClassFamily.twinning (F : ClassFamily) {files} (b : F.Built files) (i) : let r := F.room i; let r' := F.room 0; r.root = r'.root →
    (∀ a ∈ ["twin", "root", "root-link"], r.inputs.choices a = r'.inputs.choices a) → r.twinning files = r'.twinning files := by
  obtain ⟨_, k, e⟩ := map_ok (b.expands i); obtain ⟨_, k', e'⟩ := map_ok (b.expands 0); obtain ⟨l, once, laid⟩ := F.like i
  obtain ⟨_, t, -⟩ := except_ok k; obtain ⟨_, t', -⟩ := except_ok k'
  refine b.twinsAlike ((F.inputs i).laidLike (F.inputs 0) once laid t t') ?_
  rw [← e, ← e', (F.inputs i).shown, (F.inputs 0).shown]
  exact congrArg (fun C : Committed => { C with commit := C.commit.blinded }) (Inputs.class_sides (F.inputs i).menu (F.inputs 0).menu k k' once l.choices l.files).1
end Readable
