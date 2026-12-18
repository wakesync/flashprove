-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets of classes beside other sets. -/
import Direct.KinAll
import Direct.ClassFamily
namespace Readable
open KL Direct
/-- The safeguard's programs read the outline alone. -/
theorem Inputs.once_menu {x : Inputs} {C lines} (m : x.menu = some (C, lines)) : let _ := C.outline Menu.allChannels
    ∀ q ∈ (x.once true).toOption, q = (guardFrame, guardProof x.guardFile, x.choices "guard", x.choices "guard-link") := by
  unfold once; cases e : x.texts; · nofun
  obtain ⟨_, -, rfl⟩ := texts_menu m e; rintro _ _ ⟨⟩; rfl
theorem Inputs.sized_menu {x : Inputs} {C lines l} (m : x.menu = some (C, lines)) (h : ∀ Y, C.once.shapes = .ok Y → (C.once.laid Y).1.sizes = l) : x.Sized false l := by
  unfold Sized once; cases e : x.texts; · nofun
  obtain ⟨_, y, rfl⟩ := texts_menu m e; rintro _ ⟨⟩; exact h _ y
namespace ClassFamily
variable {F : ClassFamily} {files files'} (b : F.Built files)
theorem quiet : b.suite.Quiet ∧ (b.key 0).slots = (F.kind 0).own.head!.shape.prod := by
  have c := F.inputs 0; have e := b.expands 0; obtain ⟨K, k, -⟩ := b.opened 0
  rw [Room.key, k] at e; replace e := c.shown.symm.trans (Except.ok.inj e)
  obtain ⟨-, -, -, -, -, once⟩ := (Inputs.classed c.menu).tidy k; simp only [List.forall_mem_cons] at once
  exact ⟨b.quiet (e ▸ Bool.rec once.1.2.2 once.2.1.2.2), e ▸ (class_owns c.menu k).2.1⟩
theorem uniform (b' : F.Built files') : b.closed.tensors = b'.closed.tensors ∧ Set.range b.closed.protocol.weights = Set.range b'.closed.protocol.weights :=
  b.uniform b' ((quiet b).2.trans (quiet b').2.symm)
end Readable.ClassFamily
