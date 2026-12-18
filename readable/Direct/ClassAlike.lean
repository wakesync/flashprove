-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Keys of one class share their one-time programs. -/
import Direct.ClassKeyed
import Consts.Quote
namespace Readable
theorem Menu.Class.once_eq (C : Menu.Class) (b) : let f (C : Menu.Class) := let _ := C.outline Menu.allChannels
    (guardFrame, guardProof b); f C = f C.once := by
  obtain ⟨_, _, _, _, _, _, _ | n, _⟩ := C
  · dsimp only; kern
  · rw [once, show min (n + 1) 1 = 1 by omega]; dsimp only; kern
theorem Inputs.class_sides {x y : Inputs} {C C' lines passes K K'} (m : x.menu = some (C, lines)) (m' : y.menu = some (C', lines)) (e : key x passes = .ok K)
    (e' : key y passes = .ok K') (same : C.once = C'.once) (c : ∀ a ∈ ["ranges", "link", "guard", "guard-link"], x.choices a = y.choices a)
    (files : x.modelFile = y.modelFile ∧ x.guardFile = y.guardFile) : K.weights = K'.weights ∧ K.safeguard = K'.safeguard := by
  obtain ⟨T, t, e⟩ := except_ok e; obtain ⟨T', t', e'⟩ := except_ok e'
  obtain ⟨_, f, rfl⟩ := texts_menu m t; obtain ⟨_, f', rfl⟩ := texts_menu m' t'; cases (same ▸ f).symm.trans f'
  have b := (C.once_eq y.guardFile).trans (same ▸ (C'.once_eq _).symm)
  simp only [List.forall_mem_cons, Prod.mk.injEq] at b c
  simp only [files, same, b, c] at e e'
  obtain ⟨_, -, e⟩ := except_ok e; obtain ⟨_, -, e'⟩ := except_ok e'
  iterate 4 obtain ⟨_, u, e⟩ := except_ok e; obtain ⟨_, v, e'⟩ := except_ok e'; cases u.symm.trans v
  cases e; cases e'; exact ⟨rfl, rfl⟩
end Readable
