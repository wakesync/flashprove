-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Links modulo q. -/
import Modular.FromDy
import Modular.Queries
import Dyadic.Queries
namespace Readable.Direct.Dy
variable [Mod.Setting]
theorem Links.toM {q a d t u} (h : Links q a d t u) : Mod.Links q a.toM d t.toM u.toM :=
  { h with
    kind := let ⟨c, _, k, l⟩ := h.kind; ⟨c, _, by rw [toM_kind, k]; rfl, l⟩, good := h.good.toM, tagged := atom_toM ▸ h.tagged
    isPublic := by rw [atom_toM]; simpa using h.isPublic, axes := toM_axes.trans h.axes
    val θ card c s x j1 i j2 a₁ a₂ a₃ a₄ a₅ := by
      rw [← tabsM_lift θ]; simp only [val_toM, h.val _ card c s x j1 i j2 a₁ a₂ a₃ a₄ a₅, apply_ite (Dya.into _), map_one, map_zero]; rfl }
end Readable.Direct.Dy
