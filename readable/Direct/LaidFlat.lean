-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout, as the model's format reads it. -/
import Direct.Laid
import Direct.FormatFlat
namespace Readable
open KL Bridge Model
variable [M : Model] [Big prime]

/-- The text's name of a tensor. -/
def textName (i : ℕ) (key : String) : String := if i = 0 then key else s!"layer{i - 1}/{key}"
/-- u has, by name, the entries that the stack holds. -/
def Lays (oracles : List (String × List Shape)) (w : List ℕ → ZMod prime) (u : String → ℕ → ZMod prime) : Prop := ∀ (i j : ℕ) o x k, oracles[i]? = some o → o.2[j]? = some x →
  modelLayout[i]? = some k → ∀ n < volume x.rows * volume x.columns, u x.name n = w (k.entry M.cards (M.rowLength / M.cards) j (volume x.columns) n)
theorem named_lists (fit : modelFits) {w u} (h : Lays modelOracles w u) {q} (m : q ∈ weightNames) : Direct.Once.Lists (u q.1) (weightsIn w q.2.1.layer q.2.1.key) (tops q.2.2) := fun l hl => by
  obtain ⟨f, o, a, x, b, e⟩ := name_found fit m
  obtain ⟨i, a⟩ := List.getElem?_of_mem a; obtain ⟨j, b⟩ := List.getElem?_of_mem b
  have k := List.getElem?_eq_getElem (l := modelLayout) (i := i) (by simpa [modelLayout, layOracles] using (List.getElem?_eq_some_iff.1 a).1)
  obtain ⟨_, _, g, v, -, r⟩ := weights_read (p := prime) fit rfl a b k
  obtain ⟨_, _, _⟩ := q; cases (e ▸ g :).symm.trans f
  rw [r, if_pos hl, ZMod.coe_valMinAbs, ← e, h i j o x _ a b k _ (v ▸ KL.flat_lt hl)]
theorem once_laid (fit : modelFits) {w u} (h : Lays modelOracles w u) : Direct.Once.Laid M.settings (weightsIn w) fun i key => u (textName i key) :=
  ⟨fun _ _ _ => least_small (by decide +kernel) _, fun j hj r m => by
    simpa [tops, KL.tops, Function.comp_def, textName] using! named_lists fit h (.tail _ (.tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map_of_mem m⟩))),
    named_lists fit h (.head _), named_lists fit h (.tail _ (.head _))⟩
end Readable
