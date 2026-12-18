-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the text reads of the angles. -/
import Sets.Fastest.Settings
import Protocol.Attention
open Consts
theorem Fastest.stretch_of (M : Readable.Model) {x y} (t : Table 500000 2048 8192 4197184 x y) (c : M.settings.cos = x) (s : M.settings.sin = y) : @Readable.Model.stretch M = 2049 := by
  unfold Readable.Model.stretch; rw [c, s]
  have some : ∀ (l : List ℕ) (f : ℕ → ℤ) a, l.foldl (fun m k => max m (f k)) a = a ∨ ∃ k ∈ l, f k = l.foldl (fun m k => max m (f k)) a := fun l f => by
    induction l with
    | nil => exact fun _ => .inl rfl
    | cons k l ih => exact fun a => (ih (max a (f k))).elim (fun e => (max_choice a (f k)).imp e.trans fun u => ⟨k, .head _, (e.trans u).symm⟩) fun ⟨j, m, e⟩ => .inr ⟨j, .tail _ m, e⟩
  have e : (x.zipWith (· ^ 2 + · ^ 2) y).toList = (List.range x.size).map fun k => x.getD k 0 ^ 2 + y.getD k 0 ^ 2 :=
    List.ext_getElem (by simp [t.size, t.size']) fun i a _ => by simp at a; simp [a]
  have top := some (List.range x.size) (fun k => x.getD k 0 ^ 2 + y.getD k 0 ^ 2) 0; rw [t.top _ (by rw [t.size]; decide)] at top
  rw [← Array.foldl_toList, e, List.foldl_map, fold_most t.le _ _ (by decide) (.inr (top.resolve_left (by decide)))]; decide +kernel
theorem Fastest.stretch (M : Readable.Model) : M.settings.cos = Z.cos → M.settings.sin = Z.sin → @Readable.Model.stretch M = 2049 := stretch_of M turns
