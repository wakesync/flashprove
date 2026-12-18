-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenBare.lean: settings without the widths of tables, which follow from the plan. -/
import KL.Ten
namespace KL.Ten
def Norm.bare (N : Norm) : Norm := { N with root := 0, m := 0, spill := 0 }
def Soft.bare (A : Soft) : Soft := { A with bound := 0, ceiling := 0, top := 0, far := 0, mask := 0, m := 0, rest := 0, cells := A.cells.map ({ · with direct := false }) }
def Half.bare (H : Half) : Half := { H with left := 0 }
def Router.bare (R : Router) : Router := { R with half := R.half.bare, far := 0, under := 0, gap := 0 }
def Block.bare (L : Block) : Block := { L with soft := L.soft.bare, inner := L.inner.bare, outer := L.outer.bare, plain := L.plain.bare, router := L.router.map (·.bare) }
def Settings.bare (S : Settings) : Settings := { S with start := S.start.bare, layers := S.layers.map (·.bare) }
theorem Settings.bare_block (S : Settings) (i) : S.bare.block i = (S.block i).bare := by
  simp only [block, bare, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases S.layers[i - 1]? <;> rfl
theorem Settings.bare_outer (S : Settings) (i) : S.bare.outer i = (S.outer i).bare := by unfold outer; split; exacts [rfl, congrArg (·.outer) (S.bare_block i)]
theorem Settings.bare_size (S : Settings) : S.bare.layers.size = S.layers.size := Array.size_map ..
theorem Soft.bare_weight (A : Soft) : A.bare.weight = A.weight := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _ | _, _, _⟩ := A <;> rfl
theorem Soft.bare_attend (A : Soft) : A.bare.attend = A.attend := by funext; unfold attend; rw [bare_weight]; rfl
theorem Settings.bare_bare (S : Settings) : S.bare.bare = S.bare := by
  have (L : Block) : L.bare.bare = L.bare := by obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _ | _, _, _⟩, _, _, _, _, _, _, _, _, _ | _, _, _⟩ := L <;> rfl
  simp only [bare, Array.map_map, Function.comp_def, this]; rfl
end KL.Ten
