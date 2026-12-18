-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenBareOk.lean: widths of tables change neither format nor program. -/
import KL.TenBare
import KL.SaysEvery
namespace KL.Ten
variable (S : Settings)
theorem bare_caps {D : Dims} (K : Coding) (N : Norm) : @Coding.cap D K N.bare = K.cap N ∧ @Norm.cap D N.bare = N.cap := ⟨rfl, rfl⟩
attribute [local irreducible] Coding.cap Norm.cap in
theorem bare_parts (i) : (ranges S.bare i = ranges S i ∧ caps S.bare i = caps S i ∧ shorts S.bare i = shorts S i ∧ columns S.bare i = columns S i) ∧ S.bare.often i = S.often i ∧
    spreads S.bare i = (spreads S i).map fun q => { q with half := q.half.bare } := by
  have e {D : Dims} (L : Block) : @Block.halves D L.bare = L.halves.map fun q => (q.1.bare, q.2) := by unfold Block.halves Block.bare; cases L.router <;> rfl
  have r (L : Block) : L.bare.router.toList = L.router.toList.map (·.bare) ∧ L.bare.inner = L.inner.bare := by unfold Block.bare; cases L.router <;> exact ⟨rfl, rfl⟩
  simp only [ranges, caps, shorts, columns, spreads, Settings.often, Settings.cap, S.bare_block, S.bare_outer, e, r, fun {D} K N => (@bare_caps D K N).1, fun {D} N => (@bare_caps D .two N).2, List.flatMap_map, List.map_map, List.filter_map, List.map_flatMap]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
theorem bare_format : (body S.bare).Format = (body S).Format := by
  have h : head S.bare = head S := by simp only [head, Settings.headCap, S.bare_outer, S.bare_size]; rfl
  have a : once S.bare = once S := by simp only [once, strays, coded, narrower, bare_parts, S.bare_size, S.bare_block, h, List.map_map]; rfl
  have b : onceData S.bare = onceData S := by simp only [onceData, bare_parts, S.bare_size, S.bare_block, List.flatMap_map]; rfl
  show (once _).Passes (onceData _) = (once _).Passes (onceData _); rw [a, b]
end KL.Ten
namespace KL.Says
open KL.Ten
variable (S : Settings)
theorem Ten.bare_numbers (w M) : Ten.numbers S.bare w M = Ten.numbers S w M := by
  have e : Ten.layer S.bare w = Ten.layer S w := funext fun i => by
    simp only [Ten.layer, S.bare_block, S.bare_outer]; generalize S.block (i + 1) = L
    rw [show L.bare.soft.weight = _ from L.soft.bare_weight]; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _ | _, _, _⟩ := L ; · rfl
    congr 1; funext k; rcases k with _ | _ | _ <;> rfl
  simp only [Ten.numbers, e, S.bare_outer, S.bare_size]; rfl
theorem Ten.bare_second [Dims] (L : Block) : Ten.second L.bare = Ten.second L := by unfold Ten.second Block.bare; cases L.router <;> rfl
theorem Ten.bare_program (base M c) : Ten.program S.bare base M c = Ten.program S base M c := by simp only [Ten.program, S.bare_block, Ten.bare_second]; rfl
theorem Joined.bare_numbers (G w M) : Joined.numbers S.bare G w M = Joined.numbers S G w M := by
  have e (A : Soft) : A.bare.octave = A.octave := by unfold Soft.octave Soft.bare; cases A.cells <;> rfl
  simp only [Joined.numbers, Ten.bare_numbers, S.bare_block, show ∀ L : Block, L.bare.soft.octave = L.soft.octave from fun L => e _]
theorem Joined.bare_program (G base M) : Joined.program S.bare G base M = Joined.program S G base M := by simp only [Joined.program, S.bare_block, Ten.bare_second]; rfl
end KL.Says
