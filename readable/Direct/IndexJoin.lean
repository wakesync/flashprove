-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a key says of its index serves the start. -/
import Direct.IndexStart
import Direct.TidyPlays
import Direct.Begun
import Direct.Frame
namespace Readable
open KL Direct
variable [S : Setting]
theorem Program.indexNear {P : Program} (laid : P.Laid) (some : P.index.isSome) (rows : S.rows = P.indexShape.2)
    (h : ∀ x ∈ P.near, x.2.johnson → Readable.Indexing S.ground S.start x) : IndexNear S.rows := by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 some
  obtain ⟨a, b, -⟩ := laid.2 q e
  refine h (_, _) ?_ (indexCode_ok 0).1
  rw [rows, near, indexShape, e, Option.map_some, b, a, show codeOf (2 ^ 31) (2 ^ 27) 0 = (indexCode 0).decoded by
    decide +kernel]; rfl
theorem Direct.startsIndex {file} {points : LeafV} (fits : ∀ A ∈ matrices, A.Fits cardCount) (at' : points.entry = S.start indexZ)
    (near : IndexNear S.rows) : StartsIndex (startIndex.V file points) := fun s fine => wp_mono (wp_startIndex fits at') <| by
  rintro ⟨z, x⟩ _ ⟨rfl, a, b, h, k⟩
  obtain ⟨u, v⟩ := k (h.sized ▸ near)
  exact ⟨.refl fine, ⟨v, by rw [h.new]; exact ⟨rfl, rfl⟩⟩, fun _ => (fine_unsigned a b).1, fun _ m => h.laid fits m u⟩
end Readable
