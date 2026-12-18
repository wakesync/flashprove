-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The long tensors of the booked weights are their numbers. -/
import Dyadic.Worlds
import Floats.Booking
namespace Readable.Direct.Dy
open KL KL.Spec Bfloat Model List
theorem Grounded.booked [M : Bfloat] {X D W name} {k : Nm} {gs : List Axes} {η} (h : Grounded X D W) (e : X.Z = M.frame)
    (v : X.ends.lines = Readable.volume embeddingLines) (m : (name, k,
      gs.map Readable.volume ++ [4]) ∈ Bfloat.weightNames kinds [])
    (p : ∀ A ∈ gs, 0 < Readable.volume A) (r : InRange η) :
    W { k with kind := .long } (gs.map (index · η)) / 2 ^ 133 = Bf16.numbers W.weights k.layer k.key (gs.map (index · η)) := by
  have ⟨a, b⟩ := (forall_sets (P := fun i k x => ∀ l, Forall₂ (· ≤ ·) l (x.map (·.top)) →
    (W ⟨.long, i, k⟩ l / 2 ^ 133 : ℚ) = Bf16.numbers W.weights i k l)).1 fun _ m _ => h.weight m
  have c : Forall₂ (· ≤ ·) (gs.map (index · η)) ((gs.map Readable.volume).map (· - 1)) := by
    simpa [forall₂_same] using fun A u => Nat.le_sub_one_of_lt (index_lt r (p A u))
  generalize gs.map Readable.volume = s, gs.map (index · η) = l at *
  rcases mem_append.1 m with m | m
  · obtain ⟨q, y, u⟩ := mem_map.1 m
    simp only [Prod.mk.injEq, append_cancel_right_eq] at u; obtain ⟨-, rfl, rfl⟩ := u
    simp only [Bf16.lastShapes, Bf16.Whole.endShapes, cons_append, nil_append, forall_mem_cons, top_each] at b
    clear * - y c b e v; revert q; simp only [← e, ← v, append_nil, forall_mem_cons]
    exact ⟨b.2.2.1 l, b.2.2.2.1 l, b.2.2.2.2.1 l, b.1 l, b.2.1 l, nofun⟩
  · obtain ⟨i, lt, m⟩ := mem_flatMap.1 m; obtain ⟨q, y, u⟩ := mem_map.1 m
    simp only [Prod.mk.injEq, append_cancel_right_eq] at u; obtain ⟨-, rfl, rfl⟩ := u
    exact a i (e ▸ mem_range.1 lt) q (e ▸ y) l (by simpa [Function.comp_def] using c)
end Readable.Direct.Dy
