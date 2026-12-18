-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tiling has all tiles, in lots that lie end to end. -/
import Chain.States
import Chain.Scores
import Chain.NetTwins
import Direct.StageLayout
noncomputable section
namespace Readable.Chain
open List Direct Model
twin tiling
theorem sum_lots {most : ℕ} (n) : ∀ k, ((range k).map fun i => min most (n - most * i)).sum = min n (most * k)
  | 0 => by simp
  | k + 1 => by rw [range_succ, map_append, sum_append, sum_lots n k, mul_add]; simp; omega
theorem pages_lots : ∀ (l : List ℕ) n, ((l.scanl (· + ·) n).zipWith Lot.mk l).map (·.pages) = l
  | [], _ => by simp | _ :: l, _ => by simp [pages_lots l]
variable [M : Far] {T : Tiling} (f : Framed)
structure Tiling.Tiles (T : Tiling) : Prop where
  (ok : T.Ok) (all : T.tiles.reduceOption = tileGroups.flatten) (length : T.tiles.length = perPage * T.pages)
theorem Tiling.Tiles.fine (h : T.Tiles) : T.Fine := fun _ m => h.all ▸ reduceOption_mem_iff.2 m
theorem tiled_lt {q} (h : q ∈ tileGroups.flatten) : q.1 < bands ∧ q.2 < bands := by
  obtain ⟨⟩ := q; simp [tileGroups] at h; omega
include f
theorem page_eq : perPage * g = page ∧ 0 < g ∧ 0 < perPage := by unfold perPage; rcases f.g with e | e <;> rw [e] <;> decide
theorem Tiling.Tiles.covers (h : T.Tiles) : T.Covers := by
  obtain ⟨p, pos, per⟩ := page_eq f; have heads : M.cards * seats = M.frame.heads := Nat.mul_div_cancel' (f.cards ▸ f.heads.1)
  have c : 0 < M.cards := f.cards ▸ by decide
  have split {n a b : ℕ} (x : b < n) : (n * a + b) / n = a ∧ (n * a + b) % n = b := by
    simp [Nat.mul_add_div (Nat.zero_lt_of_lt x), Nat.div_eq_of_lt, Nat.mod_eq_of_lt, x]
  refine ⟨fun c m n lt x e => ?_, fun x ⟨a, b, _, _⟩ t => ?_⟩
  · obtain ⟨q, u, rfl⟩ := Option.map_eq_some_iff.1 e
    have t := h.fine q (mem_of_getElem? (Option.join_eq_some_iff.1 u)); have := tiled_lt t; have r := Nat.mod_lt c.2.2.2 pos
    simp only [Tiling.cells, Finset.mem_product, Finset.mem_range, units] at m
    have := Nat.div_lt_of_lt_mul (m.2.1.trans_eq (mul_comm ..))
    refine ⟨⟨Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt m.2.1)), ?_, ?_, ?_⟩, by simpa only [Pair.Tiled, split lt, split r]⟩ <;>
      dsimp only <;> nlinarith
  obtain ⟨i, e⟩ := getElem?_of_mem (reduceOption_mem_iff.1 (h.all.symm ▸ show _ ∈ _ from t)); have lt := h.length ▸ (List.getElem?_eq_some_iff.1 e).1
  have r := Nat.mod_lt x.key pos; have := Nat.mod_lt i per; have := Nat.div_lt_of_lt_mul (heads ▸ b)
  refine ⟨(x.head % M.cards, layers * (x.head / M.cards) + x.layer, i / perPage, g * (i % perPage) + x.key % g), ?_, _, Nat.mod_lt x.row pos,
    by simp only [Tiling.pair, split a, split r, Nat.div_add_mod, e, Option.join_some, Option.map_some, Option.mem_def]⟩
  simp only [Tiling.cells, Finset.mem_product, Finset.mem_range, units]
  exact ⟨Nat.mod_lt _ c, by nlinarith, Nat.div_lt_of_lt_mul lt, by nlinarith⟩
theorem wp_tiling [Setting] [Judge] {s Q} (h : ∀ T : Tiling, T.Tiles → Q T s) : wp tiling.V s Q := by
  refine wp_bind (wp_choice fun sizes => wp_bind (wp_require fun u => wp_pure (h _ ⟨endToEnd .., ?_, ?_⟩)))
  · generalize tileGroups = l; induction l <;> simp_all [reduceOption, rightpad]
  rw [Tiling.pages, pages_lots]
  obtain ⟨a, b, e⟩ : ∃ a b, tileGroups = [a, b] := ⟨_, _, rfl⟩
  rw [e] at u ⊢; simp only [decide_eq_true_eq, length_eq_two] at u; obtain ⟨⟨x, y, rfl⟩, u⟩ := u
  have k {n m : ℕ} (z : 0 ≠ m) : min n (m * ceilDiv n m) = n := min_eq_left (mul_comm m _ ▸ le_ceilDiv_mul z.symm.bot_lt)
  simp at u
  simp [sum_lots, k u.1, k u.2.1, le_ceilDiv_mul (page_eq f).2.2, add_mul, ← add_assoc, mul_comm perPage]
end Readable.Chain
