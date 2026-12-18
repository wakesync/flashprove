-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysMenu.lean: what the families of a class share when they are read as programs at their live sizes. -/
import KL.SaysFramed
namespace KL.Says.Menu
open Finset Spec KL.Menu
open StatementLanguage hiding Model
open KL.Ends (Model)
/-- Each of eight cards has room for 64 experts, of which the first m are live. -/
def placed (m e : ℕ) : ℕ := 64 * (e / m) + e % m
section
variable {m : ℕ} (h : 0 < m ∧ m ≤ 64)
include h
theorem placed_parts (e) : placed m e / 64 = e / m ∧ placed m e % 64 = e % m := by have := Nat.mod_lt e h.1; unfold placed; omega
theorem placed_lt {a b} : placed m a < placed m b ↔ a < b := StrictMono.lt_iff_lt fun a b lt => by
  have := Nat.mod_lt a h.1; have x := Nat.div_add_mod a m; have := Nat.div_add_mod b m; unfold placed
  rcases (Nat.div_le_div_right (c := m) lt.le).lt_or_eq with k | k; omega; rw [k] at x ⊢; omega
theorem placed_iff {k} : k < 512 ∧ k % 64 < m ↔ ∃ e < 8 * m, placed m e = k := by
  refine ⟨fun ⟨a, b⟩ => ⟨m * (k / 64) + k % 64, by have := Nat.mul_le_mul_left m (show k / 64 ≤ 7 by omega); omega, ?_⟩, ?_⟩
  · rw [placed, Nat.mul_add_div h.1, Nat.mul_add_mod, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b]; omega
  · rintro ⟨e, lt, rfl⟩; have := (Nat.div_lt_iff_lt_mul h.1).2 lt; have := Nat.mod_lt e h.1; have := placed_parts h e; omega
end
theorem live_seen {K : KL.Menu.Parts} {m : KL.Menu.Mask} {t w} (h : K.spot m.name = some (0, t) ∧ ¬K.split m.name) : m.live (K.seen w) ≤ t + 1 := (card_le_card fun j k => mem_range.2 <| by
  have v : K.see (ofWeights w) m.name [j] = 1 := (mem_filter.1 k).2
  simp only [KL.Menu.Parts.see, if_neg h.2, h.1, List.getD_cons_zero] at v; split_ifs at v <;> omega).trans_eq (card_range _)
abbrev width := KL.Menu.width
attribute [local irreducible] Mask.live
variable [Depth] (M : Model) (w : Tensors)
/-- The head reads up to three bytes of each live channel. -/
def ends : Ends := { endsOf M w with head v k := w 0 "head/lines" [v, 8192 * (k / width w) + k % width w] }
/-- The rows of the longest request. -/
abbrev context : ℕ := if Depth.far then 2 ^ 17 else min (32 * Depth.reach.spans) 8191
def shape (layer : ℕ → List StatementLanguage.Block) : Architecture :=
  { vocabulary := M.vocabulary, width := width w, context := context, answerable := .marked, layers := (List.range (depth w)).map layer, finalNorm := Ints.norm, logitGain := .scalar }
/-- Only a block can tell of a cap. -/
abbrev Means (m : Meant) (F : Family) : Prop := Agrees m (width w) (M.logits w) (fun l i c => F.x.of (F.code w (M.embed w l) i (l.length - 1) c)) fun l => depth w ≠ 0 ∧ M.Capped w l
/-- The family G reads w as F reads v. -/
structure Sees (G : Family) (w : Tensors) (F : Family) (v : Tensors) : Prop where
  (tidy : F.Tidy v) (deep : F.Deep v (depth w)) (wide : width v = width w) (x : G.x = F.x)
  (code : G.code w = F.code v) (now : G.now w = F.now v) (later : G.later w = F.later v) (input : G.input w = F.input v)
/-- The class's ends, with so many bits under a logit. -/
abbrev classed (fs : List Family) (X : Narrow.More) (B : Batch) (q : Ends.Manner) (low : ℕ := 11) : Model := { ((model fs Ends.oneSlot).narrowed X).at B q with low }
variable {w} {fs : List Family} {F : Family} (C : Chosen fs w F) {X B q low}
local notation "whole" => classed fs X B q low
include C
theorem sees : Sees F w F w := ⟨C.tidy _ C.mem, C.deep, rfl, rfl, rfl, rfl, rfl, rfl⟩
omit C in
theorem seen {K m a} (c : parted K F B) (C : Chosen fs w (F.inParts K m a)) : Sees (F.inParts K m a) w F (K.seen w) :=
  ⟨tidy_seen c (C.tidy _ C.mem), deep_seen c C.deep, width_seen c, rfl, rfl, rfl, rfl, by unfold Family.input; rw [alive_seen c]; simp only [Family.inParts, Option.isSome_map]⟩
theorem sum_eq {u t v n} {x : ℕ → ℕ → ℤ} (hn : n ≤ 3) (h : ∀ j, ∀ c < width w, F.input w (F.code w u (depth w) t) j c = if j < n then x j c else 0) :
    ∑ k ∈ range (3 * 8192), (body fs).out w u t k * w 0 "head/lines" [v, k] = ∑ k ∈ range (n * width w), x (k / width w) (k % width w) * w 0 "head/lines" [v, 8192 * (k / width w) + k % width w] := by
  simp +contextual only [body, C.own, h]
  rw [split n _ fun j c => x j c * w 0 "head/lines" [v, 8192 * j + c], sum_congr rfl fun k _ => by rw [show [v, k] = [v, 8192 * (k / 8192) + k % 8192] by rw [Nat.div_add_mod]],
    split 3 8192 fun j c => (if c < width w then if j < n then x j c else 0 else 0) * w 0 "head/lines" [v, 8192 * j + c], ← sum_subset (range_mono hn) fun j _ m => by simp [mem_range.not.1 m]]
  refine sum_congr rfl fun j m => ?_
  rw [← sum_subset (range_mono (width_le w)) fun c _ k => by simp [mem_range.not.1 k]]
  exact sum_congr rfl fun c k => by simp [mem_range.1 m, mem_range.1 k]
theorem logit_eq {f l v n} {x : ℕ → ℕ → ℤ} (flat : capped w = 0) (hn : n ≤ 3) (h : ∀ j c, F.input w (F.code w (Model.embed whole w l) (depth w) (l.length - 1)) j c = if j < n then x j c else 0) :
    (ends whole w).logit (shape whole w f) (n * width w) (fun k => x (k / width w) (k % width w)) v = Model.logits whole w l v := by
  rw [Ends.logit, Model.logits, Model.headSum, Model.bend, show Model.cap whole w = 0 from flat, zero_mul, sub_zero, one_mul, add_zero, ite_self, Model.rawSum, show Model.inputs whole = 3 * 8192 from rfl, show (Model.body whole).out = (body fs).out from rfl, sum_eq C hn fun j c _ => h j c, show Model.loss whole w v = 2 ^ 31 * w 0 "head/unused" [v] from if_neg (lt_irrefl tokens)]; rfl
theorem capped_iff {l} : let u := Model.embed whole w l; let t := l.length - 1
    Model.Capped whole w l ↔ ∃ i < layers + 1, (if i ≤ depth w then F.now w u i t else 0) + (if 0 < i ∧ i - 1 ≤ depth w then F.later w u (i - 1) t else 0) ≠ 0 := by
  show (∃ i < layers + 1, own fs w _ ≠ 0) ↔ _; simp only [C.own]
theorem some_layer (h : (common fs).Passes [] w) : depth w ≠ 0 := fun z => by
  obtain ⟨W, -, rfl, h⟩ := h
  have k : prime ∣ W.weights 1 skips [0] := (h.of_all (.head _) 0 ok_zero).zero (word 1 skips) (by simp)
  rw [C.skip 0 layers_le.1, z, if_neg (lt_irrefl 0)] at k; exact absurd (zero_of_le k (by simp) (by simp)) one_ne_zero
end KL.Says.Menu
