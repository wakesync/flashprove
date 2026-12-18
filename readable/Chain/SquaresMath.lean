-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Distances under the weights of the pushes. -/
import Chain.Spots
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
open KL.Far (centre utmost)
variable [Setting] [M : Far] {B : Bits} {x : Pair} {w : OnPairs.V} {i : ℕ} {T : ℕ → 𝔽}
theorem score_add {ρ σ : (ℕ → 𝔽) → ℕ → ℕ → 𝔽} {c} : B.score x (fun y a d => ρ y a d + c * σ y a d) = B.score x ρ + c * B.score x σ := by
  simp only [Bits.score, overCodes, add_mul, mul_add, sum_add_distrib, mul_sum, mul_assoc, mul_left_comm c]
theorem score_sum {c : ℕ → 𝔽} : ∀ n, B.score x (fun y a d => ∑ l ∈ range n, c l * coarseAt y l a d) = ∑ l ∈ range n, c l * B.coarse x l
  | 0 => by simp [Bits.score, overCodes]
  | n + 1 => by simp only [sum_range_succ, score_add, score_sum n]; rfl
/-- The first push, and then the rungs. -/
def upward (T : ℕ → 𝔽) (l : ℕ) : 𝔽 := T (if l = 0 then 0 else l + 1)
def onRung (T : ℕ → 𝔽) : ℕ → 𝔽 | 0 => -T 0 - 128 * T 1 | l + 1 => 16 * upward T l - T (l + 2)
/-- At position i, the weights are those of T on the pushes. -/
structure WeighsRow (w : OnPairs.V) (i : ℕ) (T : ℕ → 𝔽) : Prop where
  (fine : w.fine [i] = T 1) (coarse : if isTotal then ∀ l < 65, w.coarse [l, i] = onRung T l else w.coarse [i] = onRung T 0)
  tops : w.onTops.map (· [i]) = if isTotal then (List.range 63).map (T <| · + 3) else [2048 * T 0]
  row : let K := M.setting; w.onRow [i] = (K.mid + (K.push 1).lift : ℤ) * T 1 + ∑ l ∈ range (K.pushes - 1),
    ((if !isTotal then 0 else if l < 64 then 16 * utmost (l + 1) else -2 ^ 12 : ℤ) +
      (if l = 0 then K.mid / 128 + (K.push 0).lift else centre l + 1 : ℕ) : ℤ) * upward T l
theorem WeighsRow.scored (h : WeighsRow w i T) : ∑ j ∈ range M.setting.pushes, T j * B.scored x j = B.score x (w.onRank i) := by
  have c := h.coarse
  unfold OnPairs.V.onRank KL.Far.Setting.pushes; rw [score_add, h.fine]
  cases t : isTotal <;> simp only [t, if_true, if_false, Bool.false_eq_true] at c ⊢
  · rw [show B.score x _ = _ by simpa using score_sum (c := fun _ => w.coarse [i]) 1]; simp [sum_range_succ, Bits.scored, c, t, onRung]; ring
  have shift : ∑ k ∈ range 64, T (k + 2) * (if k + 1 < 64 then B.coarse x (k + 2) else 0) + T 0 * B.coarse x 1 =
      ∑ k ∈ range 64, upward T k * B.coarse x (k + 1) := by
    rw [sum_range_succ, sum_range_succ' _ 63, if_neg (by omega), mul_zero, add_zero]
    exact congrArg₂ _ (sum_congr rfl fun k m => by rw [if_pos (by have := mem_range.1 m; omega)]; rfl) rfl
  rw [score_sum, sum_congr (s₁ := range 65) rfl fun l m => by rw [c l (mem_range.1 m)], sum_range_succ', sum_range_succ', sum_range_succ' _ 64,
    sum_congr rfl fun k _ => show _ = 16 * (T (k + 2) * if k + 1 < 64 then B.coarse x (k + 2) else 0) - T (k + 2) * B.coarse x (k + 1) by
      show T _ * (ite .. - _) = _; split <;> ring]
  simp only [onRung, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, ← shift, Bits.scored, t, if_true, zero_add]; ring
theorem WeighsRow.base (h : WeighsRow w (x.row % stripLength) T) :
    ∑ j ∈ range M.setting.pushes, T j * (B.base x j + (pushOf j).lift) = w.base B x.head x.row := by
  rw [OnPairs.V.base, ← List.zipWith_map_left (f := fun y : LeafV => y [x.row % stripLength]) (g := (· * ·)), h.tops, h.row, topsOf]
  unfold KL.Far.Setting.pushes
  cases t : isTotal <;> simp only [t, if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.cast_add, Int.cast_natCast]
  · simp [sum_range_succ, Bits.base, t, upward]; ring
  rw [List.range'_eq_map_range, List.map_map, List.zipWith_map, List.zipWith_self, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  iterate 3 rw [sum_range_succ']
  rw [sum_range_succ' _ 64, sum_range_succ' (fun k => _ * upward T (k + 1)) 63,
    add_left_comm, ← add_assoc (Finset.sum ..), ← add_assoc (Finset.sum ..), ← sum_add_distrib, add_left_comm, add_assoc, add_assoc, add_assoc, add_assoc (Finset.sum ..)]
  refine congrArg₂ _ (sum_congr rfl fun k m => ?_) (by simp [Bits.base, t, upward, show (pushOf 2).lift = 1 from rfl]; ring)
  show T (k + 3) * (ite .. + _ + _ + (1 : ℕ)) = T _ * (numberOn .. * _) + _ * T (k + 3)
  have := mem_range.1 m
  obtain rfl | p := k.eq_zero_or_pos; · simp [numberOn]; ring
  obtain rfl | q := eq_or_ne k 62; · simp; ring
  simp (disch := omega) only [if_pos, if_neg, add_comm 2, show 4 * (k + 2) - 7 - (4 * (k + 2) - 11) = 4 by omega, show 11 - 4 * (k + 2) = 0 by omega]
  push_cast; ring
theorem WeighsRow.weighed {B : ℕ → Bits} {t : ℕ → ℕ → 𝔽} {c} (h : WeighsRow w (x.row % stripLength) (c * t · 0)) : let D := B x.layer
    c * (pairsOf B).weighed x t = D.sees x (cardOf x.key) * D.score x (w.onRank (x.row % stripLength)) + D.gate x * w.base D x.head x.row +
      D.live 0 x.head * if x.Later then c * (M.setting.apart * t 0 0 + t 0 1) else 0 := by
  have : ∑ j ∈ range M.setting.pushes, t j 0 * apartAt x j = t 0 0 * apartAt x 0 :=
    sum_eq_single_of_mem 0 (by unfold KL.Far.Setting.pushes; split <;> simp) fun _ _ n => by simp [apartAt, n]
  simp only [← h.scored, ← h.base, Pairs.weighed, pairsOf, mul_add, sum_add_distrib, mul_left_comm (t _ 0), mul_assoc, ← mul_sum, this]
  simp only [apartAt, true_and]; split <;> ring
omit [Setting] M in
theorem cut_up {a b m : ℕ} (k : b < m) : (m * a + b) / m = a ∧ (m * a + b) % m = b := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]; exact ⟨rfl, rfl⟩
/-- A layer's term, under weights u on bands, v on blocks, y on a block's keys and t on (m, push, which). -/
theorem term_eq (f : Framed) {B : ℕ → Bits} {u v y : ℕ → 𝔽} {t : ℕ → ℕ → ℕ → 𝔽} {layer}
    (rows : ∀ a < bands, ∀ m < g, ∃ c, WeighsRow w ((g * a + m) % stripLength) (c * t m · 0) ∧ w.onStrip [(g * a + m) / stripLength] * c = u a)
    (keys : ∀ b < bands, ∀ j < g, w.keyWeight (g * b + j) = v b * y j) (later : w.onLater [] = ∑ b ∈ range bands, ∑ m ∈ range g,
      u b * v b * ∑ j ∈ range g, (if m < j then 1 else 0) * y j * (M.setting.apart * t m 0 0 + t m 0 1)) :
    w.term (B layer) layer = ∑ head ∈ range M.frame.heads, w.onHead layer head * ∑ a ∈ range bands, ∑ m ∈ range g, ∑ b ∈ range bands,
      ∑ j ∈ range g, u a * v b * y j * (pairsOf B).weighed ⟨layer, head, g * a + m, g * b + j⟩ (t m) := by
  have n : volume tokens = bands * g := by simp only [framed_volumes f]
  simp only [OnPairs.V.term, OnPairs.V.scores, OnPairs.V.others, OnPairs.V.allPairs, n, sum_digits, later, sum_mul, mul_sum, ← sum_add_distrib, ← add_assoc]
  refine sum_congr rfl fun head _ => sum_congr rfl fun a ha => sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm; obtain ⟨c, h, e⟩ := rows a (mem_range.1 ha) m hm
  refine (congrArg (_ + ·) (sum_ite_eq_of_mem _ a (fun _ => _) ha).symm).trans (sum_add_distrib.symm.trans ?_)
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_const_zero, ← sum_ite_irrel, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have := h.weighed (B := B) (x := ⟨layer, head, g * a + m, g * b + j⟩)
  rw [mem_range] at hj; rw [keys b (mem_range.1 hb) j hj, ← e]
  simp only [Pair.Later, cut_up hm, cut_up hj] at this
  by_cases k : a = b <;> by_cases l : m < j <;> simp only [k, l, if_true, if_false, false_and, true_and, add_lt_add_iff_left, sum_const_zero] at this ⊢ <;>
    linear_combination -(w.onHead layer head * w.onStrip [_] * v b * y j) * this
theorem weighed_sum {P : Pairs} {c : ℕ → 𝔽} {t : ℕ → ℕ → ℕ → 𝔽} :
    P.weighed x (fun i l => ∑ k ∈ range 2, t i l k * c k) = ∑ k ∈ range 2, c k * P.weighed x (t · · k) := by
  simp only [Pairs.weighed, sum_range_succ, sum_range_zero, zero_add, add_mul, sum_add_distrib, mul_comm _ (c _), mul_assoc, ← mul_sum]; split <;> ring
theorem sum_heads (f : Framed) (u F : ℕ → ℕ → 𝔽) (c) : ∑ layer ∈ range layers, ∑ head ∈ range M.frame.heads, (∑ seat ∈ range seats,
    ∑ card ∈ range M.cards, (if head = M.cards * seat + card then 1 else 0) * c * u card (layers * seat + layer)) * F layer head =
    c * ∑ card ∈ range M.cards, ∑ unit ∈ range units, u card unit * F (unit % layers) (M.cards * (unit / layers) + card) := by
  have n : M.frame.heads = seats * M.cards := (Nat.div_mul_cancel (f.cards ▸ f.heads.1)).symm
  rw [sum_congr rfl fun _ _ => sum_congr rfl fun h m => by simp only [mul_assoc]; rw [sum_split (n ▸ mem_range.1 m)], sum_comm, n, sum_digits, sum_comm]
  simp only [units, sum_digits, mul_sum]
  exact sum_congr rfl fun _ a => sum_congr rfl fun _ _ => sum_congr rfl fun _ b => by simp only [cut_up (mem_range.1 a), cut_up (mem_range.1 b), mul_assoc]
end Readable.Chain
