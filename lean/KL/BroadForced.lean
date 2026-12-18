-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadForced.lean: the rest of a layer of the family wide is forced (after MenuIntsForced). -/
import KL.BroadFront
import KL.BroadRanks
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (member code_bits)
open Sized (channel dense line sum_le val_line)
variable [Z : Shape] [Reach] {W : World} {e : Env} {B : Batch} {a s r t i : ℕ} {D : Data} {X : ℕ → Row} {m w : Layer}
local notation "w₀" => World.weights W 0
local notation "wᵢ" => World.weights W i

theorem outer_ok (z : Z.ok) (i) : (outer i).ok (if i = 0 then 2 ^ 23 else 2 ^ 88 - 2 ^ 81) :=
  have k {N : Ints.Norm} {A} (h : N.ok A) : Norm.ok { N with width := Z.c + 1 } A := decide_eq_true ⟨decide_eq_true ⟨Nat.succ_pos _, z.1, (of_decide_eq_true (of_decide_eq_true h).1).2.2⟩, (of_decide_eq_true h).2⟩
  k (N := Z.aim.outer i) (Z.aim.every (P := fun i N => N.ok (if i = 0 then 2 ^ 23 else 2 ^ 88 - 2 ^ 81)) i (by cases Z.aim <;> exact ⟨by decide, fun _ => (if_neg (Nat.succ_ne_zero _)).symm ▸ by decide⟩))
/-- The inner code's features, from the table of the kind that is on. -/
theorem val_inner (F : Facts m wᵢ) {x y : Ex} {n : ℤ} (p : lit wᵢ "plain" = 1 → x.val W e = n) (q : lit wᵢ "experts" = 1 → y.val W e = n) : (switch i "plain" * x + switch i "experts" * y).val W e = n := by
  rcases F.kind with k | k <;> values [val_lit, k, one_mul, zero_mul, add_zero, zero_add]
  exacts [p k.1, q k.2]
theorem dense_val (F : Facts w₀ wᵢ) (H : Here B a s t e) {code : ℕ → ℤ} {A} (h : ∀ g < Z.n + 1, ∀ j < 128, W ⟨.cell, i, "h"⟩ [a, s, t, g, j] = hidden w₀ wᵢ "" [] (code · / 8) g j ∧ |hidden w₀ wᵢ "" [] (code · / 8) g j| ≤ A) :
    (((onDense B i * weight i "second_down" (each [channel, dense, member])).sums [dense, member]).val W e = second w₀ wᵢ code (e channel) ∧ |second w₀ wᵢ code (e channel)| ≤ 2 ^ 22 * A) ∧
    ((weight i "words/loudness" (each [dense]) * onDense B i * weight i "down" (each [channel, dense, member])).sums [dense, member]).val W e = plain w₀ wᵢ code (e channel) ∧ |plain w₀ wᵢ code (e channel)| ≤ 2 ^ 35 * A :=
  have := H.ok channel
  ⟨⟨H.sum dense rfl fun g a H => H.sum member rfl fun j b H => by values [List.foldr_nil, onDense, H.tok]; simp [(h g a j b).1], (sum_le F.ok.2.1 fun g a => abs_sum_le fun j b =>
    abs_mul_le (h g a j b).2 (F.abs _ (axes := [channel, dense, member]) (-128) 127 (n := 0) (A := 128) listed (.cons this inside))).trans (by omega)⟩,
   H.sum dense rfl fun g a H => H.sum member rfl fun j b H => by values [List.foldr_nil, onDense, H.tok]; simp [(h g a j b).1], (sum_le F.ok.2.1 fun g a => abs_sum_le fun j b =>
    abs_mul_le (abs_mul_le (F.abs _ (axes := [dense]) 0 2047 (n := 0) (A := 2048) listed inside) (h g a j b).2) (F.abs _ (axes := [channel, dense, member]) (-512) 511 (n := 0) (A := 512) listed (.cons this inside))).trans (by omega)⟩
theorem Facts.times (F : Facts m w) {g} (h : g ≤ Z.n) : 0 ≤ w ("words/" ++ "" ++ "times") [g] ∧ w ("words/" ++ "" ++ "times") [g] ≤ 127 := F.ranges (Broad.words "times" [dense] 7) listed [g] (.cons h .nil)
theorem block_forced (hW : Based D W) (F : Facts w₀ wᵢ) (brief : Brief w₀ wᵢ) (h1 : (inner.words B i "middle" 0).Hold W) (h3 : (plainTable B i).own.Hold W) (h5 : (block B i).Hold W) (h' : Further B i W)
    (hp : lit wᵢ "plain" = 1 → (inner.inner B i none).own.Hold W) (H : Here B a s r e)
    (hx : lit wᵢ "experts" = 1 → ∀ e, Here B a s r e → let code := coded w₀ wᵢ X t; (Sized.coded B i "routed/inner" (inner.shift + 3)).val W e = codeFine.feature (code (e channel) / 8) (e two) ∧
      (routedOf B i).val W e = routed w₀ wᵢ code (e channel) ∧ |routed w₀ wᵢ code (e channel)| ≤ 2 ^ 87 + 2 ^ 85)
    (hV : ∀ c < Z.c + 1, ((lit wᵢ "o" = 1 → W ⟨.cell, i, "second_o/sums"⟩ [a, s, r, c] = output w₀ wᵢ X "second_o" t c) ∧ |output w₀ wᵢ X "second_o" t c| ≤ 2 ^ 38) ∧
      W ⟨.cell, i, "middle"⟩ [a, s, r, c] = middle w₀ wᵢ X t c ∧ |middle w₀ wᵢ X t c| ≤ 2 ^ 59) :
    ∀ c < Z.c + 1, W ⟨.cell, i, "end"⟩ [a, s, r, c] = ending w₀ wᵢ X t c ∧ |ending w₀ wᵢ X t c| ≤ 2 ^ 88 - 2 ^ 81 := fun c hc => by
  have ft := features_forced (n := (coded w₀ wᵢ X t · / 8)) hW F H (fun e he => (h5 e he).zero _ (.tail _ (.head _))) fun e H => val_inner F (fun u => val_coded H fun k hk => by
    have code := inner.inner_forced (norms_ok F.ok.1 0).2 F.innerWords H h1 (hp u) (fun c m => (hV c m).2.imp_right (·.trans (by norm_num))) _ (Nat.lt_succ_of_le (H.ok channel))
    simp only [code.2]; exact code_bits code.1 hk le_rfl) fun u => (hx u e H).1
  have row (g) (hg : g < Z.n + 1) (j) (hj : j < 128) : W ⟨.cell, i, "h"⟩ [a, s, r, g, j] = hidden w₀ wᵢ "" [] (coded w₀ wᵢ X t · / 8) g j ∧ |hidden w₀ wᵢ "" [] (coded w₀ wᵢ X t · / 8) g j| ≤ 144 * 7900000 + 1 := by
    have H := (H.update dense (Nat.le_of_lt_succ hg)).update member (i := j) inside
    have u : update (update e dense g) member j dense = g := by simp
    have pl (key) : (plainSum B i key).val W _ = _ := val_line H (f := two) (us := [dense, member]) (by decide) (by simp) ft
    have z := (h5 _ H.ok).zero _ (.tail _ (.tail _ (.head _))); have up := brief (middle w₀ wᵢ X t) g hg j hj
    values [pl, H.tok, u] at z
    have gt := abs_line F.ok fine_ok (input w₀ (coded w₀ wᵢ X t · / 8)) (w := fun k => wᵢ "gate" (g :: j :: k)) fun f (_ : f < 2) c _ => F.abs "gate" (axes := [dense, member, two, channel]) (-128) 127 (n := 0) listed inside
    have := neurons_forced hW (h3 _ H.ok) (by values [pl, u, sub_self, dvd_zero]) (gt.trans (by decide))
      (by values [H.token, u]; exact eq_of_small z (hW.small ..) (up.trans (by norm_num))) up (by norm_num) (by values [u]; exact F.times (by omega)) (by values [u]; exact F.short g (by omega))
    values [H.token, u] at this
    exact this
  have p (c) (hc : c < Z.c + 1) := dense_val F (H.update channel (Nat.le_of_lt_succ hc)) row
  simp only [update_self] at p
  have H' := H.update channel (Nat.le_of_lt_succ hc)
  have f := normed_forced F (key := "down") (by simp) fun u => ⟨Rules.At.of_all (h' "down" (by simp) u _ H'.ok) (.head _), val_squared H' fun c hc => by
    have H := H.update channel (Nat.le_of_lt_succ hc)
    have z := (Rules.At.of_all (h' "down" (by simp) u _ H.ok) (.tail _ (.head _))).zero _ (.head _)
    values [String.reduceEq, if_false, (p c hc).1.1, onChannels, H.tok] at z
    exact eq_of_small z (hW.small ..) ((p c hc).1.2.trans (by norm_num)), (abs_squared F.ok fun c m => (p c m).1.2).trans (by norm_num)⟩
  have z := (h5 _ H'.ok).zero _ (.tail _ (.tail _ (.tail _ (.head _))))
  have o : lit wᵢ "o" * (word wᵢ "words/aside" * W ⟨.cell, i, "second_o/sums"⟩ [a, s, r, c]) = lit wᵢ "o" * (word wᵢ "words/aside" * output w₀ wᵢ X "second_o" t c) ∧ |lit wᵢ "o"| ≤ 1 := by
    rcases F.normed "o" (by simp) with u | u; exacts [by simp [u], by rw [(hV c hc).1.1 u.1, u.1]; simp]
  have x : lit wᵢ "experts" * (routedOf B i).val W (update e channel c) = lit wᵢ "experts" * routed w₀ wᵢ (coded w₀ wᵢ X t) c ∧ |lit wᵢ "experts" * routed w₀ wᵢ (coded w₀ wᵢ X t) c| ≤ 2 ^ 87 + 2 ^ 85 := by
    rcases F.kind with u | u; exacts [by simp [u], by simpa only [u, one_mul, update_self] using (hx u.2 _ H').2]
  have k : |ending w₀ wᵢ X t c| ≤ 2 ^ 88 - 2 ^ 81 := (abs_add_le' (abs_add_le' (abs_add_le' (abs_mul_le (F.word "keep" 22) (hV c hc).2.2) (abs_mul_le o.2 (abs_mul_le (F.word "aside" 22) (hV c hc).1.2))) (abs_mul_le f.2 (p c hc).2.2)) x.2).trans (by norm_num)
  values [val_lit, onChannels, f.1, (p c hc).2.1, H'.tok, (hV c hc).2.1, o.1, x.1] at z
  exact ⟨eq_of_small z (hW.small ..) (k.trans (by norm_num)), k⟩
end KL.Broad
