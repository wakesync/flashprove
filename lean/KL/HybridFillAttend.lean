-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridFillAttend.lean: attention's tables can always be filled. After SuperFillAttend. -/
import KL.HybridSizes
import KL.HybridAttend
import KL.SuperFillAttend
namespace KL.Super.Hybrid.AttentionRules
open Super.AttentionRules (atTop scores_lay cellKeys gapFields scores_of)
open Finset Function Spec Super.Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries attentionWeights val_times
open Nemotron.Axis
open Super.Attention (falling)
open Hybrid.Attention (best score)
variable [Shape] {w : Layer} {A : ℤ} {B : Batch} {i : ℕ} {S : Source} {W : World} {e : Env} {u : Cell} {a : Ex}
/-- What an entry of the scores lays, for the row t of a request that starts at o, and the key j. -/
def laidGap (w : Layer) (X : ℕ → Row) (o t g h j : ℕ) : ℤ := (if o ≤ j ∧ j ≤ t then best w (fun r => X (o + r)) (t - o) g h else 2 ^ 31 + 15 * 2 ^ 17 + 1 - 2 ^ 30) - score w X t g h j
theorem fill [Reach] [Fold] [Folds B] (hB : Seated B) (L : Starts) (F : Kept attentionWeights w) (X : ℕ → ℕ → ℕ → Row) (short : ∀ a s t, Short (X a s t)) : Fills (KeyedAt i cellKeys) fun W =>
    Based (tileData B) W → Lays B L W → W.weights i = w → (∀ e, Ok e → Carries S B W (e B.card) (e B.slot) (32 * B.spans) (X (e B.card) (e B.slot))) → (rules B i S).Hold W := by
  let Y (a s t r) := X a s (B.start L a s t + r)
  let τ (a s t) := t - B.start L a s t
  let G (a s u g p h j) := laidGap w (X a s) (B.start L a s (32 * tileRow u + p)) (32 * tileRow u + p) g h (32 * tileColumn u + j)
  let N (a s t g h) := ∑ j ∈ range (τ a s t + 1), Attention.weight w (Y a s t) (τ a s t) g h j
  let M (a s t g h c) := ∑ j ∈ range (τ a s t + 1), Attention.weight w (Y a s t) (τ a s t) g h j * Attention.value w (Y a s t) j g c
  let T0 (a s t g h j) : ℤ := if best w (Y a s t) (τ a s t) g h - score w (Y a s t) (τ a s t) g h j = 0 then 1 else 0
  have sc (a s t g h j) (m : B.start L a s t ≤ j) : score w (X a s) t g h j = score w (Y a s t) (τ a s t) g h (j - B.start L a s t) := by
    simp only [score, Attention.query, Attention.key, Y, τ, Nat.add_sub_cancel' m, Nat.add_sub_cancel' start_le]
  refine (fills_all [("attention/project/queries", fun | [a, s, t, h, g, c] => clamping 9 11 4 (onStream (X a s t) (w "q") [h, g, c]) [] | _ => []),
    ("attention/project/keys", fun | [a, s, t, g, c] => clamping 18 12 10 (line width (X a s t).x (w "k") [g, c]) (clamping 18 14 8 (line width (X a s t).x (w "v") [g, c]) []) | _ => []),
    ("attention/average/table", fun | [a, s, t, h, g, c] => [(56, 2 ^ 41 / N a s t g h * M a s t g h c + (2 ^ 55 + 2 ^ 41 / 2))] | _ => []),
    ("attention/attend/words", fun | [a, s, t, h, g] => (31, best w (Y a s t) (τ a s t) g h + 2 ^ 30 - 1) :: (10 + more B, ∑ j ∈ range (τ a s t + 1), T0 a s t g h j - 1) :: divided 20 (32 + more B) (2 ^ 41) (N a s t g h) | _ => []),
    ("attention/scores/table", fun | [a, s, u, g, p, h, j] => gapFields (G a s u g p h j) | _ => [])]
    [("attention/project/q", fun | [a, s, t, h, g, c] => Attention.query w (X a s) t g h c | _ => 0), ("attention/project/k", fun | [a, s, t, g, c] => Attention.key w (X a s) t g c | _ => 0),
     ("attention/project/v", fun | [a, s, t, g, c] => Attention.value w (X a s) t g c | _ => 0),
     ("attention/attend/sums", fun | [a, s, t, h, g, c] => M a s t g h c | _ => 0), ("attention/average/o", fun | [a, s, t, h, g, c] => Attention.out w (Y a s t) (τ a s t) g h c | _ => 0),
     ("attention/scores/weights", fun | [a, s, u, g, p, h, j] => falling (G a s u g p h j) | _ => 0)] (by simp)).imp fun W ⟨T, U⟩ based hL hw hx => ?_
  simp only [List.forall_mem_cons] at T U
  obtain ⟨T1, T2, T5, T6, T4, -⟩ := T
  obtain ⟨U1, U2, U3, U6, U7, U5, -⟩ := U
  have cl {cut bits A} (h : 0 < bits ∧ bits ≤ 14 := by omega) : |clamp cut bits A| ≤ 2 ^ 126 := by have := clamp_range (cut := cut) h.1 A; have := two_pow_le h.2; rw [abs_le]; omega
  have pr (a s t g h c) : W (cell i "attention/project/q") [a, s, t, h, g, c] = Attention.query w (X a s) t g h c ∧
      W (cell i "attention/project/k") [a, s, t, g, c] = Attention.key w (X a s) t g c ∧ W (cell i "attention/project/v") [a, s, t, g, c] = Attention.value w (X a s) t g c := ⟨U1 _ cl, U2 _ cl, U3 _ cl⟩
  have rf (a s t g h) : -128 * (2048 * 4095) ≤ best w (Y a s t) (τ a s t) g h ∧ best w (Y a s t) (τ a s t) g h ≤ 2 ^ 30 := by
    obtain ⟨-, j, -, e⟩ := Attention.best_is (w := w) (x := Y a s t) (t := τ a s t) (g := g) (h := h); rw [e]; exact Attention.score_range
  have lo (a s t g h j) : (0 ≤ laidGap w (X a s) (B.start L a s t) t g h j ∧ laidGap w (X a s) (B.start L a s t) t g h j < 1 + 2 ^ 17 * 15 + 2 ^ 31) ∧
      (¬(B.start L a s t ≤ j ∧ j ≤ t) → 1 + 15 * 2 ^ 17 ≤ laidGap w (X a s) (B.start L a s t) t g h j) := by
    have := (Attention.best_is (w := w) (x := Y a s t) (t := τ a s t) (g := g) (h := h)).1 (j - B.start L a s t); have := sc a s t g h j
    have := Attention.score_range (w := w) (x := X a s) (t := t) (g := g) (h := h) (j := j); have := rf a s t g h; simp only [laidGap, τ, Y] at *; omega
  have wd {e} (he : Ok e) := T6 (words B i) e _ rfl (vals_tok _)
  have en (e) := (T4 (scores B i) e _ rfl (vals_each _)).imp_right fun s => scores_of (a := gap B i) (T4 (scores B i) e _ rfl (vals_each _)).1 s (lo ..).1
  have wt {e : Env} : (weight B i).val W e = falling (G (e B.card) (e B.slot) (e (tile B)) (e keyHead) (e pos) (e query) (e key)) := by
    rw [weight, Ex.val_leaf, pairs, vals_each]; exact U5 _ (abs_le.2 ⟨le_trans (by norm_num) Attention.falling_range.1, Attention.falling_range.2.1.trans (by norm_num)⟩)
  have ex {e} (he : Ok e) : (gap B i).val W e = G (e B.card) (e B.slot) (e (tile B)) (e keyHead) (e pos) (e query) (e key) := by
    have t2 := tile_from hB (he (tile B))
    have h := he.update (v := B.span) (i := tileRow (e (tile B))) (by simp; omega)
    have T := at_tile hB based h hL (k := tileColumn (e (tile B))) (by simpa using t2.2.1) (by simpa using t2.2.2.1)
    have r := rf (e B.card) (e B.slot) (32 * tileRow (e (tile B)) + e pos) (e keyHead) (e query); have q := (wd h).2.1
    simp [row] at q
    rw [show (gap B i).val W e = (gap B i).val W (Function.update e B.span (tileRow (e (tile B)))) by unfold gap top later ahead; dsimp only; split_ifs <;> simp [datum, foreign, triangle, inRow, Batch.reads]]
    simp only [gap, top, Ex.val_sub, Ex.val_add, Ex.val_mul _ (Ex.sum ..), (T _ _).1, (T _ 0).2.1, (T 0 0).2.2, Ex.val_num, Cell.val_number]
    rw [sum_congr rfl (g := fun j => _) fun j hj => by simpa [heads] using congrArg₂ (· * ·) (pr (e B.card) (e B.slot) _ _ _ j).1 (pr (e B.card) (e B.slot) _ _ 0 j).2.1]
    simp [q (by omega) (by omega), G, laidGap, score, row, Y, τ]; split_ifs <;> ring
  intro e he
  have sp := span_lt hB he; have hp : e pos < 32 := Nat.lt_succ_of_le (he pos); have hn : In B (e B.card) (e B.slot) (32 * B.spans) e := ⟨he, rfl, rfl, by unfold row; omega⟩
  have hr := hn.row; have mo := hB.bits
  have hτ : row B e = B.start L (e B.card) (e B.slot) (row B e) + τ (e B.card) (e B.slot) (row B e) := (Nat.add_sub_cancel' start_le).symm
  have ti (k) (hk : k ≤ Fold.most (e B.span)) := tile_to hB sp.1 hk
  have l (j) := lo (e B.card) (e B.slot) (row B e) (e keyHead) (e query) j
  have P (k) (hk : k ≤ Fold.most (e B.span)) (j) (hj : j < 32) : (atTop (scores B i)).val W (Function.update (Function.update e (tile B) (tileAt (e B.span) k)) key j) =
      if B.start L (e B.card) (e B.slot) (row B e) ≤ 32 * k + j ∧ 32 * k + j ≤ row B e then T0 (e B.card) (e B.slot) (row B e) (e keyHead) (e query) (32 * k + j - B.start L (e B.card) (e B.slot) (row B e)) else 0 := by
    have := l (32 * k + j); have := sc (e B.card) (e B.slot) (row B e) (e keyHead) (e query) (32 * k + j)
    rw [(en _).2.2.2.2]
    simp [ti k hk, ← row.eq_1]; simp only [T0, laidGap, τ, Y] at *; omega
  have Q (k) (hk : k ≤ Fold.most (e B.span)) (j) (hj : j < 32) : (weight B i).val W (Function.update (Function.update (Function.update e (tile B) (tileAt (e B.span) k)) (keyspan B) k) key j) =
      if B.start L (e B.card) (e B.slot) (row B e) ≤ 32 * k + j ∧ 32 * k + j ≤ row B e then
        Attention.weight w (Y (e B.card) (e B.slot) (row B e)) (τ (e B.card) (e B.slot) (row B e)) (e keyHead) (e query) (32 * k + j - B.start L (e B.card) (e B.slot) (row B e)) else 0 := by
    have z := (en (Function.update (Function.update (Function.update e (tile B) (tileAt (e B.span) k)) (keyspan B) k) key j)).2.2.2.1
    rw [wt]; simp [G, ti k hk, ← row.eq_1] at z ⊢
    split_ifs with h
    exacts [by rw [laidGap, if_pos h, sc _ _ _ _ _ _ h.1]; rfl, z (l _ |>.2 h)]
  have C := hx e he
  have li := Attention.lines F (x := X (e B.card) (e B.slot)) (short _ _ (row B e)) (he keyHead) (he query) (he c); simp only [abs_le] at li
  have mx := Attention.mix_range (w := w) (x := Y (e B.card) (e B.slot) (row B e)) (t := τ (e B.card) (e B.slot) (row B e)) (g := e keyHead) (h := e query) (c := e c)
  have tr := Attention.total_range (w := w) (x := Y (e B.card) (e B.slot) (row B e)) (t := τ (e B.card) (e B.slot) (row B e)) (g := e keyHead) (h := e query)
  obtain ⟨b1, s1⟩ := T1 (queries B i) e _ rfl (vals_tok _)
  obtain ⟨b2, s2⟩ := T2 (keys B i) e _ rfl (vals_tok _)
  obtain ⟨b5, s5, -⟩ := T5 (mixed B i) e _ rfl (vals_tok _)
  obtain ⟨b6, -, s6, s7⟩ := wd he
  rw [show 0 + 31 + (10 + more B) = 41 + more B by omega] at s7
  have v1 : (timesCoded i (S.features B) "q" (each heads) d).val W e = onStream (X (e B.card) (e B.slot) (row B e)) (w "q") [e query, e keyHead, e c] := by
    rw [C.coded hn "q" (each heads) (by simp [heads]), hw, vals_each]; rfl
  have v2 (k) : (times i (S.x B) k (each [keyHead, c]) d).val W e = line width (X (e B.card) (e B.slot) (row B e)).x (w k) [e keyHead, e c] := by rw [C.line hn k (each [keyHead, c]), hw, vals_each]; rfl
  have r1 := (clamp_of b1 s1 v1 (by omega)).1
  obtain ⟨r2, s3⟩ := clamp_of b2 s2 (v2 _) (by omega)
  obtain ⟨r3, s4⟩ := clamp_of (f := 41) b2 s3 (v2 _) (by omega)
  have dv := divide_of (f := 41 + more B) (n := .num (2 ^ 41)) s7 rfl ((in_triangle hB based he (z := triangle B * weight B i) _ fun _ => rfl).trans (keys_from hp rfl hτ _ _ Q)) (by norm_num)
    (lt_of_lt_of_le (by norm_num) tr.1) (tr.2.trans (by omega)) (by simp only [N]; omega)
  have m : (stored B i "attention/attend/sums" heads).val W e = M (e B.card) (e B.slot) (row B e) (e keyHead) (e query) (e c) := (val_stored ..).trans (U6 _ (mx.1.trans (by omega)))
  have a5 : ((words B i).number (41 + more B) 20 * stored B i "attention/attend/sums" heads).val W e = 2 ^ 41 / N (e B.card) (e B.slot) (row B e) (e keyHead) (e query) * M (e B.card) (e B.slot) (row B e) (e keyHead) (e query) (e c) := by
    rw [Ex.val_mul, Cell.val_number, dv.2, m]
  have r5 : (roundRule (mixed B i) 0 55 41 ((words B i).number (41 + more B) 20 * stored B i "attention/attend/sums" heads)).val W e = 0 := by
    have : spell _ 0 56 = _ + _ := s5 (by simp only [N, M] at *; omega) (by simp only [N, M] at *; omega)
    simp only [roundRule, Ex.val_sub, Ex.val_add, Ex.val_num, Cell.val_number, a5, this]; omega
  have p := pr (e B.card) (e B.slot) (row B e) (e keyHead) (e query) (e c)
  refine .all ?_
  simp only [tabs, List.map, List.forall_mem_cons]
  refine ⟨laid_of b6 (fun _ => by rw [show 125 + 3 * more B = 41 + more B + 20 + (32 + more B) + (32 + more B) by omega]; exact s7.2.2.2 _) (List.forall_mem_append.2 ⟨?_, dv.1⟩), laid_of b1 nofun r1, laid_of b2 (fun _ => s4 2) (List.forall_mem_append.2 ⟨r2, r3⟩), laid_of b5 nofun (List.forall_mem_singleton.2 r5),
    laid_of (en e).1 nofun ((en e).2.1 (ex he)), nofun⟩
  simp only [List.forall_mem_cons, Ex.val_sub, sub_eq_zero, m, Cell.val_number, (clamp_forces (b1 26) (dvd_of r1) (by rw [v1, abs_le]; omega)).1, (clamp_forces (b2 84) (dvd_of r2) (by rw [v2, abs_le]; omega)).1,
    (clamp_forces (b2 84) (dvd_of r3) (by rw [v2, abs_le]; omega)).1, v1, v2, round_forces (b5 56) (r5 ▸ dvd_zero _) (by rw [a5, abs_le]; simp only [N, M] at *; omega), a5, val_stored]
  refine ⟨p.1, p.2.1, p.2.2, ?_, ?_, U7 _ (Attention.out_le.trans (by norm_num)), wt.trans (en e).2.2.1.symm, nofun⟩
  · obtain ⟨-, j, hj, q⟩ := Attention.best_is (w := w) (x := Y (e B.card) (e B.slot) (row B e)) (t := τ (e B.card) (e B.slot) (row B e)) (g := e keyHead) (h := e query)
    have k : Bits (T0 (e B.card) (e B.slot) (row B e) (e keyHead) (e query)) (τ (e B.card) (e B.slot) (row B e) + 1) := fun _ _ => by simp only [T0]; omega
    have := single_le_sum (fun j hj => (k.le (mem_range.1 hj)).1) (mem_range.2 hj); have := k.sum.2
    have : T0 (e B.card) (e B.slot) (row B e) (e keyHead) (e query) j = 1 := by simp only [T0]; omega
    rw [in_row hB based he, keys_from hp rfl hτ _ _ P]; exact s6 (by omega) (by dsimp only; omega)
  · rw [in_triangle hB based he _ fun _ => mul_assoc ..]
    refine (keys_from hp rfl hτ _ _ fun k hk j hj => ?_).symm
    rw [Q k hk j hj, ← row]; split_ifs with q
    exacts [by simp [(pr (e B.card) (e B.slot) _ (e keyHead) 0 (e c)).2.2, Attention.value, Y, q.1], zero_mul _]
end KL.Super.Hybrid.AttentionRules
