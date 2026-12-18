-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsAttend.lean: q, k, v and attention's output are forced. Later keys have no weight, whatever they hold. -/
import KL.IntsNorm
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W W' : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data}

theorem first_eq {f : ℕ → ℤ} {j} : ∀ {n}, j ≤ n → (∀ k ≤ n, f k ≤ f j) → (∀ k < j, f k < f j) → first f n = j
  | 0, h, _, _ => (Nat.le_zero.1 h).symm
  | n + 1, h, h1, h2 => by
    have le (n) : first f n ≤ n := by induction n <;> simp only [first] <;> (try split_ifs) <;> omega
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [first, first_eq (n := n) (by omega) (fun k m => h1 k (by omega)) h2, if_neg (h1 _ le_rfl).not_gt]
    · rw [first, if_pos (h2 _ (Nat.lt_succ_of_le (le n)))]
theorem largest_eq {f : ℕ → ℤ} {n x} (h : ∀ k ≤ n, f k ≤ x) (h' : ∃ j ≤ n, f j = x) : largest f n = x := by
  have s := Nat.find_spec h'
  rw [largest, first_eq s.1 (fun k m => (h k m).trans_eq s.2.symm) fun k m => ((h k (by omega)).lt_of_ne fun x => Nat.find_min h' m ⟨by omega, x⟩).trans_eq s.2.symm, s.2]
theorem abs_round {x A : ℤ} {n} (h : |x| ≤ 2 ^ n * A) : |round x n| ≤ A + 1 :=
  abs_div_le (two_pow_pos n) (by rw [mul_add, mul_one]; exact abs_add_le' h ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (by omega))))

theorem rounded_small {b w q n} (h : Bits b w) (hq : |q| ≤ 2 ^ 94) (hn : n ≤ 31 ∧ n ≤ w) : |2 ^ n * q - (2 ^ (n - 1) - spell b 0 n)| ≤ 2 ^ 126 := by
  have := h.spell 0 n
  have p := two_pow_le hn.1
  have := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) hq)
  have := two_pow_le (Nat.sub_le n 1)
  have := two_pow_pos (n - 1)
  rw [abs_le]; omega
theorem rounded_forced {c : Cell} {w key n y} (h : Bits (c.bits W e) w) (hq : |W ⟨.cell, i, key⟩ (vals e c.ixs)| ≤ 2 ^ 94) (hn : n ≤ 31 ∧ n ≤ w)
    (z : prime ∣ (rounded i c key n y).val W e) (hy : |y.val W e| ≤ 2 ^ 126) : W ⟨.cell, i, key⟩ (vals e c.ixs) = round (y.val W e) n := by
  values [rounded] at z
  have := abs_le.1 (rounded_small h hq hn)
  rw [abs_le] at hy
  exact round_eq h (sub_eq_zero.1 (zero_of_le z (by omega) (by omega)))
theorem rounded_one {c : Cell} {w key n y k} (h : Bits (c.bits W e) w) (hq : |W ⟨.cell, i, key⟩ (vals e c.ixs)| ≤ 2 ^ 94) (h' : Bits (c.bits W' e) w)
    (hq' : |W' ⟨.cell, i, key⟩ (vals e c.ixs)| ≤ 2 ^ 94) (hn : n ≤ 31 ∧ n ≤ w) (z : prime ∣ (rounded i c key n y).val W e) (z' : prime ∣ (rounded i c key n y).val W' e)
    (hy : y.val W' e = y.val W e) (hk : k < n) : c.bits W' e k = c.bits W e k := by
  values [rounded, hy] at z z'
  have := abs_le.1 (rounded_small h hq hn)
  have := abs_le.1 (rounded_small h' hq' hn)
  have := zero_of_le (z.sub z') (by omega) (by omega)
  exact h.inj h' (split_inj (q := W ⟨.cell, i, key⟩ (vals e c.ixs)) (q' := W' ⟨.cell, i, key⟩ (vals e c.ixs)) (by linarith) (h.spell 0 n) (h'.spell 0 n)).1 (by omega) (by omega)
theorem queries_forced {Q n y} (h : (queries B i Q n y).own.At W e) (hn : n ≤ 31) (hy : |y.val W e| ≤ 2 ^ 126) : W ⟨.cell, i, "q"⟩ (vals e (tok B Q)) = round (y.val W e) n :=
  rounded_forced (tab_at h).1 (whole_at h (.head _)) ⟨hn, le_rfl⟩ (h.zero _ (.head _)) hy
theorem queries_one {Q n y Format} (hn : n ≤ 31) (hy : ∀ x ∈ y.names, x ∉ (queries B i Q n y).cell.table :: (queries B i Q n y).inner) : (queries B i Q n y).One D Format :=
  fun _ _ e _ _ _ _ same h h' _ hk => rounded_one (tab_at h).1 (whole_at h (.head _)) (tab_at h').1 (whole_at h' (.head _)) ⟨hn, le_rfl⟩ (h.zero _ (.head _)) (h'.zero _ (.head _))
    (y.val_congr e fun x m => same x (hy x m)) hk
theorem keys_laid {K n y v} (h : (keys B i K n y v).own.At W e) {b} (hb : b = planes W ⟨.cell, i, "keys"⟩ (vals e (tok B K))) : Bits b (n + 29) ∧ ∃ Z, prime ∣ v.val W e - Z ∧ |Z| ≤ 2 ^ 30 ∧
    spell b (n + 8) 15 = clamp (round Z 8 + 2 ^ 14) 9 6 ∧ Z + 128 = spell b n 8 + 256 * (spell b (n + 8) 15 + 512 * signed b (n + 23) 5 - 2 ^ 14) := by
  obtain ⟨r, z⟩ := tab_at h
  have T := clamp_top r (zero_cons.1 (zero_cons.1 z).2).2
  values [← hb] at r z T
  have := r.spell n 8
  have := r.spell (n + 8) 15
  have := abs_le.1 (abs_signed r (first := n + 23) (n := 5))
  have c : spell b (n + 8) 15 = _ + 2 ^ 9 * spell b (n + 17) 6 := spell_add 9 6
  refine ⟨r, _ - 128, by convert z.2.1 using 1; rw [← sub_add, sub_add_eq_add_sub], by rw [abs_le]; omega, ?_, sub_add_cancel ..⟩
  rw [clamp_eq (r.spell (n + 8) 9) T (by simp only [round]; omega), c]
theorem keys_forced {K n y v} (h : (keys B i K n y v).own.At W e) (hn : n ≤ 31) (hy : |y.val W e| ≤ 2 ^ 126) (hv : |v.val W e| ≤ 2 ^ 126) :
    W ⟨.cell, i, "k"⟩ (vals e (tok B K)) = round (y.val W e) n ∧ spell (planes W ⟨.cell, i, "keys"⟩ (vals e (tok B K))) (n + 8) 15 = clamp (round (v.val W e) 8 + 2 ^ 14) 9 6 := by
  obtain ⟨-, Z, z, z', c, -⟩ := keys_laid h rfl
  rw [abs_le] at hv z'
  rw [sub_eq_zero.1 (zero_of_le z (by omega) (by omega))]
  exact ⟨rounded_forced (tab_at h).1 (whole_at h (.head _)) (by omega) (h.zero _ (.head _)) hy, c⟩
theorem keys_one {K n y v Format} (hn : n ≤ 31) (hy : ∀ x ∈ y.names ++ v.names, x ∉ (keys B i K n y v).cell.table :: (keys B i K n y v).inner) : (keys B i K n y v).One D Format := by
  intro W W' e _ _ _ _ same h h' k hk
  by_cases c : k < n
  · exact rounded_one (tab_at h).1 (whole_at h (.head _)) (tab_at h').1 (whole_at h' (.head _)) (by omega) (h.zero _ (.head _)) (h'.zero _ (.head _))
      (y.val_congr e fun x m => same x (hy x (by simp [m]))) c
  obtain ⟨r, Z, z, z1, z2, z3⟩ := keys_laid h rfl
  obtain ⟨r', Y, y, y1, y2, y3⟩ := keys_laid h' rfl
  rw [v.val_congr e fun x m => same x (hy x (by simp [m]))] at y
  rw [abs_le] at z1 y1
  obtain rfl : Y = Z := by have := zero_of_le (z.sub y) (by omega) (by omega); omega
  values [keys, tab] at hk ⊢
  have := r.spell n 8
  have := r'.spell n 8
  by_cases k < n + 8
  · exact r.inj r' (first := n) (n := 8) (by omega) (by omega) (by omega)
  by_cases k < n + 23
  · exact r.inj r' (y2.trans z2.symm) (by omega) (by omega)
  · exact signed_inj r r' (first := n + 23) (n := 5) (by omega) (by omega) (by omega)

theorem Curve.gate_eq {c : Curve} (ok : c.ok) (x : ℤ) {k} (hk : k < c.gates.length) :
    c.gate x c.gates.length k = (c.gates.getD k default).val (c.plane x (c.gate x c.gates.length)) / 2 := by
  have stable (j n) (h : j < n) : c.gate x n j = c.gate x (j + 1) j := by
    induction h with
    | refl => rfl
    | step h ih => rw [Curve.gate, update_of_ne (Nat.ne_of_lt h), ih]
  rw [stable k _ hk, Curve.gate, update_self, Form.congr (of_decide_eq_true ok k hk).1]
  intro q m; cases q <;> try rfl
  simp only [Plane.under, decide_eq_true_eq] at m
  exact (stable _ _ m).trans (stable _ _ (m.trans hk)).symm
theorem coarse_far {x : ℤ} (h : 0 < (x + -1) / 2 ^ 22) : exp.value coarse x = 0 := by
  have g (k) (m : k < 19) := Curve.gate_eq exp_ok (x + -1) m
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5; have g6 := g 6
  have := bit_bits (x + -1) 22 21; have := bit_bits (x + -1) 22 20; have := bit_bits (x + -1) 22 19
  show coarse.val (exp.plane (x + -1) (exp.gate (x + -1) exp.gates.length)) = 0
  generalize exp.gate (x + -1) exp.gates.length = G at *
  simp only [exp, coarse, Form.val, Curve.plane, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, h.not_gt, if_true, if_false] at g0 g1 g2 g3 g4 g5 g6 ⊢
  omega
variable [Fold]
theorem top_bits (i) : topBits i = 35 ∨ topBits i = 32 := by unfold topBits; split_ifs <;> simp
theorem exp_last (i) : (expAt i).last = topBits i + 22 := by have := top_bits i; show 0 + 22 + 2 + (topBits i - 21) + 0 + 19 = _; omega
theorem exp_far (i) : (expAt i).far ≤ 14 ∧ (expAt i).under ≤ 14 := by have := top_bits i; simp only [expAt]; omega
theorem abs_gap {c : Cell} (h : Bits (c.bits W e) (topBits i + 22)) : |((expAt i).argument c).val W e + -1| ≤ 2 ^ 22 + 2 ^ 22 * 2 ^ 14 :=
  Placed.abs_argument h (exp_last i).le (exp_far i)
variable {H C K : List Var} {score : Ex} [Reach]
open Reach (more)
theorem later_names : ∀ n ∈ (later B).names, n.kind = .data := by unfold later ahead; split_ifs <;> simp [foreign, triangle, datum, Batch.reads]
theorem position_names {u} {f : Var → Ex} {n} (h : n ∈ (byPosition B u f).names) : n.kind = .data ∨ ∃ v, n ∈ (f v).names := by
  unfold byPosition at h; split_ifs at h
  exacts [(List.mem_cons.1 h).imp (fun q : n = _ => q ▸ rfl) (⟨_, ·⟩), .inr ⟨_, h⟩]
theorem scores_one {Format} (hs : ∀ n ∈ score.names, n.key ≠ "scores") : (scoreTable B i H score).One D Format := by
  intro W W' e _ _ _ _ same0 h h' k hk
  have same (n : Nm) (m : n.key ≠ "scores") : W' n = W n := same0 _ (by cases n; simp_all [scoreTable, tab, cell])
  have same' : planes W' ⟨.cell, i, "heads"⟩ = planes W ⟨.cell, i, "heads"⟩ := by unfold planes; rw [same _ (by simp)]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have := abs_le.1 (abs_gap r)
  have := abs_le.1 (abs_gap r')
  have := exp_far i
  have lt : (later B).val W' e = (later B).val W e := Ex.val_congr _ e fun n m => same0 n (by have := later_names n m; cases n; simp_all [scoreTable, tab, cell])
  values [Ex.val_sum, heads, lt, inRow, datum, Ex.val_leaf, same', same ⟨.data, 0, "tile_row"⟩ (by simp),
    score.val_congr e fun n m => same n (hs n m)] at z z'
  have := zero_of_le (z.2.1.sub z'.2.1) (by omega) (by omega)
  exact Placed.one exp_ok r r' (exp_last i).le (by omega) z.2.2.2 z'.2.2.2 (by omega) (Nat.zero_le _) (exp_last i ▸ hk)
theorem output_one {Format} : (outputRest B i H C).One D Format := by
  intro W W' e _ _ _ _ same0 h h' k hk
  have same (n : Nm) (m : n.key ≠ "o/rest") : W' n = W n := same0 _ (by cases n; simp_all [outputRest, tab, cell])
  have same' : planes W' ⟨.cell, i, "heads"⟩ = planes W ⟨.cell, i, "heads"⟩ := by unfold planes; rw [same _ (by simp)]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  values [outputRest, tab, heads, same', same ⟨.cell, i, "mix"⟩ (by simp), same ⟨.cell, i, "o/value"⟩ (by simp)] at r r' z z' hk ⊢
  have := r.spell 0 (40 + more)
  have := r'.spell 0 (40 + more)
  have := two_pow_le (show 40 + more ≤ 43 by have := Reach.is; omega)
  have := zero_of_le (z.sub z') (by omega) (by omega)
  exact r.inj r' (first := 0) (n := 40 + more) (by omega) (by omega) (by omega)

omit [Reach] [Fold] in
theorem map_update {l : List Var} {v k} (h : ∀ u ∈ l, u.name ≠ v.name) : l.map (update e v k) = l.map e := List.map_congr_left fun u m => update_other (h u m)
/-- The place of the key j of the span k, for the same query. -/
def atKey (B : Batch) (e : Env) (k j : ℕ) : Env := update (update e (Axis.tile B) (tileAt (e B.span) k)) Axis.key j
omit [Fold] in
theorem Here.span (hB : B.tiled) (h : Here B a s t e) : e B.span < B.spans ∧ e pos < 32 ∧ 32 * e B.span + e pos = t ∧ B.spans ≤ max 64 Reach.spans := by
  have := h.ok B.span; have := h.ok pos; have := h.row; have := hB.sizes
  simp only [Nemotron.row, span_top, pos_top] at *; omega
/-- The spans of keys that a span has tiles for. -/
abbrev Near (s k : ℕ) : Prop := least s ≤ k ∧ k ≤ Fold.most s
variable [Folds B]
theorem Here.atKey (hB : B.tiled) (h : Here B a s t e) {k j} (hk : Near (e B.span) k) (hj : j < 32) : Here B a s t (atKey B e k j) :=
  (h.update _ (tile_to hB (h.span hB).1 hk.2 hk.1).2.2).update _ (by simp; omega)
omit [Fold] [Folds B] in
theorem Here.start (hB : B.tiled) (h : Here B a s t e) {L} (hL : B.admits L) {o} (st : B.start L a s t = o) : 32 * least (e B.span) ≤ o ∧ t - o < 32 * B.longest ∧ B.longest ≤ Reach.spans ∧ o % 32 = 0 := by
  have := h.span hB; have p := hL.reach (a := a) (s := s) (t := t) hB (by omega)
  rw [show t / 32 = e B.span by omega, st] at p
  exact ⟨p.1, p.2.1, p.2.2, st ▸ Nat.mul_mod_right ..⟩
/-- A sum over the keys that the triangle lets a row see. -/
theorem sum_seen (hB : B.tiled) (hW : Based (tileData B) W) (h : Here B a s t e) {o τ} (ht : t = o + τ) (ho : 32 * least (e B.span) ≤ o) {x : Ex} {f : ℕ → ℤ}
    (hx : ∀ k, Near (e B.span) k → ∀ j < 32, x.val W (update (atKey B e k j) (Axis.keyspan B) k) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) :
    ((triangle B * x).sums [Axis.tile B, Axis.keyspan B, Axis.key]).val W e = ∑ r ∈ range (τ + 1), f r := by
  obtain ⟨h1, h2, h3, h4⟩ := h.span hB
  have c := key_count hB
  rw [← keys_seen h2 h3 ht ho _ f fun k m m' => hx k ⟨m', m⟩]
  refine ((h.sum _ rfl fun l m h => ?_).trans (sum_line hB h1 fun l => ∑ j ∈ range 32, x.val W (update (update (update e (Axis.tile B) l) Axis.key j) (Axis.keyspan B) (tileColumn l)))).trans
    (sum_congr rfl fun k m => if_ctx_congr .rfl (fun q => by simp only [atKey, (tile_to hB h1 (by simpa [Nat.lt_succ_iff] using m) q).2.1]) fun _ => rfl)
  have := tile_from hB (Nat.le_of_lt_succ m)
  refine (h.sum _ c (f := fun k => if e B.span = tileRow l ∧ k = tileColumn l then ∑ j ∈ range 32, x.val W (update (update (update e (Axis.tile B) l) Axis.key j) (Axis.keyspan B) k) else 0)
    fun k _ h => ?_).trans (by split_ifs with q <;> simp [q]; omega)
  refine (h.sum _ rfl (f := fun j => if e B.span = tileRow l ∧ k = tileColumn l then x.val W (update (update (update e (Axis.tile B) l) Axis.key j) (Axis.keyspan B) k) else 0)
    fun j _ h => ?_).trans (by split_ifs <;> simp)
  rw [List.foldr_nil, Ex.val_mul, val_triangle hW h.ok, update_comm (a := Axis.keyspan B) (by simp [Axis.keyspan, Axis.key])]
  simp
theorem sum_in_row (hB : B.tiled) (hW : Based (tileData B) W) (h : Here B a s t e) {o τ} (ht : t = o + τ) (ho : 32 * least (e B.span) ≤ o) {x : Ex} {f : ℕ → ℤ}
    (hx : ∀ k, Near (e B.span) k → ∀ j < 32, x.val W (atKey B e k j) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) :
    ((inRow B * x).sums [Axis.tile B, Axis.key]).val W e = ∑ r ∈ range (τ + 1), f r := by
  obtain ⟨h1, h2, h3, -⟩ := h.span hB
  rw [← keys_seen h2 h3 ht ho _ f fun k m m' => hx k ⟨m', m⟩]
  refine (h.sum _ rfl fun l _ h => ?_).trans (sum_line hB h1 fun l => ∑ j ∈ range 32, x.val W (update (update e (Axis.tile B) l) Axis.key j))
  refine (h.sum _ rfl (f := fun j => if e B.span = tileRow l then x.val W (update (update e (Axis.tile B) l) Axis.key j) else 0) fun j _ h => ?_).trans (by split_ifs <;> simp)
  rw [List.foldr_nil, Ex.val_mul, val_inRow hW h.ok]; simp
set_option maxHeartbeats 800000 in
theorem attention_forced (hB : B.tiled) (hW : Based (tileData B) W) {L} (hL : Lays B L W) {o τ} (h : (attention B i H C K score).Hold W) (he : Here B a s t e) (ht : t = o + τ) (st : B.start L a s t = o) (hv : ∀ v ∈ H ++ K, 5 < v.name ∧ v.name ≠ 19)
    {S V : ℕ → ℤ} (hS : ∀ k, Near (e B.span) k → ∀ j < 32, o ≤ 32 * k + j ∧ 32 * k + j ≤ t → score.val W (atKey B e k j) = S (32 * k + j - o)) (hS' : ∀ r ≤ τ, |S r| ≤ 2 ^ 126)
    (hV : ∀ r ≤ τ, W ⟨.cell, i, "v"⟩ (a :: s :: (o + r) :: K.map e) = V r ∧ |V r| ≤ 2 ^ 14) (hσ : |W.weights i "words/o" (H.map e)| ≤ 2 ^ 44) :
    W ⟨.cell, i, "o/value"⟩ (a :: s :: t :: (H.map e ++ C.map e)) + 128 = attend (W.weights i "words/o" (H.map e)) S V τ ∧ |attend (W.weights i "words/o" (H.map e)) S V τ| ≤ 2 ^ 15 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.span hB
  have n := top_bits i
  have sp := he.start hB hL.admits st
  have far := Reach.is
  have ties : tieBits B ≤ 13 := Nat.size_le.2 (by omega)
  have up {l : List Var} (m : l ⊆ H ++ K) (e : Env) (v : Var) (k) (q : v.name ≤ 5 ∨ v.name = 19) : l.map (update e v k) = l.map e := map_update fun u x => by have := hv u (m x); omega
  have uH := up (List.subset_append_left ..)
  have uK := up (List.subset_append_right ..)
  have h0 := (h e he.ok).of_all (.tail _ (.tail _ (.head _)))
  have w := h0.bitsOf (.head _)
  values [heads, he.tok] at w
  have tp := w.spell 0 (topBits i)
  generalize hT : spell _ 0 (topBits i) = T at tp
  have entry (k) (hk : Near (e B.span) k) (j) (hj : j < 32) : let l := vals (atKey B e k j) (tiled B H); let gap := T - (2 ^ (topBits i - 1) - 256) - S (32 * k + j - o)
      W ⟨.cell, i, "P"⟩ l = (if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then power gap else 0) ∧ W ⟨.cell, i, "at_top"⟩ l = (if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then if gap = 0 then 1 else 0 else 0) ∧
      (o ≤ 32 * k + j ∧ 32 * k + j ≤ t → 0 ≤ gap ∧ |power gap| ≤ 2 ^ 26) := by
    have he' := he.atKey hB hk hj
    have tl := tile_to hB h1 hk.2 hk.1
    obtain ⟨r, z⟩ := tab_at ((h _ he'.ok).of_all (.head _))
    have y : Zero _ W _ := ((h _ he'.ok).of_all (.tail _ (.tail _ (.head _)))).zero
    have top (x : ℤ) (c : ℤ) : (Ex.sum B.span (inRow B * ((heads B i H).number 0 (topBits i) - .num x - .num c))).val W (atKey B e k j) = T - x - c := by
      rw [Ex.val_sum, sum_eq_single (e B.span) (fun l m q => by rw [Ex.val_mul, val_inRow hW (he'.ok.update (Nat.lt_succ_iff.1 (mem_range.1 m)))]; simp [atKey, tl.1, q]) (by simp; omega),
        show e B.span = atKey B e k j B.span by simp [atKey], update_eq_self]
      values [val_inRow hW he'.ok, heads, he'.tok]
      simp [atKey, tl.1, uH, hT]
    have lt : (later B).val W (atKey B e k j) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then 0 else 1 := by
      rw [val_unseen hB hL he'.ok hW, he'.card, he'.slot]; simp [atKey, tl.1, tl.2.1]
      rw [Batch.start, show t / 32 = e B.span by omega] at st; split_ifs <;> omega
    have := exp_far i
    have zr := (zero_cons.1 (zero_cons.1 (zero_cons.1 z).2).2).2
    have g := abs_le.1 (abs_gap r)
    have c := Placed.value exp_ok r (exp_last i).le (by omega) zr (f := coarse) (by show coarse.reads 22 19 = true; decide)
    have f := Placed.value exp_ok r (exp_last i).le (by omega) zr (f := fine) (by show fine.reads 22 19 = true; decide)
    have c' := (Placed.abs_form r (exp_last i).le (f := coarse) (n := 19) (by show coarse.reads 22 19 = true; decide) le_rfl).trans (show _ ≤ 2 ^ 15 by decide)
    have f' := (Placed.abs_form r (exp_last i).le (f := fine) (n := 19) (by show fine.reads 22 19 = true; decide) le_rfl).trans (show _ ≤ 2 ^ 11 by decide)
    obtain ⟨ov, -, pl⟩ := Placed.lays exp_ok r (exp_last i).le (by omega) zr rfl
    have ab : (cell i "scores" (tiled B H)).bits W _ 22 = if 0 < (_ + -1) / 2 ^ 22 then 1 else 0 := pl .above rfl
    have be : (cell i "scores" (tiled B H)).bits W _ 23 = if (_ + -1) / 2 ^ 22 < 0 then 1 else 0 := pl .below rfl
    have ov : ((cell i "scores" (tiled B H)).number 24 (topBits i - 21)).val W _ = max ((_ + -1) / 2 ^ 22 - 1) 0 := ov
    have ar : ((expAt i).argument (cell i "scores" (tiled B H))).val W (atKey B e k j) = (Cell.number _ 0 22 + pow2 22 * (Cell.plane _ 22 + Cell.number _ 24 (topBits i - 21) - Cell.plane _ 23 - 0) - .num (-1)).val W _ := rfl
    rw [c] at c'; rw [f] at f'
    values [top, lt] at z y r c f ab be ov ar
    rw [c, f] at y
    generalize ((expAt i).argument (cell i "scores" (tiled B H))).val W (atKey B e k j) = x at *
    have lo := r.spell 0 22
    have := never (A := 1) (B := 2 ^ 22) z.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have P' := abs_mul_le c' f'
    have P := y.2.2.2.1
    rw [eq_of_small y.1 (hW.small ..) (c'.trans (by norm_num)), eq_of_small y.2.1 (hW.small ..) (f'.trans (by norm_num))] at P
    have P := eq_of_small P (hW.small ..) (P'.trans (by norm_num))
    have tp := eq_of_small y.2.2.1 (hW.small ..) (by rw [abs_le]; omega)
    by_cases q : o ≤ 32 * k + j ∧ 32 * k + j ≤ t
    · have := abs_le.1 (hS' (32 * k + j - o) (by omega))
      have z := z.2.1
      simp only [q, and_self, if_true, zero_mul, hS k hk j hj q] at z ⊢
      have := two_pow_le (n := topBits i) (m := 35) (by omega)
      have := two_pow_le (Nat.sub_le (topBits i) 1)
      have := two_pow_pos (topBits i - 1)
      have := zero_of_le z (by omega) (by omega)
      rw [show T - _ - S _ = x by omega]
      exact ⟨P, by omega, fun _ => ⟨by omega, P'⟩⟩
    · have z := z.2.2.1
      simp only [q, if_false] at z ⊢
      have := r (topBits i + 2) (by omega)
      have := zero_of_le z (by omega) (by omega)
      have : 0 < (x + -1) / 2 ^ 22 := by
        by_contra
        have := r.zero (first := 24) (n := topBits i - 21) (k := topBits i - 22) (by omega) (by omega)
        rw [show 24 + (topBits i - 22) = topBits i + 2 by omega] at this; omega
      exact ⟨by rw [P]; exact mul_eq_zero_of_left (coarse_far this) _, by omega, by simp⟩
  generalize T - (2 ^ (topBits i - 1) - 256) = T at entry
  have row (r) (m : r ≤ τ) : 0 ≤ T - S r ∧ |power (T - S r)| ≤ 2 ^ 26 := by
    have := (entry ((o + r) / 32) (by have := Fold.le_most (e B.span); omega) ((o + r) % 32) (by omega)).2.2
    rw [Nat.div_add_mod, Nat.add_sub_cancel_left] at this; exact this (by omega)
  have tl (k j) : vals (update (atKey B e k j) (Axis.keyspan B) k) (tiled B H) = vals (atKey B e k j) (tiled B H) := by simp [tiled, uH]
  have s1 := sum_seen hB hW he ht sp.1 (x := held i "P" (tiled B H)) (f := fun r => power (T - S r)) fun k m j m' => by rw [val_held, tl]; exact (entry k m j m').1
  have s2 := sum_seen hB hW he ht sp.1 (x := held i "P" (tiled B H) * held i "v" (earlier B K)) (f := fun r => power (T - S r) * V r) fun k m j m' => by
    rw [Ex.val_mul, val_held, tl, (entry k m j m').1]
    split_ifs with q
    · rw [← (hV _ (by omega)).1]; simp [atKey, uK, he.card, he.slot, q.1]
    · simp
  have s2 : ((triangle B * held i "P" (tiled B H) * held i "v" (earlier B K)).sums [Axis.tile B, Axis.keyspan B, Axis.key]).val W e = _ := .trans (by simp [mul_assoc]) s2
  have s3 := sum_in_row hB hW he ht sp.1 (x := held i "at_top" (tiled B H)) (f := fun r => if T - S r = 0 then 1 else 0) fun k m j m' => (entry k m j m').2.1
  have y : Zero _ W _ := h0.zero
  have o := h0.bitsOf (.tail _ (.head _))
  obtain ⟨r, z⟩ := tab_at ((h e he.ok).of_all (.tail _ (.head _)))
  values [s1, s2, s3, heads, he.tok] at y o r z
  obtain ⟨-, -, -, -, y1, y2, y3, y4, y5⟩ := y
  have b3 := abs_le.1 (abs_sum_le (n := τ + 1) (A := 1) (f := fun r => if T - S r = 0 then 1 else 0) fun _ _ => by split_ifs <;> simp)
  have b1 := abs_le.1 (abs_sum_le (n := τ + 1) fun r m => (row r (by omega)).2)
  have b2 := (abs_sum_le (n := τ + 1) fun r m => abs_mul_le (row r (by omega)).2 (hV r (by omega)).2).trans (show _ ≤ 2 ^ 53 by omega)
  have := w.spell (topBits i) (tieBits B)
  have := two_pow_le ties
  have := zero_of_le y1 (by omega) (by omega)
  obtain ⟨j, hj, hj'⟩ := exists_of_sum_ne (n := τ + 1) (f := fun r => if T - S r = 0 then 1 else 0) (by omega)
  have top : largest S τ = T := largest_eq (fun k m => by have := row k m; omega) ⟨j, by omega, by omega⟩
  have m := w.spell (topBits i + tieBits B) (19 + more)
  have := w.spell (topBits i + tieBits B + (19 + more)) (34 + more)
  have := w.spell (topBits i + tieBits B + (19 + more) + (34 + more)) (34 + more)
  have := two_pow_le (show 19 + more ≤ 22 by omega); have := two_pow_le (show 34 + more ≤ 37 by omega)
  have y2 := zero_of_le y2 (by omega) (by omega)
  rw [← sub_eq_zero.1 y2] at y3
  rw [eq_of_small y4 (hW.small ..) (b2.trans (by norm_num))] at z
  have := o.spell 0 16
  have := eq_of_small y5 (hW.small ..) (by rw [abs_le]; omega)
  simp only [attend, top]
  generalize spell _ (topBits i + tieBits B) (19 + more) = M at *
  generalize ∑ r ∈ range (τ + 1), power (T - S r) = total at *
  have := abs_le.1 (abs_mul_le (x := 2 * M - 1) (y := 2 * total) (A := 2 ^ 23) (B := 2 ^ 40) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  rw [abs_le] at hσ
  have y3 := zero_of_le y3 (by omega) (by omega)
  rw [(floor_eq (q := M) (r := spell _ (topBits i + tieBits B + (19 + more)) (34 + more)) (by linarith) (by omega) (by omega)).1]
  have := abs_le.1 (abs_mul_le (x := M) (A := 2 ^ 22) (by rw [abs_le]; omega) b2)
  have q := r.spell 0 (40 + more)
  rcases far with ⟨-, -, p⟩ | ⟨-, -, p⟩ <;> rw [p] at z q ⊢ <;> have := zero_of_le z (by omega) (by omega) <;> simp only [round, abs_le] <;> omega
end KL.Ints
