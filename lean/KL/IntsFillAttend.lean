-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsFillAttend.lean: the tables of q, k, v and attention can be filled. -/
import KL.IntsFillNorm
import KL.NemScores
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W : World} {e : Env} {B : Batch} {i : ℕ} {l : List ℕ}

theorem first_is (f : ℕ → ℤ) (n) : first f n ≤ n ∧ (∀ k ≤ n, f k ≤ largest f n) ∧ ∀ k < first f n, f k < largest f n := by
  induction n with
  | zero => simp [first, largest]
  | succ n ih =>
    simp only [largest, first] at ih ⊢
    split_ifs <;> refine ⟨by omega, fun k m => ?_, fun k m => by have := ih.2.1 k; have := ih.2.2 k; omega⟩ <;> have := ih.2.1 k <;> rcases m.eq_or_lt with rfl | m <;> omega
theorem rounded_fill {c : Cell} {key n y Y r} (h : Spells (c.bits W e) 0 ((n, (Y + 2 ^ (n - 1)) % 2 ^ n) :: r)) (hy : y.val W e = Y) (hq : W ⟨.cell, i, key⟩ (vals e c.ixs) = round Y n) : prime ∣ (Ints.rounded i c key n y).val W e := by
  values [Ints.rounded, spell_mod h, hy, hq, round]
  exact dvd_eq (by linarith [Int.mul_ediv_add_emod (Y + 2 ^ (n - 1)) (2 ^ n)])
theorem queries_fill {Q n y Y} (hl : vals e (tok B Q) = l) (h : Laid W ⟨.cell, i, "queries"⟩ l [(n, (Y + 2 ^ (n - 1)) % 2 ^ n)]) (hy : y.val W e = Y) (hq : W ⟨.cell, i, "q"⟩ l = round Y n)
    (small : |round Y n| ≤ 2 ^ 94) : (queries B i Q n y).own.At W e := by
  subst hl; exact tab_of h.1 (zero_cons.2 ⟨rounded_fill h.2 hy hq, zero_nil⟩) (whole_of (hq ▸ small))
def keyFields (n : ℕ) (Y Z : ℤ) : List (ℕ × ℤ) := (n, (Y + 2 ^ (n - 1)) % 2 ^ n) :: (8, (Z + 128) % 2 ^ 8) :: (15, clamp (round Z 8 + 2 ^ 14) 9 6) :: excess 5 (round Z 8 + 2 ^ 14) 9 6 []
theorem keys_fill {K n y v Y Z} (hl : vals e (tok B K) = l) (h : Laid W ⟨.cell, i, "keys"⟩ l (keyFields n Y Z)) (hy : y.val W e = Y) (hv : v.val W e = Z) (hq : W ⟨.cell, i, "k"⟩ l = round Y n)
    (small : |round Y n| ≤ 2 ^ 94) (hZ : |Z| ≤ 8200000) : (keys B i K n y v).own.At W e ∧ spell (planes W ⟨.cell, i, "keys"⟩ l) (n + 8) 15 = clamp (round Z 8 + 2 ^ 14) 9 6 := by
  subst hl
  have p := spell_mod h.2.2; have q := h.2.2.2.1 (clamp_range _ 9 6).1 (clamp_range _ 9 6).2; have r := h.2.2.2.2
  simp only [zero_add] at p q r
  have cl := clamp_fill (c := cell i "keys" (tok B K)) (f := n + 17) (first := n + 23) r (clamp_top' (low := 9) h.1 q) (by rw [abs_le] at hZ; rw [round]; omega)
  refine ⟨tab_of h.1 (zero_cons.2 ⟨rounded_fill h.2 hy hq, zero_cons.2 ⟨?_, cl.1⟩⟩) (whole_of (hq ▸ small)), q⟩
  have u := cl.2
  values [hv, p, q] at u ⊢
  exact dvd_eq (by generalize clamp .. = z at *; rw [round] at u; omega)

def Keeps (W : World) (i : ℕ) (key : String) (l : List ℕ) (x : ℤ) : Prop := |x| ≤ 2 ^ 126 → W ⟨.cell, i, key⟩ l = x
section
variable [Fold] (i) (scale : ℤ) (S U : ℕ → ℤ) (t : ℕ)
open Reach (more)
def most : ℤ := 2 ^ (topBits i - 1) - 256
/-- What the scores lay for the key r with the score x, in the row t of a request that starts at o. -/
def gap (o r : ℕ) (x : ℤ) : ℤ := (if o ≤ r ∧ r ≤ t then largest S (t - o) else most i + 2 ^ 22 + 1 + 2 ^ topBits i) - x
def weighed : ℤ := ∑ r ∈ range (t + 1), power (largest S t - S r)
def mix : ℤ := ∑ r ∈ range (t + 1), power (largest S t - S r) * U r
def averaged : ℤ := (2 * scale + weighed S t) / (2 * weighed S t) * mix S U t
variable [Reach]
def headFields (B : Batch) : List (ℕ × ℤ) := (topBits i, largest S t + most i) :: (tieBits B, (∑ r ∈ range (t + 1), if largest S t - S r = 0 then 1 else 0) - 1) :: divided (19 + more) (34 + more) (2 * scale + weighed S t) (2 * weighed S t)
variable {scale S U t}
omit [Fold]
omit [Reach] in
theorem weighed_range : 16384 * 504 ≤ weighed S t ∧ weighed S t ≤ (t + 1) * (16384 * 505) := by
  have f := first_is S t; have p (r) (m : r < t + 1) := power_range (sub_nonneg.2 (f.2.1 r (by omega)))
  exact ⟨((exp_range (x := largest S t - S (first S t)) (sub_self _).ge).2.2.2 (sub_self _)).ge.trans (single_le_sum (f := fun r => power (largest S t - S r)) (fun r m => (p r (mem_range.1 m)).1) (mem_range.2 (by omega))),
    (abs_le.1 (abs_sum_le (A := 16384 * 505) fun r m => abs_le.2 (by have := p r m; omega))).2.trans (by omega)⟩
theorem attend_le (ht : t < 32 * Reach.spans) (h0 : 0 ≤ scale) (hU : ∀ r ≤ t, |U r| ≤ 2 ^ 14) : |mix S U t| ≤ 2 ^ 126 ∧ |attend scale S U t| ≤ (scale + slack) / 2 ^ (26 + more) + 1 := by
  have w := weighed_range (S := S) (t := t)
  have m : |mix S U t| ≤ weighed S t * 2 ^ 14 := (abs_sum_le_sum_abs ..).trans (by
    rw [weighed, sum_mul]; exact sum_le_sum fun r m => have := mem_range.1 m; abs_mul_le (abs_of_nonneg (power_range (sub_nonneg.2 ((first_is S t).2.1 r (by omega)))).1).le (hU r (by omega)))
  have a : |averaged scale S U t| ≤ _ := abs_mul_le (abs_of_nonneg (Int.ediv_nonneg (by omega) (by omega))).le m
  have b := Int.ediv_mul_le (2 * scale + weighed S t) (show 2 * weighed S t ≠ 0 by omega)
  rw [← mul_assoc, abs_le] at a; rw [mul_left_comm] at b
  rw [show attend scale S U t = round (averaged scale S U t) (40 + more) from rfl, round, abs_le (a := _ / _), slack]
  rcases Reach.is with ⟨-, q, p⟩ | ⟨-, q, p⟩ <;> rw [p] <;> omega
end
open Reach (more) in
set_option maxHeartbeats 600000 in
theorem attention_fill [Reach] [Fold] [Folds B] (hB : B.tiled) (hW : Based (tileData B) W) {L} (hL : Lays B L W) {H C K : List Var} {score : Ex} (hv : ∀ v ∈ H ++ K, 5 < v.name ∧ v.name ≠ 19) {S Y : ℕ → ℕ → List ℕ → ℕ → ℕ → ℤ} {U : ℕ → ℤ}
    (bound : ∀ e, Ok e → ∀ t < 32 * B.spans, ∀ r, Near (t / 32) (r / 32) → |S (e B.card) (e B.slot) (H.map e) t r| ≤ most i)
    (same : ∀ e, Ok e → ∀ t < 32 * B.spans, let o := B.start L (e B.card) (e B.slot) t; ∀ r ≤ t - o, S (e B.card) (e B.slot) (H.map e) t (o + r) = Y (e B.card) (e B.slot) (H.map e) t r)
    (pairs : ∀ e, Ok e → let t := 32 * tileRow (e (Axis.tile B)) + e pos; let r := 32 * tileColumn (e (Axis.tile B)) + e Axis.key
      let g := gap i (Y (e B.card) (e B.slot) (H.map e) t) t (B.start L (e B.card) (e B.slot) t) r (S (e B.card) (e B.slot) (H.map e) t r); let l := vals e (tiled B H)
      Laid W ⟨.cell, i, "scores"⟩ l ((expAt i).fields (g + -1) []) ∧ Keeps W i "coarse" l (exp.value coarse g) ∧ Keeps W i "fine" l (exp.value fine g) ∧ Keeps W i "at_top" l (if g = 0 then 1 else 0) ∧ Keeps W i "P" l (power g))
    (words : ∀ e, Ok e → Laid W ⟨.cell, i, "heads"⟩ (vals e (tok B H)) (headFields i (W.weights i "words/o" (H.map e)) (Y (e B.card) (e B.slot) (H.map e) (row B e)) (row B e - B.start L (e B.card) (e B.slot) (row B e)) B))
    {a s t o τ} (he : Here B a s t e) (ht : t = o + τ) (st : B.start L a s t = o) (hS : score.val W e = S a s (H.map e) (32 * tileRow (e (Axis.tile B)) + e pos) (32 * tileColumn (e (Axis.tile B)) + e Axis.key))
    (hU : ∀ r ≤ τ, W ⟨.cell, i, "v"⟩ (a :: s :: (o + r) :: K.map e) = U r ∧ |U r| ≤ 2 ^ 14) {σ R} (hσ : W.weights i "words/o" (H.map e) = σ) (hR : Y a s (H.map e) t = R) (h0 : 0 ≤ σ ∧ σ + slack < 32767 * 2 ^ (26 + more))
    (hl : vals e (tok B (H ++ C)) = l) (rest : Laid W ⟨.cell, i, "o/rest"⟩ l [(40 + more, (averaged σ R U τ + 2 ^ (39 + more)) % 2 ^ (40 + more))]) (code : Laid W ⟨.cell, i, "o"⟩ l [(16, attend σ R U τ + 2 ^ 15)])
    (hm : Keeps W i "mix" l (mix R U τ)) (ho : W ⟨.cell, i, "o/value"⟩ l = attend σ R U τ - 128) : (attention B i H C K score).At W e := by
  have n := top_bits i; have tc := key_count hB; have long := Reach.is
  have up {l : List Var} (m : l ⊆ H ++ K) (e : Env) (v : Var) (k) (q : v.name ≤ 5 ∨ v.name = 19) : l.map (update e v k) = l.map e := map_update fun u x => by have := hv u (m x); omega
  have uH := up (List.subset_append_left ..); have uK := up (List.subset_append_right ..)
  have ti {e} (he : Ok e) : Near (tileRow (e (Axis.tile B))) (tileColumn (e (Axis.tile B))) ∧ tileRow (e (Axis.tile B)) < B.spans ∧ e pos ≤ 31 ∧ e Axis.key ≤ 31 := have := tile_from hB (he (Axis.tile B))
    ⟨⟨this.2.2.2.1, this.2.2.1⟩, this.1, he _, he _⟩
  have top {e} (he : Ok e) {t} (ht : t < 32 * B.spans) : |largest (Y (e B.card) (e B.slot) (H.map e) t) (t - B.start L (e B.card) (e B.slot) t)| ≤ most i := by
    have f := (first_is (Y (e B.card) (e B.slot) (H.map e) t) (t - B.start L (e B.card) (e B.slot) t)).1
    have := hL.admits.reach (a := e B.card) (s := e B.slot) hB ht; have := start_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (t := t)
    rw [largest, ← same e he t ht _ f]; exact bound e he t ht _ (by have := Fold.le_most (t / 32); constructor <;> omega)
  have en {e} (he : Ok e) {t r o R x} (ht : 32 * tileRow (e (Axis.tile B)) + e pos = t) (hr : 32 * tileColumn (e (Axis.tile B)) + e Axis.key = r) (st : B.start L (e B.card) (e B.slot) t = o)
      (hR : Y (e B.card) (e B.slot) (H.map e) t = R) (hx : S (e B.card) (e B.slot) (H.map e) t r = x) : (o ≤ r ∧ r ≤ t → x = R (r - o)) ∧
      (if o ≤ r ∧ r ≤ t then 0 ≤ gap i R t o r x ∧ gap i R t o r x < 2 ^ topBits i else 2 ^ topBits i + 2 ^ 22 < gap i R t o r x ∧ gap i R t o r x < 2 * 2 ^ topBits i + 2 ^ 22) ∧
      (held i "P" (tiled B H)).val W e = power (gap i R t o r x) ∧ (held i "at_top" (tiled B H)).val W e = if gap i R t o r x = 0 then 1 else 0 := by
    have p := pairs e he; have := ti he
    have a := abs_le.1 (top he (t := t) (by omega)); have b := abs_le.1 (bound e he t (by omega) r (by rw [show t / 32 = tileRow (e (Axis.tile B)) by omega, show r / 32 = tileColumn (e (Axis.tile B)) by omega]; exact this.1)); have := (first_is R (t - o)).2.1 (r - o)
    have u := same e he t (by omega) (r - B.start L (e B.card) (e B.slot) t)
    simp only [ht, hr, hR, st, hx] at p a b u
    replace u (m : o ≤ r ∧ r ≤ t) : x = R (r - o) := by rw [← u (by omega), Nat.add_sub_cancel' m.1, hx]
    suffices g : _ from ⟨u, g, p.2.2.2.2 (by have := power_range (x := gap i R t o r x) (by have := two_pow_pos (topBits i); split_ifs at g <;> omega); rw [abs_le]; omega), p.2.2.2.1 (by split_ifs <;> simp)⟩
    simp only [gap, most] at a b ⊢
    rcases n with n | n <;> rw [n] at a b ⊢ <;> split_ifs <;> omega
  obtain ⟨h1, h2, h3, h4⟩ := he.span hB
  have sp := he.start hB hL.admits st
  have hτ : t - o = τ := by omega
  have ek (k) (hk : Near (e B.span) k) (j) (hj : j < 32) : (held i "P" (tiled B H)).val W (atKey B e k j) = (if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then power (largest R τ - R (32 * k + j - o)) else 0) ∧
      (held i "at_top" (tiled B H)).val W (atKey B e k j) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then if largest R τ - R (32 * k + j - o) = 0 then 1 else 0 else 0 := by
    have tl := tile_to hB h1 hk.2 hk.1
    obtain ⟨u, g, p, q⟩ := en (he.atKey hB hk hj).ok (t := t) (r := 32 * k + j) (o := o) (R := R) (by simp [atKey, tl.1, h3]) (by simp [atKey, tl.2.1]) (by simp [atKey, he.card, he.slot, st])
      (by simp [atKey, uH, he.card, he.slot, hR]) rfl
    have := two_pow_pos (topBits i)
    rw [p, q]; by_cases c : o ≤ 32 * k + j ∧ 32 * k + j ≤ t
    exacts [by simp [gap, c, u c, hτ], by simp only [c, if_false] at g ⊢; exact ⟨mul_eq_zero_of_left (coarse_far (by omega)) _, by omega⟩]
  have tl (k j) : (held i "P" (tiled B H)).val W (update (atKey B e k j) (Axis.keyspan B) k) = (held i "P" (tiled B H)).val W (atKey B e k j) := by simp [tiled, uH]
  have s1 : _ = weighed R τ := sum_seen hB hW he ht sp.1 fun k m j m' => (tl k j).trans (ek k m j m').1
  have s2 : _ = mix R U τ := sum_seen hB hW he ht sp.1 (x := held i "P" (tiled B H) * held i "v" (earlier B K)) fun k m j m' => by
    rw [Ex.val_mul, tl, (ek k m j m').1]
    split_ifs with q
    exacts [by rw [← (hU _ (by omega)).1]; simp [atKey, uK, he.card, he.slot, q.1], zero_mul _]
  have s2 : ((triangle B * held i "P" (tiled B H) * held i "v" (earlier B K)).sums [Axis.tile B, Axis.keyspan B, Axis.key]).val W e = _ := .trans (by simp [mul_assoc]) s2
  have s3 := sum_in_row hB hW he ht sp.1 (f := fun r => if largest R τ - R r = 0 then 1 else 0) fun k m j m' => (ek k m j m').2
  have w := weighed_range (S := R) (t := τ); have al := attend_le (S := R) (by omega) h0.1 fun r m => (hU r m).2
  have ties : Bits (fun r => if largest R τ - R r = 0 then 1 else 0) (τ + 1) := fun _ _ => by dsimp only; omega
  have t1 := single_le_sum (fun r m => (ties.le (mem_range.1 m)).1) (mem_range.2 (Nat.lt_succ_of_le (first_is R τ).1)); have t2 := ties.sum.2
  have t3 : ((32 * B.longest - 1 : ℕ) : ℤ) < 2 ^ tieBits B := by exact_mod_cast Nat.lt_size_self _
  rw [if_pos (show largest R τ - R (first R τ) = 0 from sub_self _)] at t1
  have := Int.emod_nonneg (2 * σ + weighed R τ) (show 2 * weighed R τ ≠ 0 by omega); have := Int.emod_lt_of_pos (2 * σ + weighed R τ) (show 0 < 2 * weighed R τ by omega)
  have bd : |attend σ R U τ| ≤ 32767 ∧ 2 * σ + weighed R τ < 2 ^ (19 + more) * (2 * weighed R τ) ∧ 2 * weighed R τ ≤ 2 ^ (34 + more) := by
    have a := al.2; have b := h0.2; rw [slack] at a b; rcases long with ⟨-, q, p⟩ | ⟨-, q, p⟩ <;> rw [p] at a b ⊢ <;> omega
  have oc : spell _ 0 16 = _ + _ := code.2.1 (by have := abs_le.1 bd.1; dsimp only; omega) (by have := abs_le.1 bd.1; dsimp only; omega)
  have tk := ti he.ok
  have mv := he.ok.update (v := B.span) (i := tileRow (e (Axis.tile B))) (by simp; omega)
  have T := AttentionRules.at_tile hB hW mv hL (k := tileColumn (e (Axis.tile B))) (by simpa using (tile_from hB (he.ok _)).2.1) (by simpa using tk.1.2) (by simpa using tk.1.1)
  have a1 := abs_le.1 (top he.ok (t := 32 * tileRow (e (Axis.tile B)) + e pos) (by omega))
  obtain ⟨-, g, p, q⟩ := en he.ok rfl rfl rfl rfl rfl
  obtain ⟨⟨b, sc⟩, c1, c2, -⟩ := pairs e he.ok
  have tp := (words _ mv).2.1
  have lt : (later B).val W e = _ := .trans (by unfold later ahead; split_ifs <;> simp [datum, foreign, triangle, Batch.reads]) (T 0 0).2.2
  have tv (x y : ℤ) : (Ex.sum B.span (inRow B * ((heads B i H).number 0 (topBits i) - .num x - .num y))).val W e = _ := .trans (by simp) (T ((heads B i H).number 0 (topBits i) - .num x - .num y) 0).2.1
  obtain ⟨b', -, w2, w3, w4, w5, -⟩ := words e he.ok
  values [heads, row, update_other, card_name, slot_name, span_name, pos_name, Axis.key_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true, uH _ B.span _ (by simp), he.card, he.slot, ← hS, h3, hσ, hR, zero_add, st, hτ] at tp lt tv g p q sc c1 c2 a1 w2 w3 w4 w5 b
  replace tp := tp (by omega) (by rw [most] at a1 ⊢; rcases n with n | n <;> rw [n] at a1 ⊢ <;> omega)
  replace w2 := w2 (by omega) (by omega); replace w3 := w3 (Int.ediv_nonneg (by omega) (by omega)) (Int.ediv_lt_of_lt_mul (by omega) bd.2.1)
  replace w4 := w4 (by omega) (by omega); replace w5 := w5 (by omega) (by omega)
  generalize hg : gap .. = x at *
  have x0 : 0 ≤ x := by have := two_pow_pos (topBits i); split_ifs at g <;> omega
  have xr := exp_range x0; have far := exp_far i
  obtain ⟨z, ar, -⟩ := Placed.fill (c := expAt i) (t := cell i "scores" (tiled B H)) (x := x) exp_ok b sc xr.1
    (show (x + -1) / 2 ^ 22 ≤ 2 ^ (topBits i - 21) by rcases n with n | n <;> rw [n] at g ⊢ <;> split_ifs at g <;> omega) (show -2 ^ 0 ≤ (x + -1) / 2 ^ 22 by omega)
  have vc := Placed.value (c := expAt i) (t := cell i "scores" (tiled B H)) exp_ok (b _) le_rfl (by omega) z (f := coarse) (by show coarse.reads 22 19 = true; decide)
  have vf := Placed.value (c := expAt i) (t := cell i "scores" (tiled B H)) exp_ok (b _) le_rfl (by omega) z (f := fine) (by show fine.reads 22 19 = true; decide)
  obtain ⟨ov, -, pl⟩ := Placed.lays (c := expAt i) (t := cell i "scores" (tiled B H)) exp_ok (b _) le_rfl (by omega) z rfl
  rw [ar] at vc vf ov pl
  have be : (cell i "scores" (tiled B H)).bits W _ 23 = if (x + -1) / 2 ^ 22 < 0 then 1 else 0 := pl .below rfl
  have ov : ((cell i "scores" (tiled B H)).number 24 (topBits i - 21)).val W _ = max ((x + -1) / 2 ^ 22 - 1) 0 := ov
  have lo : spell _ 0 22 = (x + -1) % 2 ^ 22 := spell_mod sc
  have hi := (b _).bit_spell (first := 24) (n := topBits i - 21) (k := topBits i - 22) (by omega) le_rfl
  values [show 24 + (topBits i - 22) = topBits i + 2 by omega] at be ov hi vc vf
  refine .all (List.forall_mem_cons.2 ⟨tab_of b ?_, List.forall_mem_cons.2 ⟨tab_of (hl ▸ rest.1 :) ?_, List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, List.forall_mem_cons.2 ⟨b' _, List.forall_mem_singleton.2 (hl ▸ code.1 16 :)⟩, by simp⟩⟩⟩)
  · values [z, heads, tv, tp, lt, ar, be, lo, hi, ov, bit]
    exact ⟨dvd_or (by omega), dvd_eq (by rw [← hg, gap, most]; split_ifs <;> ring), dvd_eq (by rcases n with n | n <;> rw [n] at g ⊢ <;> split_ifs at g ⊢ <;> omega)⟩
  · values [heads, hl, w3, hm al.1, ho, spell_mod rest.2]
    exact dvd_eq (by rw [← averaged, show attend σ R U τ = round (averaged σ R U τ) (40 + more) from rfl, round]; rcases long with ⟨-, -, p⟩ | ⟨-, -, p⟩ <;> rw [p] <;> omega)
  · values [s1, s2, s3, heads, hl, w2, w3, w4, w5, hm al.1, ho, oc, p, q, vc, vf, be, c1 (abs_le.2 (by omega)), c2 (abs_le.2 (by omega)), hσ, h3]
    exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq (by omega), dvd_eq rfl, dvd_eq rfl, dvd_eq (by ring), dvd_eq (by linear_combination 2 * Int.mul_ediv_add_emod (2 * σ + weighed R τ) (2 * weighed R τ)), dvd_eq rfl, dvd_eq (by ring)⟩
end KL.Ints
