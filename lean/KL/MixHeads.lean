-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixHeads.lean: attention's update is forced, and its tables can be filled. After Bf16Attend and Bf16FillAttend. -/
import KL.MixRules
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix
open Finset Function Spec Nemotron Dy
open Ints (Here atKey later_names)
open Nemotron.Axis (keyspan tile)
variable {W L : World} {e : Env} {B : Batch} {Z : Frame} {a s t i : ℕ} {S : Starts} {w : Layer} {x : Dy}
section
variable [Reach] (C : Set Z B S W L i w)
include C
variable (h : ∀ R ∈ headRules Z B i x, R.Hold L) {X : ℕ → ℕ → ℚ}
include h
theorem projected {τ} (st : t - B.start S a s t = τ) (hx : ∀ e, Here B a s t e → x.val L e = X τ (e Z.d)) (H : Here B a s t e) : let c := 2 * e pair + e side
    (queries Z B i).value.val L e = query Z w X τ (e Z.head) c ∧ (keys Z B i).value.val L e = key Z w X τ (e Z.source) c ∧ (values Z B i).value.val L e = value Z w X τ (e Z.source) c := by
  simp only [headRules, headPlates, List.take, attentionRules, attentionPlates, List.map_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at h
  obtain ⟨n, -, -, z, q, k, -⟩ := h
  have n : ∀ e, _ → (first Z B i x).val L e = input Z w X τ _ := normed_forced C.long C.sizes.1 n hx (C.weights ("numbers1", _) (by simp [shapes, each])) (C.weights ("gain1", _) (by simp [shapes, each]))
  have z (j) (hj : j < 2) := by
    have H := H.update side (i := j) (by simp; omega); have z := zeros (z _ H.ok)
    simp only [List.forall_mem_cons, val_sub, sub_eq_zero, val_times C.toBasis H n "q" (channel Z.head), val_times C.toBasis H n "k" (channel Z.source)] at z
    exact And.intro z.1 z.2.1
  exact ⟨(stored ((q e H.ok).of_all (.head _))).trans (congrArg _ (val_turned C H st (by simp [shapes, each]) (by simp) fun j m => (z j m).1.trans (by simp [channel]))),
    (stored ((k e H.ok).of_all (.head _)) (.head _) ⟨rfl, show 0 + turnedEntry.width ≤ 180 by decide⟩).trans (congrArg _ (val_turned C H st (by simp [shapes, each]) (by simp) fun j m => (z j m).2.trans (by simp [channel]))),
    (stored ((k e H.ok).of_all (.tail _ (.head _))) (.tail _ (.head _))).trans (by rw [val_times C.toBasis H n "v" _]; simp [value, channel])⟩
theorem attended_forced (A : Woken Z i L w) {o τ} (st : B.start S a s (o + τ) = o) (hx : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → x.val L e = X r (e Z.d)) (e) (H : Here B a s (o + τ) e) : (attendedEx Z B i).val L e = attended Z w X τ (e Z.d) := by
  have pr (r) (m : r ≤ τ) {e} := projected C h (e := e) (by rw [start_between (t := o + τ) (by omega) (by omega), st, Nat.add_sub_cancel_left]) (hx r m)
  simp only [headRules, headPlates, List.take, attentionRules, attentionPlates, List.map_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at h
  obtain ⟨-, qw, mx, z, -, -, sc, -⟩ := h
  obtain ⟨-, -, h0, -, s0, -⟩ := C.sizes
  have two {e} (H : Here B a s (o + τ) e) {y : Dy} {f : ℕ → ℚ} (h : ∀ p < 64, ∀ j < 2, Here B a s (o + τ) (update (update e pair p) side j) → y.val L (update (update e pair p) side j) = f (2 * p + j)) :
    (Dy.sums [pair, side] y).val L e = ∑ c ∈ range 128, f c := (total_here H pair rfl fun p m H => total_here H side rfl (h p m)).trans (sum_range_mul f 64 2).symm
  have far {e} (H : Here B a s (o + τ) e) {r} (m : r ≤ τ) (p : 32 * e (keyspan B) + e Axis.key = o + r) : let c := 2 * e pair + e side
      (atKeys Z B i (keys Z B i)).val L e = source Z w (e Z.head) (key Z w X r · c) ∧ (atKeys Z B i (values Z B i)).val L e = source Z w (e Z.head) (value Z w X r · c) := by
    obtain ⟨u, U⟩ := H.move (r := o + r) (by have := H.span C.ok; omega)
    have k (g) (m' : g < Z.sources) := (pr r m (((U.update Z.source (i := g) (by simp; omega)).update pair (H.ok pair)).update side (H.ok side))).2
    constructor <;> refine total_here H _ (Nat.sub_add_cancel s0) fun g m' G => ?_ <;>
      rw [val_mul, sub_eq_zero.1 ((val_sub ..).symm.trans (zeros (z _ G.ok) _ (.tail _ (.tail _ (.head _))))), C.weights ("sources", _) (by simp [shapes, each]) _ G.ok] <;>
      have := k g m' <;> simp [Site.value, Site.part, Dy.val_leaf, keys, values, site, channel, U.card, U.slot, U.row] at this <;> simp [Site.read, Dy.val_leaf, keys, values, site, channel, H.card, H.slot, p, this]
  have mix {e} (H : Here B a s (o + τ) e) : (mixes Z B i).value.val L e = (if w "awake" [e Z.head] = 1 then mixed Z w X τ (e Z.head) else 0) (2 * e pair + e side) := by
    have sp := H.span C.ok; have sp' := H.start C.ok C.laid.admits st; skip
    have r := Words.range qw H.ok (by simp [queryWords]) (by simp [queryWords]) C.long words_in.2.1
    have f (k j) : vals (atKey B e k j) (tok B [Z.head]) = [a, s, o + τ, e Z.head] ∧ vals (update (atKey B e k j) (keyspan B) k) (tok B [Z.head]) = [a, s, o + τ, e Z.head] := by simp [atKey, H.card, H.slot, H.row]
    have aw {e'} (k : Ok e') (h : e' Z.head = e Z.head := by simp [atKey]) : (awake Z i).val L e' = w "awake" [e Z.head] := by
      rw [← h, ← (A _ k).1]; exact sub_eq_zero.1 ((val_sub ..).symm.trans (zeros (z _ k) _ (List.mem_of_getElem? (i := 6) rfl)))
    have sh (y : Dy) : (Dy.sums [tile B, keyspan B, Axis.key] (shares Z B i * y)).val L e = (Dy.sums [tile B, keyspan B, Axis.key] (triangle B * ((scores Z B i).value * ((queryWords Z B i).field "factor" * (.two (-38) * y))))).val L e := by
      simp only [shares, sums_cons, sums_nil, val_sum, val_mul, mul_assoc]
    rcases (A e H.ok).2 with a0 | a0 <;> rw [a0] at aw ⊢
    · rw [if_neg zero_ne_one, stored (mx e H.ok) (List.mem_of_getElem? (i := 3) rfl), sh, seen C.toTiled H rfl sp'.1 (f := 0) fun k hk j hj => ?_]; · simp [nearest, largest]; norm_num
      have K := H.atKey C.ok hk hj; have ok : (scores Z B i).entry.ok := (entries_ok scoreEntry (by simp [entries])).1
      obtain ⟨l, -, v, y⟩ := Site.loose (s := scores Z B i) ok le_rfl ((sc _ K.ok).of_all (.head _))
      have m := ((sc _ K.ok).of_all (.tail _ (.head _))).exact.zero _ (.head _)
      rw [val_add, val_mul, aw K.ok, zero_mul, add_zero, val_sub, (y rfl).2, Dy.val_one, sub_eq_zero, Int.cast_eq_one] at m
      have d := l.decay rfl ok
      rw [val_mul, show Dy.val L (update _ _ k) _ = (scores Z B i).value.val L (atKey B e k j) by simp [Site.value, Site.part, Dy.val_leaf, scores, site, tiled], v (.head _)]
      simp only [m, one_ne_zero, false_and, or_false, true_and] at d; simp [d]
    rw [if_pos rfl]
    generalize hR : ((L ⟨.long, i, "query" ++ "/" ++ "reference"⟩ [a, s, o + τ, e Z.head] - 2 ^ 260 : ℤ) : ℚ) * 8 = R
    have entry (k) (hk : Ints.Near (e B.span) k) (j) (hj : j < 32) : let P := o ≤ 32 * k + j ∧ 32 * k + j ≤ o + τ; let g := R - score Z w X τ (e Z.head) (32 * k + j - o)
        (scores Z B i).value.val L (update (atKey B e k j) (keyspan B) k) = (if P then decay g else 0) ∧ ((scores Z B i).part "highest").val L (atKey B e k j) = (if P then if g < 8 then 1 else 0 else 0) ∧ (P → 0 ≤ g) := by
      intro P g
      have K := H.atKey C.ok hk hj; have tl := tile_le C.ok sp.1 hk.2 hk.1; have : k ≤ e B.span := hk.2
      have lt : (later B).val L (atKey B e k j) = if P then 0 else 1 := by
        rw [C.val _ _ later_names, val_hidden C.ok C.laid K.ok C.tiles, K.card, K.slot]; simp [atKey, tl.1, tl.2.1, P]
        rw [Batch.start, show (o + τ) / 32 = e B.span by omega] at st; split_ifs <;> omega
      have ok : (scores Z B i).entry.ok := (entries_ok scoreEntry (by simp [entries])).1
      obtain ⟨l, -, v, y⟩ := Site.loose (s := scores Z B i) ok le_rfl ((sc _ K.ok).of_all (.head _))
      have m := ((sc _ K.ok).of_all (.tail _ (.head _))).exact.zero _ (.head _)
      rw [val_add, val_mul, aw K.ok, one_mul, val_sub, val_sub, sub_add_sub_cancel, (y rfl).2, val_whole, lt, sub_eq_zero, Int.cast_inj] at m
      have d := l.decay rfl ok
      rw [show Dy.val L (update _ _ k) _ = (scores Z B i).value.val L (atKey B e k j) by simp [Site.value, Site.part, Dy.val_leaf, scores, site, tiled], v (.head _), (y rfl).1]
      by_cases q : P <;> simp only [m, q, if_true, if_false, zero_ne_one, one_ne_zero, false_and, false_or, or_false, true_and] at d lt ⊢; swap; · simp [d]
      have K' := K.update (keyspan B) (i := k) (by have := hk.2; simp; omega)
      rw [show (scoreSum Z B i).val L _ = g by
        rw [scoreSum, val_sub, val_mul, val_mul, val_mul, (at_tile C.toTiled H hk hj).2, show Dy.val L _ (Dy.sums _ _) = (Dy.sums [B.span, keyspan B] (triangle B *
          Dy.sums [pair, side] ((queries Z B i).value * atKeys Z B i (keys Z B i)))).val L (atKey B e k j) by simp [triangle, datum, mul_sum, mul_assoc], (at_tile C.toTiled H hk hj).1,
          two K' (f := fun c => query Z w X τ (e Z.head) c * source Z w (e Z.head) (key Z w X (32 * k + j - o) · c)) fun _ _ _ _ G => by
            rw [val_mul, (pr τ le_rfl G).1, (far G (r := 32 * k + j - o) (by omega) (by simp [atKey]; omega)).1]; simp [atKey]]
        reals [queryWords, f, lt, g, score, ← hR, aw K.ok]; push_cast; ring] at d
      exact ⟨d.2.1, by rw [d.2.2]; split <;> simp, fun _ => d.1⟩
    have y := zeros (z e H.ok)
    generalize hF : L ⟨.long, i, "query" ++ "/" ++ "factor"⟩ [a, s, o + τ, e Z.head] = F
    have s1 : (Dy.sums [tile B, keyspan B, Axis.key] (shares Z B i)).val L e = _ := (Eq.trans (by simp) (sh 1)).trans (seen C.toTiled H rfl sp'.1 (f := fun r => F / 2 ^ 38 * decay (R - score Z w X τ (e Z.head) r)) fun k m j m' => by
      reals [(entry k m j m').1, queryWords, f, hF]; split <;> ring)
    have s2 := (sh (atKeys Z B i (values Z B i))).trans (seen C.toTiled H rfl sp'.1 (f := fun r => F / 2 ^ 38 * (decay (R - score Z w X τ (e Z.head) r) * source Z w (e Z.head) (value Z w X r · (2 * e pair + e side)))) fun k m j m' => by
      reals [(entry k m j m').1, queryWords, f, hF]; split; swap; · simp
      rw [(far ((H.atKey C.ok m m').update (keyspan B) (i := k) (by have := m.2; simp; omega)) (r := 32 * k + j - o) (by omega) (by simp [atKey]; omega)).2]; simp [atKey]; ring)
    have s3 := in_row C.toTiled H rfl sp'.1 (f := fun r => if R - score Z w X τ (e Z.head) r < 8 then 1 else 0) fun k m j m' => (entry k m j m').2.1
    reals [s1, s3, queryWords, H.tok, hF, ← mul_sum, aw H.ok rfl, one_mul] at y r
    obtain ⟨-, -, -, y1, y2, y3, -⟩ := y; obtain ⟨r1, r2, r3, -, r4, -⟩ := r
    have ref : reference Z w X τ (e Z.head) = R := by
      obtain ⟨j, m, q⟩ := exists_ne_zero_of_sum_ne_zero (s := range (τ + 1)) (f := fun r => if R - score Z w X τ (e Z.head) r < 8 then (1 : ℚ) else 0) (by have := Int.cast_nonneg (R := ℚ) r4.1; linarith)
      have a := le_sup' (score Z w X τ (e Z.head)) m
      have b : (range (τ + 1)).sup' nonempty_range_add_one (score Z w X τ (e Z.head)) ≤ R := sup'_le _ _ fun r m => by
        have := mem_range.1 m; have := (entry ((o + r) / 32) (by rw [Ints.Near, Fold.most_off]; omega) ((o + r) % 32) (by omega)).2.2 (by omega)
        rwa [Nat.div_add_mod, Nat.add_sub_cancel_left, sub_nonneg] at this
      have := of_not_not fun c => q (if_neg c)
      generalize (_ - 2 ^ 260 : ℤ) = N at hR
      rw [reference, ← hR, mul_comm]; exact congrArg (fun x : ℤ => (x : ℚ) * 8) (Int.ceil_eq_iff.2 ⟨by linarith only [a, this, hR], by linarith only [b, hR]⟩)
    rw [stored (mx e H.ok) (List.mem_of_getElem? (i := 3) rfl), s2, ← mul_sum]
    simp only [mixed, mean, weight, ref]
    generalize ∑ r ∈ range (τ + 1), decay _ = T, L ⟨_, _, _ ++ "under"⟩ _ = U, L ⟨_, _, _ ++ "over"⟩ _ = V at y2 y3 r2 r3 ⊢
    have u := Int.cast_nonneg (R := ℚ) r2.1; have v := Int.cast_nonneg (R := ℚ) r3.1; have u' := (Int.cast_lt (R := ℚ)).2 r2.2
    push_cast at u'
    have F0 : (F : ℚ) ≠ 0 := fun q => by rw [q] at y3; linarith
    have T' := mul_left_cancel₀ F0 (show F * (T * 2 ^ 155) = F * (U + V + 1) by linarith)
    have T0 : 0 < T := by linarith
    rw [Int.floor_eq_iff.2 ⟨(le_div_iff₀ T0).2 (show F * T ≤ _ by linarith), (div_lt_iff₀ T0).2 (by linarith)⟩]
  exact (total_here H _ (Nat.sub_add_cancel h0) fun g _ H => two H fun _ _ _ _ H => by rw [val_mul, mix H, C.weights ("o", _) (by simp [shapes, each]) _ H.ok]; simp [channel])
end
theorem head_tags : Plan.headTags = [(.long, "awake/bit")] ++ (normTags "norm1" ++ ([(.long, "q_sums/distance")] ++ ([(.long, "k_sums/distance")] ++ ([(.long, "sources/bit")] ++ ((plateTags "q" ++ siteTags turnedEntry "q" "turned") ++
  ((plateTags "kv" ++ (siteTags turnedEntry "kv" "turned" ++ siteTags valueEntry "kv" "value")) ++ ((queryWords ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩ ⟨0, 0, 0, false⟩ 0).tags ++ ((plateTags "scores" ++ siteTags scoreEntry "scores" "score") ++
  codedTags mixedEntry "o" "mixed")))))))) := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem heads_fill [Reach] (S : Starts) (hZ : Z.ok B) (hw : Sized Z w) {X : ℕ → ℕ → ℕ → ℕ → ℚ} (hX : ∀ a s t d, Short (X a s t d)) : FillAt i Plan.headTags fun L => ∀ W x, x.point = 133 → Set Z B S W L i w → Woken Z i L w →
    (∀ a s t e, Here B a s t e → x.val L e = X a s t (e Z.d)) → ∀ R ∈ headRules Z B i x ++ headMore Z B i x, R.Hold L := by
  let o := B.start S; let Y (a s t r) := X a s (o a s t + r)
  let P (key a s t g c) := line Z.width (input Z w (X a s) t) (w key) [g, c]
  let Q (turn key a s t g) := turned (w turn) (t - o a s t) (P key a s t g)
  let raw (a s t h k) := (∑ c ∈ range 128, nearest (Q "turn_q" "q" a s t h c) * source Z w h fun g => nearest (Q "turn_k" "k" a s k g c)) / 8
  let R (a s t h) := reference Z w (Y a s t) (t - o a s t) h
  let G (a s t h k) := (if (o a s t ≤ k ∧ k ≤ t) ∧ w "awake" [h] = 1 then R a s t h else 0) - raw a s t h k
  let M (a s t h c) := w "awake" [h] * (mean Z w (Y a s t) (t - o a s t) h * ∑ j ∈ range (t - o a s t + 1), weight Z w (Y a s t) (t - o a s t) h j * source Z w h fun g => nearest (P "v" a s (o a s t + j) g c))
  let top (a s t h j) : ℤ := if R a s t h - score Z w (Y a s t) (t - o a s t) h j < 8 then 1 else 0
  have le {a s t} : o a s t ≤ t := start_le
  have pl (key a s t g c) : _ ∧ |P key a s t g c| ≤ _ := line_le hZ.2.1 hw.norms.1 (hX a s t) (hw.short "gain1") (hw.short key) _
  have rl (a s t k) {h} (hh : h < Z.heads) : |raw a s t h k| ≤ 2 ^ 260 := (abs_div ..).trans_le (by
    have := sum_le (fun c _ => mul_le (nearest_short (Q "turn_q" "q" a s t h c)).2 (hw.source hh fun g => (nearest_short (Q "turn_k" "k" a s k g c)).2)) (le_refl 128); norm_num at this ⊢; linarith)
  have sc (a s t h k) (m : o a s t ≤ k ∧ k ≤ t) : raw a s t h k = score Z w (Y a s t) (t - o a s t) h (k - o a s t) := by
    simp only [raw, Q, P, score, query, key, input, Y, show o a s k = o a s t from start_between m.1 m.2, Nat.add_sub_cancel' m.1, Nat.add_sub_cancel' le]
  have rf (a s t) {h} (hh : h < Z.heads) : |R a s t h| ≤ 2 ^ 261 := by
    obtain ⟨p, j, m, q⟩ := reference_is (Z := Z) (w := w) (X := Y a s t) (t := t - o a s t) (h := h)
    have := @le a s t; have r := rl a s t (o a s t + j) hh; rw [sc _ _ _ _ _ (by omega), Nat.add_sub_cancel_left, abs_le] at r
    exact abs_le.2 ⟨by linarith [p j m], by linarith⟩
  choose! N n0 n1 n2 n3 using fun a s t h => total_is (Z := Z) (w := w) (X := Y a s t) (t := t - o a s t) (h := h)
  rw [head_tags]
  refine ((long_fill _ 0 (w "awake")).and ((norm_fill (B := B) (i := i) ⟨hZ.1, hZ.2.1⟩ "norm1" "numbers1" hw.norms.1 hX).and ((long_fill _ 547 fun | [a, s, t, g, c] => P "q" a s t g c | _ => 0).and ((long_fill _ 547 fun | [a, s, t, g, c] => P "k" a s t g c | _ => 0).and
    ((long_fill _ 0 (w "sources")).and ((single_fill (ixs := tok B [] ++ channel Z.head) (.head _) (fun | [a, s, t, g, c] => Q "turn_q" "q" a s t g c | _ => 0) fun _ => false).and
    ((double_fill (ixs := tok B [] ++ channel Z.source) (.head _) (.tail _ (.head _)) (fun | [a, s, t, g, c] => Q "turn_k" "k" a s t g c | _ => 0) (fun | [a, s, t, g, c] => P "v" a s t g c | _ => 0) (n := 92) (w := 180)).and
    (FillAt.and (i := i) ((queryWords Z B i).fill (fun | [a, s, t, h] => let n := N a s t h; if w "awake" [h] = 0 then [] else [(64, 2 ^ 193 / n), (192, 2 ^ 193 % n), (192, n - 2 ^ 193 % n - 1), (288, ⌊R a s t h / 8⌋ + 2 ^ 260), (32, ∑ j ∈ range (t - o a s t + 1), top a s t h j - 1)] | _ => [])
      (by simp [queryWords]) (by simp [queryWords]))
    ((single_fill (ixs := tiled B [Z.head]) (by simp [entries]) (fun | [a, s, u, p, h, j] => G a s (32 * tileRow u + p) h (32 * tileColumn u + j) | _ => 0)
      fun | [a, s, u, p, h, j] => ¬((o a s (32 * tileRow u + p) ≤ 32 * tileColumn u + j ∧ 32 * tileColumn u + j ≤ 32 * tileRow u + p) ∧ w "awake" [h] = 1) | _ => false).and
    ((coded_fill (ixs := tok B [] ++ channel Z.head) (by simp [entries]) fun | [a, s, t, h, c] => M a s t h c | _ => 0))))))))))).imp ?_
  rintro L ⟨aw, n, qs, ks, pk, q, kv, ⟨-, qf, qw⟩, so, mx⟩ W x xp C A hx
  replace aw {e} (he : Ok e) : (awake Z i).val L e = w "awake" [e Z.head] := by rw [awake, val_long, vals_each]; exact aw [_] (by rcases (A e he).2 with a | a <;> rw [a]; exacts [.int 0, .int 1])
  obtain ⟨d0, -, h0, h1, s0, -⟩ := hZ
  replace n := n W x C.long (C.weights ("numbers1", _) (by simp [shapes, each])) hx
  have hd {e} (he : Ok e) : e Z.head < Z.heads := Nat.lt_of_le_sub_one h0 (he _)
  have ix {a s t e} (H : Here B a s t e) (v) : vals e (tok B [] ++ channel v) = [a, s, t, e v, 2 * e pair + e side] := by simp [channel, H.card, H.slot, H.row]
  have tm {a s t e} (H : Here B a s t e) (key v) (m : (key, channel v ++ each [Z.d]) ∈ (shapes Z i).filter (·.1 ≠ "sources")) (hv : v.name ≠ 6) : (times Z i (first Z B i x) key (channel v)).val L e = P key a s t (e v) (2 * e pair + e side) :=
    (val_times C.toBasis H (normed_forced C.long d0 n (hx a s t) (C.weights ("numbers1", _) (by simp [shapes, each])) (C.weights ("gain1", _) (by simp [shapes, each]))) key _ m (by simp [channel, hv])).trans (by simp [channel]; rfl)
  replace qs {a s t e} (H : Here B a s t e) : (plainSums B i "q_sums/distance" Z.head).val L e = P "q" a s t (e Z.head) (2 * e pair + e side) ∧
      (plainSums B i "k_sums/distance" Z.source).val L e = P "k" a s t (e Z.source) (2 * e pair + e side) := by simp only [plainSums, val_long, ix H]; exact ⟨qs _ (pl ..).1, ks _ (pl ..).1⟩
  replace pk {e} (he : Ok e) : (picks Z i).val L e = w "sources" [e Z.head, e Z.source] := by
    obtain ⟨g, -, m⟩ := hw.sources _ (hd he)
    rw [picks, val_long, vals_each]; exact pk [_, _] (by rw [m _ (Nat.lt_of_le_sub_one s0 (he _))]; split; exacts [.int 1, .int 0])
  have tu {a s t e} (H : Here B a s t e) := And.intro (val_turned C H rfl (turn := "turn_q") (A := P "q" a s t (e Z.head)) (by simp [shapes, each]) (by simp) fun j m => (qs (H.update side (Nat.le_of_lt_succ m))).1.trans (by simp))
    (val_turned C H rfl (turn := "turn_k") (A := P "k" a s t (e Z.source)) (by simp [shapes, each]) (by simp) fun j m => (qs (H.update side (Nat.le_of_lt_succ m))).2.trans (by simp))
  replace q {a s t e} (H : Here B a s t e) := q e _ le_rfl (by rw [ix H]; exact (tu H).1) (by rw [ix H]; exact turned_le (hw.turns · |>.1) (fun _ => (pl ..).2) _)
  have tv {a s t e} (H : Here B a s t e) := tm H "v" Z.source (by simp [shapes]) (by simp)
  replace kv {a s t e} (H : Here B a s t e) := (kv e _ le_rfl (by rw [ix H]; exact (tu H).2) (by rw [ix H]; exact turned_le (hw.turns · |>.2) (fun _ => (pl ..).2) _)).imp_right fun y =>
    y _ (show x.point + 0 + 133 + 148 + 133 ≤ 547 by omega) (by rw [ix H]; exact tv H) (by rw [ix H]; exact ⟨(pl ..).2.trans (show _ ≤ (2 : ℚ) ^ (276 : ℕ) by norm_num), by simp [valueEntry]⟩)
  have two {a s t e} (H : Here B a s t e) {y : Dy} {f : ℕ → ℚ} (h : ∀ p < 64, ∀ j < 2, Here B a s t (update (update e pair p) side j) → y.val L (update (update e pair p) side j) = f (2 * p + j)) :
    (Dy.sums [pair, side] y).val L e = ∑ c ∈ range 128, f c := (total_here H pair rfl fun p m H => total_here H side rfl (h p m)).trans (sum_range_mul f 64 2).symm
  have far {a s t e} (H : Here B a s t e) {r} (p : 32 * e (keyspan B) + e Axis.key = r) : let c := 2 * e pair + e side
      (atKeys Z B i (keys Z B i)).val L e = source Z w (e Z.head) (nearest <| Q "turn_k" "k" a s r · c) ∧ (atKeys Z B i (values Z B i)).val L e = source Z w (e Z.head) (nearest <| P "v" a s r · c) := by
    obtain ⟨u, U⟩ := H.move (r := r) (by have := H.span C.ok; have := H.ok (keyspan B); have := H.ok Axis.key; simp at *; omega)
    have k (g) (m' : g < Z.sources) := have V := ((U.update Z.source (i := g) (by simp; omega)).update pair (H.ok pair)).update side (H.ok side)
      And.intro ((stored (kv V).1.1 (.head _) ⟨rfl, show 0 + turnedEntry.width ≤ 180 by decide⟩).trans (congrArg _ (tu V).2)) ((stored (kv V).2.1 (.tail _ (.head _))).trans (congrArg _ (tv V)))
    constructor <;> refine total_here H _ (Nat.sub_add_cancel s0) fun g m' G => ?_ <;> rw [val_mul, pk G.ok] <;>
      have := k g m' <;> simp [Site.value, Site.part, Dy.val_leaf, site, channel, U.card, U.slot, U.row] at this <;> simp [Site.read, Dy.val_leaf, keys, values, site, channel, H.card, H.slot, p, this, Q, o]
  replace qf {a s t e} (H : Here B a s t e) : let f name := ((queryWords Z B i).field name).val L e; let n := N a s t (e Z.head); let u := w "awake" [e Z.head]
      f "factor" = u * (2 ^ 193 / n :) ∧ f "under" = u * (2 ^ 193 % n :) ∧ f "over" = u * (n - 2 ^ 193 % n - 1 :) ∧ (f "reference" - u * 2 ^ 260) * 8 = u * R a s t (e Z.head) ∧ f "others" = u * (∑ j ∈ range (t - o a s t + 1), (top a s t (e Z.head) j : ℚ) - 1) := by
    have sp := H.start C.ok C.laid.admits (o := o a s t) rfl; have := Reach.is; have n := n1 a s t (e Z.head) (by omega); have f := qf [a, s, t, e Z.head]
    rcases (A e H.ok).2 with a0 | a0 <;> simp only [a0, if_true, one_ne_zero, if_false, one_mul, zero_mul] at f ⊢
    · simp only [queryWords, List.forall_mem_cons, show ∀ a b, spell (pack []) a b = 0 by simp [spell, pack]] at f; reals [queryWords, H.tok, f]; simp
    have r : (⌊R a s t (e Z.head) / 8⌋ : ℚ) * 8 = R a s t (e Z.head) := by simp [R, reference, mul_comm]
    have r' : -2 ^ 260 ≤ ⌊R a s t (e Z.head) / 8⌋ ∧ ⌊R a s t (e Z.head) / 8⌋ < 2 ^ 260 := by have := abs_le.1 (rf a s t (hd H.ok)); rw [Int.le_floor, Int.floor_lt]; push_cast; constructor <;> linarith
    obtain ⟨-, j, m, y⟩ := reference_is (Z := Z) (w := w) (X := Y a s t) (t := t - o a s t) (h := e Z.head)
    have b : Bits (top a s t (e Z.head)) (t - o a s t + 1) := fun _ _ => by simp only [top]; split <;> simp
    have := b.sum; have := (if_pos y).ge.trans (single_le_sum (fun j m => (b.le (mem_range.1 m)).1) (mem_range_succ_iff.2 m))
    have := Int.emod_nonneg (2 ^ 193) (b := N a s t (e Z.head)) (by omega); have := Int.emod_lt_of_pos (2 ^ 193) (b := N a s t (e Z.head)) (by omega)
    generalize hb : pack _ = p at f
    have z := spells_pack _ 0 fun j => (congrFun hb.symm _).trans (by rw [zero_add])
    simp only [Spells, Nat.reduceAdd] at z
    simp only [queryWords, List.forall_mem_cons, Nat.reduceMul, z.1 (Int.ediv_nonneg (by omega) (by omega)) (Int.ediv_lt_of_lt_mul (by omega) (by omega)), z.2.1 (by omega) (by omega), z.2.2.1 (by omega) (by omega),
      z.2.2.2.1 (by omega) (by omega), z.2.2.2.2.1 (by omega) (by omega)] at f
    reals [queryWords, H.tok, f, true_and]; push_cast; exact ⟨by linarith, rfl⟩
  dsimp only at qf
  have sv {e} (he : Ok e) {t k} (ht : t = 32 * tileRow (e (tile B)) + e pos) (hk : k = 32 * tileColumn (e (tile B)) + e Axis.key) :
      (later B).val L e = (if o (e B.card) (e B.slot) t ≤ k ∧ k ≤ t then 0 else 1) ∧ (scoreSum Z B i).val L e = G (e B.card) (e B.slot) t (e Z.head) k := by
    have tl := tile_of C.ok (he (tile B)); have : e pos ≤ 31 := he _; have ky : e Axis.key < 32 := Nat.lt_succ_of_le (he _)
    have lt : (later B).val L e = if o (e B.card) (e B.slot) t ≤ k ∧ k ≤ t then 0 else 1 := by
      rw [C.val _ _ later_names, val_hidden C.ok C.laid he C.tiles]; simp only [o, Batch.start, show t / 32 = tileRow (e (tile B)) by omega]; split_ifs <;> omega
    have H : Here B (e B.card) (e B.slot) t (update e B.span (tileRow (e (tile B)))) := ⟨he.update (by simp; omega), by simp, by simp, by simp [row, ht]⟩
    have a (y) := at_tile (x := y) C.toTiled H (k := tileColumn (e (tile B))) (by simpa [Ints.Near] using tl.2.2.symm) ky
    rw [show atKey B _ _ _ = update e B.span (tileRow (e (tile B))) by simp [atKey, ← tl.2.1, update_comm (show B.span ≠ tile B by simp [Batch.span, tile]), update_comm (show B.span ≠ Axis.key by simp [Batch.span, Axis.key])]] at a
    simp only [sums_cons, val_sum _ B.span, update_idem] at a
    refine ⟨lt, ?_⟩
    rw [scoreSum, val_sub, val_mul, val_mul, val_mul, val_sum, (a _).2, show Dy.val L _ (Dy.sums _ _) = (Dy.sums [B.span, keyspan B] (triangle B *
      Dy.sums [pair, side] ((queries Z B i).value * atKeys Z B i (keys Z B i)))).val L e by simp [triangle, datum, mul_sum, mul_assoc], sums_cons, sums_cons, val_sum, (a _).1,
      two (H.update (keyspan B) (by simp; omega)) (f := fun c => nearest (Q "turn_q" "q" _ _ t (e Z.head) c) * source Z w (e Z.head) (nearest <| Q "turn_k" "k" _ _ k · c)) fun _ _ _ _ U => by
        rw [val_mul, show (queries Z B i).value.val L _ = _ from stored (q U).1, (tu U).1, (far U (r := k) (by simp [hk])).1]; simp; rfl, val_sub, val_mul, aw H.ok, Dy.val_two, zpow_ofNat, Dy.val_ofNat, (qf H).2.2.2.1]
    reals [lt, G, raw]; rcases (A e he).2 with a0 | a0 <;> split <;> rename_i c <;> simp [a0, c] <;> ring
  have gl (a s t k) {h} (hh : h < Z.heads) : scoreEntry.Fits (G a s t h k) ¬((o a s t ≤ k ∧ k ≤ t) ∧ w "awake" [h] = 1) := by
    have := abs_le.1 (rl a s t k hh); have := abs_le.1 (rf a s t hh)
    refine ⟨show _ ≤ (2 : ℚ) ^ (278 : ℕ) from abs_le.2 (by simp only [G]; split <;> constructor <;> linarith), fun _ => if c : _ then .inr ?_ else .inl ⟨decide_eq_true c, rfl⟩⟩
    simp only [G, if_pos c, sc _ _ _ _ _ c.1, sub_nonneg]; exact reference_is.1 _ (by omega)
  replace so {e} (he : Ok e) := so e (scoreSum Z B i) le_rfl (by rw [tiled, vals_each]; exact (sv he rfl rfl).2) (by rw [tiled, vals_each]; exact gl _ _ _ _ (hd he))
  have mk {e} (he : Ok e) : ((scores Z B i).part "masked").val L e = 1 - w "awake" [e Z.head] * (1 - (later B).val L e) := ((so he).2.2.2 rfl).trans (by rw [(sv he rfl rfl).1, tiled, vals_each]; rcases (A e he).2 with a0 | a0 <;> simp [a0]; split_ifs <;> first | rfl | omega)
  have entry {a s t e} (H : Here B a s t e) (k) (hk : Ints.Near (e B.span) k) (j) (hj : j < 32) : let U := o a s t ≤ 32 * k + j ∧ 32 * k + j ≤ t
      (scores Z B i).value.val L (update (atKey B e k j) (keyspan B) k) = (if U then w "awake" [e Z.head] * weight Z w (Y a s t) (t - o a s t) (e Z.head) (32 * k + j - o a s t) else 0) ∧
      ((scores Z B i).part "highest").val L (atKey B e k j) = if U then w "awake" [e Z.head] * (top a s t (e Z.head) (32 * k + j - o a s t) : ℚ) else 0 := by
    have K := H.atKey C.ok hk hj; have sp := H.span C.ok; have tl := tile_le C.ok sp.1 hk.2 hk.1; have ok : (scores Z B i).entry.ok := (entries_ok scoreEntry (by simp [entries])).1
    obtain ⟨l, -, v, y⟩ := Site.loose (s := scores Z B i) ok le_rfl (so K.ok).1
    have m := mk K.ok; have d := l.decay rfl ok; have z := sv K.ok (t := t) (k := 32 * k + j) (by simp [atKey, tl, sp]) (by simp [atKey, tl])
    rw [K.card, K.slot, show atKey B e k j Z.head = e Z.head by simp [atKey]] at z
    rw [(y rfl).2, z.1, show atKey B e k j Z.head = e Z.head by simp [atKey]] at m
    rw [show Dy.val L (update _ _ k) _ = (scores Z B i).value.val L (atKey B e k j) by simp [Site.value, Site.part, Dy.val_leaf, scores, site, tiled], v (.head _), (y rfl).1]
    rcases (A e H.ok).2 with a0 | a0 <;> simp only [a0, zero_mul, one_mul, sub_zero, sub_sub_cancel, Int.cast_inj, Int.cast_eq_one] at m ⊢
    · simp only [m, one_ne_zero, false_and, or_false, true_and] at d; simp [d]
    by_cases c : o a s t ≤ 32 * k + j ∧ 32 * k + j ≤ t <;> simp only [m, z.2, G, a0, c, and_true, if_true, if_false, zero_ne_one, one_ne_zero, false_and, false_or, or_false, true_and] at d ⊢; swap; · simp [d]
    rw [sc _ _ _ _ _ c] at d; exact ⟨d.2.1, congrArg _ d.2.2⟩
  have sums {a s t e} (H : Here B a s t e) (y : Dy) (v : ℕ → ℚ) (h : ∀ k j, Here B a s t (update (atKey B e k j) (keyspan B) k) → y.val L (update (atKey B e k j) (keyspan B) k) = v (32 * k + j)) :
      (Dy.sums [tile B, keyspan B, Axis.key] (shares Z B i * y)).val L e = w "awake" [e Z.head] * (mean Z w (Y a s t) (t - o a s t) (e Z.head) * ∑ j ∈ range (t - o a s t + 1), weight Z w (Y a s t) (t - o a s t) (e Z.head) j * v (o a s t + j)) := by
    have sp := H.start C.ok C.laid.admits (o := o a s t) rfl; have := Reach.is; have := H.span C.ok
    rw [mul_sum, mul_sum, ← seen C.toTiled H (Nat.add_sub_cancel' le).symm sp.1 (x := (scores Z B i).value * ((queryWords Z B i).field "factor" * (.two (-38) * y))) fun k m j m' => ?_]
    · simp only [shares, sums_cons, sums_nil, val_sum, val_mul, mul_assoc]
    have K := (H.atKey C.ok m m').update (keyspan B) (i := k) (by have : k ≤ e B.span := m.2; simp; omega)
    rw [val_mul, val_mul, val_mul, (entry H k m j m').1, (qf K).1, h k j K, n2 a s t _ (by omega)]; split; swap; · simp
    next c => rcases (A e H.ok).2 with a0 | a0 <;> simp [atKey, c.1, a0]; ring
  have mv {a s t e} (H : Here B a s t e) : _ = M a s t (e Z.head) (2 * e pair + e side) := sums H (atKeys Z B i (values Z B i)) (fun r => source Z w (e Z.head) (nearest <| P "v" a s r · (2 * e pair + e side))) fun k j K =>
    (far K (r := 32 * k + j) (by simp [atKey])).2.trans (by simp [atKey])
  replace mx {a s t e} (H : Here B a s t e) := mx e _ le_rfl (by rw [ix H]; exact mv H) (by
    have sp := H.start C.ok C.laid.admits (o := o a s t) rfl; have := Reach.is
    rw [ix H]; exact ⟨(mul_le (A := 1) (by rcases (A e H.ok).2 with a0 | a0 <;> simp [a0]) (n3 a s t _ (by omega) _ fun _ => hw.source (hd H.ok) fun _ => (nearest_short _).2)).trans (show _ ≤ (2 : ℚ) ^ (148 : ℕ) by norm_num), by simp [mixedEntry]⟩)
  intro U m e he; revert U
  have H := here (B := B) he; have q := q H; have kv := kv H; have so := so he; have mx := mx H
  simp only [headRules, headPlates, headMore, List.take, attentionRules, attentionPlates, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨n e he, qw _ W C.long words_in.2.1 e he, mx.1, exactly_of ?_, both_of q.1 (exactly_of nofun), both_of kv.1.1 kv.2.1, both_of so.1 (exactly_of (by simp [mk he, aw he])),
    q.2.1, both_of kv.1.2.1 kv.2.2.1, so.2.1, Site.hashed_of mx.2, q.tights, kv.1.tights, kv.2.tights, so.tights, exactly_of (by have := (qf H).2.2.2.1; rcases (A e he).2 with a0 | a0 <;> simp only [List.forall_mem_singleton, val_sub, val_mul, aw he, a0] at this ⊢ <;> linarith), nofun⟩
  have sp := H.start C.ok C.laid.admits (o := o _ _ _) rfl; have := Reach.is; have s1 := sums H 1 1 fun _ _ _ => Dy.val_one
  rw [show Dy.val L e _ = (Dy.sums [tile B, keyspan B, Axis.key] (shares Z B i)).val L e by simp, n2 _ _ _ _ (by omega)] at s1
  have z := congrArg (Int.cast (R := ℚ)) (Int.mul_ediv_add_emod (2 ^ 193) (N (e B.card) (e B.slot) (row B e) (e Z.head)))
  simp only [List.forall_mem_cons, val_sub, val_add, val_mul, Dy.val_two, Dy.val_one, qs H, tm H "q" Z.head (by simp [shapes]) (by simp), tm H "k" Z.source (by simp [shapes]) (by simp), pk he, aw he, (A e he).1, ← mul_sum, qf H, s1, Pi.one_apply, mul_one,
    n0 (e B.card) (e B.slot) (row B e) _ (by omega), C.weights ("sources", each [Z.head, Z.source]) (by simp [shapes]) e he, in_row C.toTiled H (Nat.add_sub_cancel' le).symm sp.1 (f := (_ * top _ _ _ _ ·)) fun k m j m' => (entry H k m j m').2,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_pow, Int.cast_ofNat, zpow_ofNat] at z ⊢
  rcases (A e he).2 with a0 | a0 <;> rw [a0] <;> exact ⟨sub_self _, sub_self _, by simp, by ring, by linarith, by linarith, sub_self _, nofun⟩
end KL.Bf16.Mix
