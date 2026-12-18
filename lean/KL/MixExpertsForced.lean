-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixExpertsForced.lean: the experts' format gives what their rules need, and the rules force the update. -/
import KL.MixExpertsVals
set_option exponentiation.threshold 1100
namespace KL.Bf16.Mix.Experts
open Finset Function Spec Nemotron Dy
open Ints (Here)
variable {E : Experts} {W L : World} {e : Env} {B : Batch} {Z : Frame} {a s t i : ℕ} {S : Starts} {w : Layer} {x : Dy} {X : ℕ → ℚ}

theorem added_is [Reach] (C : Token E Z B S W L i w x a s t X) (H : Here B a s t e) (h : ∀ e, Here B a s t e → (E.totals B i).value.val L e = E.gathered Z w X (e E.entry) ∧ (E.commons B i).value.val L e = common Z w X (32 * e E.band + e inch))
    (l : (exactly [lift i - weights i "lift" (each [inch])]).Hold L) :
    (E.updateEx Z B i).val L e = E.added Z w X (e Z.d) := (val_add ..).trans (congrArg₂ _
  (total_here H _ (Nat.sub_add_cancel C.fine.2.1.1) fun k _ G => by rw [val_mul, (h _ G).1, C.mine ("latent_out", _) (by listed) _ G.ok]; simp)
  (by
    have n := C.fine.2.2.2
    rw [line, mul_sum, show E.shared = E.shared / 32 * 32 by omega, sum_range_mul]
    exact total_here H _ (by simp; omega) fun k _ G => total_here G _ rfl fun j m G => by
      rw [List.foldr_nil, val_mul, val_mul, (h _ G).2, sub_eq_zero.1 ((val_sub ..).symm.trans (zeros (l _ G.ok) _ (.head _))), C.mine ("lift", _) (by listed) _ G.ok, C.mine ("shared_down", _) (by listed) _ G.ok]
      simp [fellows, C.fit.2.2.2.2 j m]; ring))
theorem forces [Reach] (ok : E.ok) (G : (E.part Z).Ground Z B "norm2" "numbers2" S W L i w x) (h : ∀ R ∈ E.rules Z B i x, R.Hold L) (hx : ∀ e, Here B a s t e → x.val L e = X (e Z.d)) (H : Here B a s t e) :
    (E.updateEx Z B i).val L e = E.added Z w X (e Z.d) := by
  simp only [rules, List.forall_mem_cons] at h
  obtain ⟨tw, ow, hb, sc, rk, sh, ro, co, sq, tt, z, lf, -⟩ := h
  have C : Token E Z B S W L i w x a s t X := ⟨G, ok, hx, fun e he => by rw [sub_eq_zero.1 ((val_sub ..).symm.trans (zeros (z e he) _ (.head _))), G.mine ("live", _) (by listed) e he]; simp⟩
  have n := ok.1; have pp (p) (m : p < E.chosen) := H.update E.pick (i := p) (by simp; omega)
  obtain ⟨c, P⟩ : ∃ c, Hot E L i a s t c := by
    choose! c l P using fun p (m : p < E.chosen) => Bits.one_hot (n := E.pool) (b := fun k => L ⟨.cell, i, "picks"⟩ [0, a, s, t, p, k]) (fun k l => by
      simpa [picks, Cell.bits, H.card, H.slot, H.row] using (hb _ ((pp p m).update E.member (i := k) (by simp; omega)).ok).plain.bits _ (.head _) 0 one_pos) (by
      have := zeros (z _ (pp p m).ok) _ (.tail _ (.head _))
      rw [val_sub, total_here (pp p m) _ (Nat.sub_add_cancel (by omega)) (f := fun k => L ⟨.cell, i, "picks"⟩ [0, a, s, t, p, k]) (fun k _ _ => by simp [hot, picks, Cell.bits, H.card, H.slot, H.row]), Dy.val_one, sub_eq_zero] at this
      exact_mod_cast this)
    exact ⟨c, fun p m => ⟨l p m, P p m⟩⟩
  have sv e (H : Here B a s t e) : (E.scores B i).value.val L e = E.scored Z w X (e E.seat) := (Bf16.scored (sc e H.ok) (by listed)).trans (congrArg _ (C.score_is H))
  generalize hy : (field L i "rank" [a, s, t] "edge" / 2 ^ 175 - 2 ^ 131 : ℚ) = y
  have R {e} (H : Here B a s t e) := C.ranking_is H P (g := E.ranked Z w X y) (ρ := fun j p => nearest (if j = 0 ∧ p < E.chosen then w "scale" [p] * field L i "rank" [a, s, t] "factor" * field L i "pick" [a, s, t, p] "score" / 2 ^ 199 else 0)) fun e H => ⟨sv e H, by have := (signed (rk e H.ok) (by listed)).symm; rwa [C.rank_is H, sv e H, hy] at this,
    (stored (sh e H.ok) (by listed)).trans (congrArg _ (C.share_is H))⟩
  replace R {e} (H : Here B a s t e) := (R H ▸ List.forall_mem_map (P := (· = 0)) |>.2 (zeros (z e H.ok)) :)
  have r := Words.range tw H.ok (by simp [rankWords]) (by simp [rankWords]) C.both Token.has.2.1
  have r' p m := Words.range ow (pp p m).ok (by simp [pickWords]) (by simp [pickWords]) C.both Token.has.2.2
  have la := Words.field_is tw H.ok (by simp [rankWords]) (by simp [rankWords]) C.both Token.has.2.1 ("last", 32, 32) (by listed) (by simp [rankWords])
  have bits := Words.bits tw H.ok (by simp [rankWords]) (by simp [rankWords])
  have R' p m := R (pp p m); replace R := R H
  simp only [List.forall_mem_cons, update_self, sub_eq_zero, true_and] at R R'
  obtain ⟨-, -, y1, y2, y3, y4, -, y5, y6, y7, -⟩ := R
  obtain ⟨m, hm, one⟩ := Bits.one_hot (fun k l => bits (1024 + k) (show _ < 5120 by omega)) (Int.cast_eq_one.1 y1)
  replace la := la.trans ((sum_congr rfl fun _ _ => mul_comm ..).trans (sum_hot hm one (2 ^ ·)))
  simp only [rankWords, pickWords, H.tok, fun p m => (pp p m).tok [E.pick], List.forall_mem_cons, List.map, update_self, Nat.reduceAdd, Nat.reduceLeDiff, forall_const, le_refl] at r r' la
  replace r' p (m : p < E.chosen) : 0 ≤ field L i "pick" [a, s, t, p] "rise" ∧ 0 ≤ field L i "pick" [a, s, t, p] "seat" := by have := r' p m; rw [(pp p m).tok] at this; simpa [field] using And.intro this.2.2.1.1 this.2.2.2.1.1
  obtain ⟨-, -, -, r1, r2, -, r3, r4, r5, -⟩ := r
  rw [show field _ _ _ _ "last" = _ from la] at y2 y3 y4
  obtain ⟨k, lv⟩ := Fit.count C.fit ok
  have up (p) (l : p + 1 < E.count w) : c p < c (p + 1) := by
    have := (R' (p + 1) (by omega)).1; rw [if_neg (by omega), (lv _ (by omega)).1, if_pos l, Nat.add_sub_cancel] at this; have u := Int.cast_nonneg (R := ℚ) (r' (p + 1) (by omega)).1; qify; linarith
  have zb : ∀ n, Bits (fun j => if E.ranked Z w X y j = 0 then 1 else 0) n := fun _ _ _ => by dsimp only; split <;> simp
  rw [← Int.cast_one, ← Int.cast_add, ← Int.cast_add, Int.cast_inj] at y2; rw [← Int.cast_one (R := ℚ), ← Int.cast_two (R := ℚ), ← Int.cast_mul, ← Int.cast_add, ← Int.cast_mul, ← Int.cast_sub, Int.cast_inj] at y3
  have lo : field L i "rank" [a, s, t] "lower" < 2 ^ m := by have := r4.1; unfold field at *; omega
  obtain ⟨u, hu⟩ : ∃ u, E.seat.top + 1 = m + 1 + u := Nat.exists_eq_add_of_le (by_contra fun q => by
    have := ((zb _).spell 0 (E.seat.top + 1) le_rfl).2; have := two_pow_le (show E.seat.top + 1 ≤ m by omega); have := mul_nonneg (two_pow_pos m).le r5.1; have := r3.1; unfold field at *; linarith)
  rw [hu, add_assoc, spell_add, spell_add, spell_one, sub_eq_iff_eq_add'] at y3
  have f := (zb _).floor y3.symm le_rfl; rw [Int.add_mul_ediv_left _ _ (two_pow_pos m).ne', Int.ediv_eq_zero_of_lt r3.1 lo, zero_add, zero_add] at f
  rw [zero_add, ← f, add_left_inj] at y3
  have tk : (range (E.count w)).image c = upTo E.pool (key Z w X) y m := by
    rw [across k.2 up (2 ^ ·) fun p l => by
      have := (R' p l).2.1; have u := Int.cast_nonneg (R := ℚ) (r' p l).2; have v := (P p l).1; rw [(lv p l).1] at this ⊢; split_ifs at this ⊢; · simp
      rw [show c p = E.pool - 1 by have : E.pool ≤ c p + 1 := (by qify; linarith); omega]; simp, ← y3] at y4
    refine powers_inj (.trans ?_ (ranked_upTo y m ▸ spell_ranks (by omega) (by_contra fun q => by rw [if_neg q] at f; omega)))
    push_cast at y4; qify; linarith
  replace tk : _ = E.taken Z w X := tk.trans (leading_eq (by rw [← tk, card_image_of_injOn (rising up), card_range])).symm
  have so p (l : p < E.chosen) : (field L i "pick" [a, s, t, p] "score" : ℚ) = score Z w X (c p) * 2 ^ 175 := by rw [← ((ranked_is y _).1 (P p l).1).1, ← (R' p l).2.2.2.2.2.2.1]; simp
  rw [across k.2 up (score Z w X · * 2 ^ 175) fun p l => by rw [so p l, (lv p l).1]; simp, tk, ← sum_mul] at y5
  have fa : (field L i "rank" [a, s, t] "factor" : ℚ) = E.factor Z w X * 2 ^ 24 := by
    have u := Int.cast_nonneg (R := ℚ) r1.1; have v := Int.cast_nonneg (R := ℚ) r2.1; unfold field at *
    have p : 0 < ∑ c ∈ E.taken Z w X, score Z w X c + 1 / 2 ^ 66 := by linarith
    rw [sub_eq_iff_eq_add] at y5; rw [y5] at y6 y7
    rw [factor, div_mul_cancel₀ _ (by positivity)]; exact congrArg _ (Int.floor_eq_iff.2 ⟨(le_div_iff₀ p).2 (by linarith), (div_lt_iff₀ p).2 (by linarith)⟩).symm
  have rv e (H : Here B a s t e) : (E.rows B i).value.val L e = row Z w X (e E.entry) := (stored (ro e H.ok) (by listed)).trans (by rw [C.times_is H "latent_in" _, vals_each]; rfl)
  refine added_is C H (l := lf) fun e H => ⟨(stored (tt e H.ok) (by listed)).trans (congrArg _ ?_), (squared (co e H.ok) (by listed)).trans (by rw [C.times_is H "shared_up" _]; simp [fellows, common])⟩
  rw [C.total_is H P (q := fun p n => square (E.rise Z w X (c p) n)) fun e H => (squared (sq e H.ok) (by listed)).trans (congrArg _ (C.rise_is H P rv)), ← tk]
  refine across k.2 up _ fun p l => ?_
  rw [(R' p l).2.2.2.2.2.2.2.2.2.2.1, if_pos l, (lv p l).2, fa, so p l]; split_ifs
  exacts [congrArg (nearest · * _) (by ring), by simp [show nearest 0 = 0 by have := nearest_le le_rfl; linarith]]
theorem fits {T : Tensors} (h : ∀ q ∈ (E.part Z).sets i, q.Holds T) (o : (E.once i).Passes [] T) (same : ∀ q ∈ E.shapes Z, ∀ e, Ok e → w q.1 (vals e q.2) = numbers T i q.1 (vals e q.2)) : E.Fit w := by
  obtain ⟨W, -, rfl, o⟩ := o
  have U : Among.Holds ⟨i, "live", each [turn], 0, 1, 0⟩ W.weights := h _ (List.mem_of_getElem? (i := 8) rfl); have V : Among.Holds ⟨i, "scale", each [turn], 0, 2 ^ 56 - 1, 64⟩ W.weights := h _ (List.mem_of_getElem? (i := 9) rfl)
  have Y : Among.Holds ⟨i, "lift", each [inch], 0, 2 ^ 56 - 1, 64⟩ W.weights := h _ (List.mem_of_getElem? (i := 10) rfl)
  have qq (p) (m : p < 32) := ok_zero.update (v := inch) (Nat.le_of_lt_succ m)
  choose! y y0 y1 y2 using fun p (m : p < 32) => counted_val Y (qq p m) (by simp)
  have ly p (m : p < 32) : w "lift" [p] = y p / 2 ^ 64 := by simpa using (same ("lift", _) (by listed) _ (qq p m)).trans (y0 p m)
  have pp (p) (m : p < 32) := ok_zero.update (v := turn) (Nat.le_of_lt_succ m)
  choose! u u0 u1 u2 using fun p (m : p < 32) => counted_val U (pp p m) (by simp)
  choose! v v0 v1 v2 using fun p (m : p < 32) => counted_val V (pp p m) (by simp)
  dsimp only at u0 u1 u2 v0 v1 v2 y1 y2
  have z (key n) (e) : (Whole.counted i key [.num 0] n).val W e = (Whole.counted i key (each [turn]) n).val W (update (fun _ => 0) turn 0) := by simp [Whole.counted]
  have l p (m : p < 32) : w "live" [p] = u p ∧ w "scale" [p] = v p / 2 ^ 64 := ⟨by simpa using (same ("live", _) (by listed) _ (pp p m)).trans (u0 p m), by simpa using (same ("scale", _) (by listed) _ (pp p m)).trans (v0 p m)⟩
  have b : Bits u 32 := fun p m => by have := u1 p m; omega
  have r := (o _ ok_zero).zero; simp only [once, List.forall_mem_cons, Ex.val_sub, Ex.val_mul, Ex.val_sum, z, Ex.val_one, turn_top, Nat.reduceAdd] at r
  have s1 := Int.ModEq.sum (s := range 32) fun p m => u2 p (mem_range.1 m); have := b.sum; push_cast at this
  have s2 := Int.ModEq.sum (s := range 32) fun p m => (u2 p (mem_range.1 m)).mul_left (2 * p + 1)
  rw [sum_congr rfl fun p m => by rw [show Ex.val W (.upTo ..) _ = 2 * p + 1 by simp [Ends.Model.is, mem_range.1 m]],
    sum_congr (f := fun p => Ex.val W (.upTo ..) _ * _) rfl fun p m => by rw [show Ex.val W (.upTo ..) _ = (if p = 0 then 1 else 0) - if E.chosen ≤ p then 1 else 0 by simp [Ends.Model.is, mem_range.1 m]]] at r
  have t := abs_le.1 (abs_sum_le (n := 32) (f := fun p => (2 * p + 1) * u p) (A := 64) fun p m => by rcases b p m with c | c <;> simp [c, abs_le]; omega)
  have q : 0 ≤ (∑ p ∈ range 32, u p) * ∑ p ∈ range 32, u p ∧ (∑ p ∈ range 32, u p) * ∑ p ∈ range 32, u p ≤ 1024 := by constructor <;> nlinarith
  obtain ⟨k, -, f⟩ := (first_ones b).2 (by have := zero_of_le (r.1.add (s2.sub (s1.mul s1)).dvd) (by omega) (by omega); rw [sq]; omega)
  have k0 : u 0 = 1 := by
    have s3 := Int.ModEq.sum (s := range 32) fun p m => (u2 p (mem_range.1 m)).mul_left ((if p = 0 then 1 else 0) - if E.chosen ≤ p then 1 else 0)
    have b' : Bits (fun p => if E.chosen ≤ p then u p else 0) 32 := fun p m => by have := b p m; dsimp only; omega
    have x := r.2.1.add s3.dvd; have := b'.sum; have := b 0 (by omega)
    rw [sub_add_sub_cancel'] at x; simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, Nat.ofNat_pos, if_true] at x
    have := zero_of_le x (by omega) (by omega); omega
  have v1' := v1 0 (by omega)
  refine ⟨⟨k, by_contra fun q => by rw [f 0 (by omega), if_neg q] at k0; omega, fun p m => ⟨by rw [(l p m).1, f p m]; simp, ?_⟩⟩, ?_, fun c m j n => ?_, ⟨⟨_, ly 0 (by omega)⟩, ?_⟩, fun p m => ?_⟩; rotate_right 2
  · have := y1 0 (by omega); rw [ly 0 (by omega), abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; norm_cast; omega
  · have r := (o _ (qq p m)).zero _ (List.mem_of_getElem? (i := 3) rfl)
    rw [Ex.val_sub, show (Whole.counted i "lift" [.num 0] 64).val W _ = (Whole.counted i "lift" (each [inch]) 64).val W (update (fun _ => 0) inch 0) by simp [Whole.counted]] at r
    have := y1 p m; have := y1 0 (by omega); have := zero_of_le (r.add ((y2 p m).sub (y2 0 (by omega))).dvd) (by omega) (by omega)
    rw [ly p m, ly 0 (by omega), show y p = y 0 by omega]
  · have r := (o _ (pp p m)).zero _ (.tail _ (.tail _ (.head _))); rw [Ex.val_sub, Ex.val_mul, z] at r
    have y := r.add ((v2 p m).sub ((u2 p m).mul (v2 0 (by omega)))).dvd; have := v1 p m
    rw [(l p m).1, (l p m).2, (l 0 (by omega)).2, show v p = u p * v 0 by rcases b p m with c | c <;> rw [c] at y ⊢ <;> have := zero_of_le y (by omega) (by omega) <;> omega]; push_cast; ring
  · rw [(l 0 (by omega)).2, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; norm_cast; omega
  have g := (ok_zero.update (v := E.member) (Nat.le_sub_one_of_lt m)).update (v := piece) (Nat.le_of_lt_succ n)
  have := (h _ (List.mem_of_getElem? (i := 7) rfl)).number g; have y := same ("bonus", _) (by listed) _ g
  simp [part, span] at this y; rw [y, abs_le]; constructor <;> linarith [this.1, this.2]
/-- **The experts pay their debt for soundness.** -/
theorem forced (ok : E.ok) : (E.part Z).Forced Z B "norm2" "numbers2" where
  fits _ _ _ := fits
  tabs D F := by
    simp only [part, hashed, List.forall_mem_cons, List.map]
    refine ⟨?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact Site.coded_one (List.mem_append_left _ (by listed)) (by decide +kernel)
  plates := by
    simp only [part, List.forall_mem_cons, List.map]
    refine ⟨?_, ?_, nofun⟩ <;> exact (single_one (X' := 0) (by listed) (by decide +kernel) (absurd · (by decide))).wide
  forces := fun _ _ _ _ _ _ _ _ _ τ _ G h _ hx _ H => forces ok G (fun _ => h.of_all) (hx τ le_rfl) H
end KL.Bf16.Mix.Experts
