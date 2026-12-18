-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarBounds.lean: the bounding rules keep the labels in their ranges. -/
import KL.FarLabels
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Nemotron Bf16
open Nemotron.Axis (keyspan)
variable {P : Setting} {Z : Frame} {B : Seats} {Y : Plan} {i j : ℕ} {W : World} {e : Env} {Q R : List ℕ → States} {s : Site} {v : Var}

theorem mem_else {α} {c : Prop} [Decidable c] {x : α} {l l' : List α} (h : ¬c) (m : x ∈ l') : x ∈ if c then l else l' := by rwa [if_neg h]
theorem channel_at (hs : s.table.ixs = tok B.toBatch [] ++ channel v) (hv : v.name = 7 ∨ v.name = 13) (a b) : vals (update (update e pair a) side b) s.table.ixs = vals e (tok B.toBatch [v]) ++ [2 * a + b] := by
  rcases hv with h | h <;> simp [hs, channel, h]
theorem Reads.entry (h : Reads P W i s Q) (hs : s.table.ixs = tok B.toBatch [] ++ channel v) (hv : v.name = 7 ∨ v.name = 13) (he : Ok e) {c} (hc : c < 128) :
    let l := vals e (tok B.toBatch [v]) ++ [c]; Hots P W i s.table.table.key l (Q l).h (Q l).l (Q l).p (Q l).r := by
  have := h _ ((he.update (v := pair) (i := c / 2) (by simp; omega)).update (v := side) (i := c % 2) (by simp; omega))
  rwa [channel_at hs hv, Nat.div_add_mod] at this
def States.square (x : States) (floor : ℕ) : ℤ := 4 ^ (x.r - floor) * (x.h % 8 + 9) ^ 2
theorem States.sq_le (t : P.total = false) (x : States) (hl : x.l < 16) (floor) : x.number P ^ 2 ≤ 256 * 4 ^ floor * x.square floor := by
  have a : P.sign x.h ^ 2 ≤ 1 := by rcases sign_cases P x.h with k | k | k <;> simp [k]
  have b : (128 + (16 * P.upper x.h + x.l : ℕ) : ℤ) ^ 2 ≤ (16 * (x.h % 8 + 9)) ^ 2 := pow_le_pow_left₀ (by positivity) (by simp only [Setting.upper, t, Bool.false_eq_true, if_false]; omega) 2
  have c : ((2 : ℤ) ^ P.order x.p x.r) ^ 2 ≤ 4 ^ floor * 4 ^ (x.r - floor) := by
    rw [← pow_add, ← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by simp only [Setting.order, t, Bool.false_eq_true, if_false]; omega)
  rw [number, mul_pow, mul_pow, square]
  refine (mul_le_mul (mul_le_mul a b (sq_nonneg _) zero_le_one) c (sq_nonneg _) (mul_nonneg zero_le_one (sq_nonneg _))).trans_eq ?_
  rw [mul_pow]; ring
theorem square_val (t : P.total = false) (small : ∀ i key l, 2 * |W ⟨.cell, i, key⟩ l| < prime) (h : Reads P W i s Q) (hs : s.table.ixs = tok B.toBatch [] ++ channel v) (hv : v.name = 7 ∨ v.name = 13) {floor} (hf : 12 ≤ floor) {N : Rules}
    (H : N.Hold W) (m : squares i s floor ⊆ N.zero) (he : Ok e) : let x := ∑ c ∈ range 128, (Q (vals e (tok B.toBatch [v]) ++ [c])).square floor; (square i s).val W e = x ∧ 0 ≤ x ∧ x ≤ 2 ^ 45 := by
  have le (c) (hc : c < 128) : let x := Q (vals e (tok B.toBatch [v]) ++ [c]); (0 : ℤ) < 4 ^ (x.r - floor) ∧ (4 : ℤ) ^ (x.r - floor) ≤ 4 ^ 15 ∧ ((x.h : ℤ) % 8 + 9) ^ 2 ≤ 16 ^ 2 := by
    have := (h.entry hs hv he hc).sizes.2.2.1; simp only [Setting.order, t] at this
    exact ⟨by positivity, pow_le_pow_right₀ (by norm_num) (by simp at this ⊢; omega), pow_le_pow_left₀ (by omega) (by omega) 2⟩
  refine ⟨?_, sum_nonneg fun _ _ => by unfold States.square; positivity, (le_abs_self _).trans ((abs_sum_le (A := 4 ^ 15 * 16 ^ 2) fun c m => ?_).trans (by norm_num))⟩; swap
  · have := le c m; exact abs_mul_le ((abs_of_pos this.1).trans_le this.2.1) ((abs_of_nonneg (sq_nonneg _)).trans_le this.2.2)
  rw [show 128 = 64 * 2 from rfl, sum_range_mul]
  refine sum_congr rfl fun a ma => sum_congr rfl fun b mb => ?_
  have ma := mem_range.1 ma; have mb := mem_range.1 mb
  have o := (he.update (v := pair) (Nat.le_of_lt_succ ma)).update (v := side) (Nat.le_of_lt_succ mb)
  have c := h _ o; have q := le (2 * a + b) (by simp at ma mb; omega); have r := c.rank; have u := c.high
  rw [← channel_at hs hv] at q ⊢; simp only [Setting.code, t, Bool.false_eq_true, if_false, First.code] at r u
  have k1 := stored_is small H o (m (.head _)) ((Lin.val_ex ..).trans (by simpa [First.scale, codes, Cell.bits] using r.pick _)) ((abs_of_pos q.1).trans_le (q.2.1.trans (by norm_num)))
  have k2 := stored_is small H o (m (.tail _ (.head _))) ((Lin.val_ex ..).trans (by simpa [First.top, codes, Cell.bits] using u.pick _)) ((abs_of_nonneg (sq_nonneg _)).trans_le (q.2.2.trans (by norm_num)))
  exact congrArg₂ (· * ·) k1 k2
def reachAt (W : World) (i : ℕ) (l : List ℕ) (k : ℕ) : ℤ := W ⟨.cell, i, "keys"⟩ (k :: l)
variable (ok : P.ok Z B) (he : Ok e) (K : Known P B Y W) (N : (bounding P Z B i).Hold W) (t : P.total = false)
include N t in
theorem reach_bits (he : Ok e) : Bits (reachAt W i (vals e (tok B.toBatch [Z.source]))) 76 := (N e he).bits (reaches Z B i, 76) (.tail _ (by rw [t]; exact .tail _ (.head _)))
include ok he K N t
theorem same_at (a : B.admits Y) {first n} (hn : first + n ≤ 76 ∧ n ≤ 34) (m : sameInRequest Z B i first n ∈ (bounding P Z B i).zero) : let f := B.request Y (e B.card) (e B.slot)
    spell (reachAt W i (vals e (tok B.toBatch [Z.source]))) first n = spell (reachAt W i [B.cardOf f, B.slotOf f, 0, e Z.source]) first n := by
  intro f
  have r := rows_lt ok he; have o := ok.2.1; have s0 := o.2.2.1
  have hf : f < B.count := (Seats.owner_le a (o.number_lt r.2.2.1 r.2.2.2.1)).1.trans_lt (o.number_lt r.2.2.1 r.2.2.2.1)
  have st := o.seat_lt hf
  have z := (N e he).zero _ m
  have lt {a s} (ha : a < B.cards) (hs : s < B.slots) : B.slots * a + s < B.count := by unfold Seats.count; nlinarith
  simp only [sameInRequest, Ex.val_sub, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, keyCard_top, keySlot_top, Nat.sub_add_cancel s0, Nat.sub_add_cancel o.1] at z
  rw [sum_congr rfl fun a ha => (sum_congr rfl (g := fun s => if B.seat f = B.slots * a + s then spell (reachAt W i [a, s, 0, e Z.source]) first n else 0) fun s hs => by
    have := K.first _ (lt r.2.2.1 r.2.2.2.1) _ (lt (mem_range.1 ha) (mem_range.1 hs))
    rw [Nat.mul_add_div s0, Nat.mul_add_mod, Nat.div_eq_of_lt r.2.2.2.1, Nat.mod_eq_of_lt r.2.2.2.1] at this
    simp [Batch.slot, Nat.sub_add_cancel s0, reaches, Cell.bits, eq_comm (a := B.seat f)]; simp only [Batch.slot] at this; rw [this]; simp [truth, f, Batch.slot]; unfold Cell.bits reachAt; simp).trans (sum_cut s0 _), sum_ite_eq', if_pos (show B.seat f / B.slots ∈ _ from mem_range.2 st.1)] at z
  have u := (reach_bits N t he).spell first n hn.1
  have b := (reach_bits N t ((((he.update (v := B.card) (Nat.le_sub_one_of_lt st.1)).update (v := B.slot) (Nat.le_sub_one_of_lt st.2)).update (v := B.span) (Nat.zero_le _)).update (v := pos) (Nat.zero_le _))).spell first n hn.1
  have := two_pow_le hn.2
  simp [row] at b
  exact sub_eq_zero.1 (zero_of_le (by rw [Cell.val_number] at z; exact z) (by omega) (by omega))
omit t
theorem tame (a : B.admits Y) (hQ : Reads P W i (queries Z B i) Q) (hR : Reads P W i (keys Z B i) R) {g} (hg : g < Z.sources) (one : ∀ k < Z.sources, onAt W i (e B.card) (e Z.head) k = if k = g then 1 else 0) (G : Open P Z B Y W i e) :
    let row := vals e (tok B.toBatch [Z.head]); let key := vals e (keyIx B) ++ [g]; Tame P ((rows Z B i).bits W e) (coarseOf P Q R row key) (fineOf P Q R row key) (truth (Later P B e)) := by
  intro row key
  have o := he.update (v := Z.source) (Nat.le_sub_one_of_lt hg); have ko := atKey_ok (B := B) o
  have ek : vals (atKey B (update e Z.source g)) (tok B.toBatch [Z.source]) = key := by simp [key, keyIx, -vals_tok]
  have q (c) (m : c < 128) := (hQ.entry (v := Z.head) rfl (.inl rfl) he m).sizes
  have k (c) (m : c < 128) := (hR.entry (v := Z.source) rfl (.inr rfl) ko m).sizes
  rw [ek] at k
  refine ⟨truth_bit _, ?_, fun t => ?_, fun t => ⟨(N e he).bits (rows Z B i, 258) (.tail _ (by rw [t]; exact .head _)), fun l m => ?_, ?_⟩⟩
  · have := dot_step (P := P) (Q := Q) (R := R) (row := row) (key := key) 64 (if P.total then -277 else -51) 7 (by norm_num)
    unfold fineOf coarseOf; split_ifs at * <;> exact this
  rotate_left
  · have := dot_step (P := P) (Q := Q) (R := R) (row := row) (key := key) 8 (-277 - 4 * (l + 1 : ℕ)) 4 (by norm_num)
    simp only [coarseOf, t, if_true]; rwa [show -277 - 4 * ((l + 1 : ℕ) : ℤ) + 4 = -277 - 4 * l by omega] at this
  · refine abs_sum_le (A := 32) fun c m => ?_
    have q := q c m; have k := k c m; simp only [t, if_true] at q k ⊢
    have x := (Int.cast_le (R := ℚ)).2 (abs_mul_le ((States.abs_number _ q.2.1).trans (mul_le_mul_of_nonneg_left (two_pow_le q.2.2.1) (by norm_num))) ((States.abs_number _ k.2.1).trans (mul_le_mul_of_nonneg_left (two_pow_le k.2.2.1) (by norm_num))))
    have y := abs_le.1 (near_sub (((Q (row ++ [c])).number P : ℚ) * (R (key ++ [c])).number P * 2 ^ (-277 - 4 * (64 : ℕ) : ℤ)))
    push_cast at x; rw [abs_le] at x
    generalize near _ = n at *
    have : (-33 : ℚ) < n ∧ (n : ℚ) < 33 := by norm_num at y; constructor <;> linarith [x.1, x.2, y.1, y.2]
    norm_cast at this; rw [abs_le]; omega
  have mem {x} (m : x ∈ _) : x ∈ (bounding P Z B i).zero := List.mem_cons_of_mem _ (mem_else (by simp [t]) m)
  have z {e} (he : Ok e) {x} (m : x ∈ _) := (N e he).zero x (mem (List.mem_append_left _ (List.mem_append_left _ m)))
  have rb : Bits ((rows Z B i).bits W e) 128 := (N e he).bits (rows Z B i, 128) (.tail _ (by rw [t]; exact .head _))
  have sq := square_val t K.small hQ rfl (.inl rfl) le_rfl N (fun _ m => mem (List.mem_append_left _ (List.mem_append_right _ m))) he
  have sk := square_val t K.small hR rfl (.inr rfl) (show 12 ≤ 18 by omega) N (fun _ m => mem (List.mem_append_right _ m)) ko
  have kb := reach_bits N t ko; have kb' := reach_bits N t o
  have s1 := same_at ok ko K N t a (first := 8) (n := 34) (by omega) (mem (by simp)); have s2 := same_at ok o K N t a (first := 8) (n := 34) (by omega) (mem (by simp))
  have same : B.request Y (e (keyCard B)) (e (keySlot B)) = B.request Y (e B.card) (e B.slot) := G.2.2.elim (fun s => by rw [s.1.1, s.1.2]) (·.1.1)
  rw [show atKey B (update e Z.source g) B.card = e (keyCard B) by simp [atKey], show atKey B (update e Z.source g) B.slot = e (keySlot B) by simp [atKey], same, ek, atKey_other (by simp)] at s1
  rw [update_other (by simp), update_other (by simp)] at s2; replace s2 := s2.trans s1.symm
  have z1 := z he (.tail _ (.head _)); have z2 := z he (.tail _ (.tail _ (.head _))); have z3 := z ko (.tail _ (.tail _ (.tail _ (.head _)))); have z4 := z he (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_sum, Frame.source_top, Nat.sub_add_cancel ok.1.2.2.2.2.1, sum_congr rfl (g := fun k => onAt W i (e B.card) (e Z.head) k * spell (reachAt W i (vals (update e Z.source k) (tok B.toBatch [Z.source]))) 8 34) fun k _ => by
    simp [reaches, Cell.bits, -vals_tok]; exact .inl rfl, sum_hot hg one, s2] at z4
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Cell.val_number, Ex.val_ofNat, Ex.val_num, sq.1, sk.1] at z1 z2 z3 z4
  rw [show (reaches Z B i).bits W _ = reachAt W i key from ek ▸ rfl] at z3; rw [ek] at kb sk z3
  have p1 := rb.spell 0 7; have p2 := rb.spell 7 7; have p3 := rb.spell 14 7; have p4 := rb.spell 21 45; have p5 := rb.spell 66 62; have p6 := kb.spell 8 34; have p7 := kb.spell 42 34
  have z1 := never (A := 400) (B := 400) z1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have z2 := zero_of_le z2 (by omega) (by omega); have z3 := zero_of_le z3 (by omega) (by omega)
  generalize spell _ 14 7 = left at *; generalize spell _ 8 34 = longest at *; generalize spell _ 21 45 = own at *
  have b1 : 0 ≤ longest * own ∧ longest * own ≤ 2 ^ 34 * 2 ^ 45 := ⟨mul_nonneg p6.1 p4.1, mul_le_mul p6.2.le p4.2.le p4.1 (by norm_num)⟩
  have b2 : 0 ≤ left * left ∧ left * left ≤ 2 ^ 7 * 2 ^ 7 := ⟨mul_self_nonneg _, mul_le_mul p3.2.le p3.2.le p3.1 (by norm_num)⟩
  have z4 := zero_of_le z4 (by omega) (by omega)
  have c := cauchy (n := 128) (f := fun c => (Q (row ++ [c])).number P) (g := fun c => (R (key ++ [c])).number P) (A := 2 ^ 62 * left) (by omega) ((mul_le_mul
    (sum_le_sum fun c m => States.sq_le t _ (q c (mem_range.1 m)).2.1 12) (sum_le_sum fun c m => States.sq_le t _ (k c (mem_range.1 m)).2.1 18) (sum_nonneg fun _ _ => sq_nonneg _) (by rw [← mul_sum]; exact mul_nonneg (by norm_num) sq.2.1)).trans (by
      rw [← mul_sum, ← mul_sum, show ∑ c ∈ range 128, _ = own by omega]
      have := mul_le_mul_of_nonneg_right (show ∑ c ∈ range 128, (R (key ++ [c])).square 18 ≤ longest by omega) p4.1
      generalize ∑ c ∈ range 128, States.square _ 18 = x at this ⊢
      linarith only [this, z4, p5.1]))
  have n := abs_le.1 (near_sum 128 fun c => ((Q (row ++ [c])).number P : ℚ) * (R (key ++ [c])).number P * 2 ^ (-51 : ℤ))
  have c := abs_le.1 ((Int.cast_le (R := ℚ)).2 c |>.trans_eq' Int.cast_abs)
  rw [← sum_mul] at n; simp only [coarseOf, t, dot, Bool.false_eq_true, if_false]
  generalize ∑ c ∈ range 128, near _ = x at n ⊢
  push_cast at c n
  generalize ∑ c ∈ range 128, (_ * _ : ℚ) = y at c n
  have : -(2048 * left + 65 : ℚ) < x ∧ (x : ℚ) < 2048 * left + 65 := by norm_num at n; constructor <;> linarith only [c.1, c.2, n.1, n.2]
  have u : -(2048 * left + 65) < x := by exact_mod_cast this.1
  have v : x < 2048 * left + 65 := by exact_mod_cast this.2
  generalize spell _ 0 7 = plus at p1 z1 ⊢; generalize spell _ 7 7 = minus at p2 z1 ⊢
  rw [abs_le]; clear * - u v z1 p1 p2 p3; omega
omit N
/-- The labels of a pair that counts. -/
theorem labels (a : B.admits Y) (N : (needs P Z B i).Hold W) (hQ : Reads P W i (queries Z B i) Q) (hR : Reads P W i (keys Z B i) R) {o} (p : Picks P Z B W i e o) {g} (hg : g < Z.sources)
    (one : ∀ k < Z.sources, onAt W i (e B.card) (e Z.head) k = if k = g then 1 else 0) (G : Open P Z B Y W i e) (hj : j < P.pushes) : let row := vals e (tok B.toBatch [Z.head]); let key := vals e (keyIx B) ++ [g]
    (ofPush Z B i j "pairs/b").val W e = labelOf P ((rows Z B i).bits W e) (coarseOf P Q R row key) (fineOf P Q R row key) (truth (Later P B e)) o j + ((P.push j).lift - 1 : ℕ) :=
  have r := (tame ok he K (N.of_all (.tail _ (.tail _ (.head _)))) a hQ hR hg one G).range ok o hj; have s := push_sizes ok hj
  eq_of_small (residue_eq.1 (label_residue ok he K N hQ hR p hg one G hj)) (K.small ..) (by rw [abs_le]; omega)
omit he K
/-- **The laws hold.** -/
theorem ranged : Ranged P Z B := fun Y a q m W D N e he => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  have K := known D; have N : (needs P Z B i).Hold W := N
  have b : (bounding P Z B i).Hold W := N.of_all (.tail _ (.tail _ (.head _))); have d : (defined P Z B i).Hold W := N.of_all (.tail _ (.tail _ (.tail _ (.head _))))
  have g := gates ok he K b d; have bits := on_bits ok he b; have r := rows_lt ok he
  refine ⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 fun j m => ?_⟩⟩
  · rw [Ex.val_sub, Ex.val_mul, val_live ok, val_picked]
    rcases bits.2.2 with l | l; swap; · simp [l]
    rw [(sum_eq_zero_iff_of_nonneg fun k m => (bits.1.le (mem_range.1 m)).1).1 l _ (mem_range.2 r.2.2.2.2.2.2.2)]; simp
  · simp only [gate, onPair, cell, Ex.val_leaf, List.append_nil] at g
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, g, List.not_mem_nil, false_imp_iff, implies_true, and_true, truth]; split_ifs <;> simp
  have hj := List.mem_range.1 m
  change 0 ≤ W _ (vals e (pairIx Z B)) ∧ W _ (vals e (pairIx Z B)) ≤ _
  rw [← List.append_nil (pairIx Z B)]; change 0 ≤ (ofPush Z B i j "pairs/b").val W e ∧ (ofPush Z B i j "pairs/b").val W e ≤ _
  by_cases G : Open P Z B Y W i e
  · obtain ⟨Q, hQ⟩ := reads K.toFixed (s := queries Z B i) (low_channel (by simp)) (.inl rfl) (N.of_all (.head _))
    obtain ⟨R, hR⟩ := reads K.toFixed (s := keys Z B i) (low_channel (by simp)) (.inr rfl) (N.of_all (.tail _ (.head _)))
    obtain ⟨o, p⟩ := exists_picks ok he K d; obtain ⟨g, hg, one⟩ := bits.1.one_hot G.2.1
    rw [labels ok he K a N hQ hR p hg one G hj]; exact (tame ok he K b a hQ hR hg one G).range ok o hj
  · have A := d.of_all (.tail _ (List.mem_map_of_mem m)); have g := g.1; rw [truth, if_neg G] at g
    have u := stored_is K.small A he (.tail _ (.head _)) (z := 0) (by rw [Ex.val_mul, g, zero_mul]) (by simp)
    rw [show (ofPush Z B i j "pairs/b").val W e = 0 from stored_is K.small A he (.tail _ (.tail _ (.head _))) (by
      rw [Ex.val_sub, Ex.val_add, Ex.val_mul, g, Ex.val_total, List.map_map, List.sum_eq_zero (by simp +contextual [g, eq_comm (b := (0 : ℤ))])]; simpa [ofPush, onPair, cell] using u) (by simp)]; simp
end KL.Far
