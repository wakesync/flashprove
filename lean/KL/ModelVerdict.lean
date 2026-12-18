-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelVerdict.lean: the rules force each bit of the verdict. -/
import KL.ModelScore
namespace KL.Ends.Model
open Finset Function Spec Request
variable {S : Model} {W : World} {e : Env} {c s t : ℕ} {x y : ℕ → ℕ} {r : Request}

theorem some_iff {R : ℕ} {f : ℕ → ℤ} {P : Prop} (hR : R ≤ 2 ^ 20) (h : ∀ t < R, 0 ≤ f t ∧ f t ≤ 2 ^ 20) (hP : P ↔ ∃ t < R, f t ≠ 0) :
    |∑ t ∈ range R, f t - 1| ≤ 2 ^ 125 ∧ (0 ≤ ∑ t ∈ range R, f t - 1 ↔ P) := by
  have := abs_le.1 (abs_sum_le (A := 2 ^ 20) fun t ht => abs_le.2 (show -2 ^ 20 ≤ f t ∧ f t ≤ 2 ^ 20 by have := h t ht; omega))
  refine ⟨abs_le.2 (by omega), .trans ⟨fun g => exists_of_sum_ne (by omega), fun ⟨t, ht, g⟩ => ?_⟩ hP.symm⟩
  have := single_le_sum (fun t m => (h t (mem_range.1 m)).1) (mem_range.2 ht); have := h t ht; omega
theorem clog_le {n k : ℕ} (h : n ≤ 2 ^ k) : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow one_lt_two).2 h
def FlagOf (S : Model) (g : Tensors) (logits : List ℕ → FlashProve.Row) (Hit Cap : List ℕ → Prop) [DecidablePred Hit] (r : Request) (b : ℕ) (own : Option (ℕ → Prop) := none) : Prop := let all := S.withQuestion g r.text
  if S.polls b then own.elim (S.number g 1 ≤ pooled S.pool Hit all r.length) (· b) else if b = S.many then ∃ v < S.vocabulary, logits all S.clear < S.rank (logits all) v
  else if b = S.many + 1 then ∃ t < r.length + S.heeded, Cap (all.take (t + 1)) else if b = S.flags - 1 then S.Highest r
  else Finds g ((b - S.many - 2) / 2) (if (b - S.many) % 2 = 0 then r.text.take r.promptLength else r.text.drop r.promptLength)
theorem flagOf_one {g Λ Hit Cap b} [DecidablePred Hit] (h : S.many = 1 ∧ S.test.bounds.length = 0) : S.FlagOf g Λ Hit Cap r b = let all := S.withQuestion g r.text
    if b = 0 then S.number g 1 ≤ pooled S.pool Hit all r.length else if b = 1 then ∃ v < S.vocabulary, Λ all S.clear < S.rank (Λ all) v else if b = 2 then ∃ t < r.length + S.heeded, Cap (all.take (t + 1))
    else if b = S.flags - 1 then S.Highest r else Finds g ((b - 3) / 2) (if b % 2 = 1 then r.text.take r.promptLength else r.text.drop r.promptLength) :=
  if_ctx_congr (by unfold polls flags; omega) (fun _ => rfl) fun _ => by simp only [h.1, show (b - 1) % 2 = 0 ↔ b % 2 = 1 by omega]; rfl
def closedAt (S : Model) (W : World) (c s i p t : ℕ) : ℤ := if S.anchored then (if i = 0 then W (cell "safeguard/anew") [0, c, s, t] else marks W c s t 1) * if 1 ≤ t then 1 - planes W (cell "safeguard/after") [c, s, t - 1, p] 7 else 0 else 0
def capsAt (S : Model) (W : World) (l : List ℕ) : ℕ → ℤ | 0 => 0 | i + 1 => spell (planes W (cell "safeguard/sums" i) l) (S.levelBits + 1) S.capBits
theorem caps_val {T i} : (S.caps T i).val W e = capsAt S W (vals e T) i := by cases i <;> simp [caps, capsAt]
def gatheredAt (W : World) (l : List ℕ) : ℕ → ℤ | 0 => 0 | k + 1 => spell (planes W (cell "safeguard/limits" k) l) 0 116
theorem gathered_val {T k} : (gathered T k).val W e = gatheredAt W (vals e T) k := by cases k <;> simp [gathered, gatheredAt]
def alarmAt (S : Model) (W : World) (c s t : ℕ) : ℕ → ℤ
  | 0 => 0 | i + 1 => capsAt S W [c, s, t, 0] (i + 1) + if S.ticks = 0 ∨ S.start.isSome ∧ t = 0 then 0 else planes W (cell "safeguard/acted") [c, s, t] 116
theorem alarm_val {p i} (ok : S.ok) : (S.alarm p i).val W e = alarmAt S W (e S.card) (e S.slot) (e (S.row p)) i := by
  cases i; · rfl
  simp only [alarm, alarmAt, acting, byPosition_flat ok, Ex.val_add, caps_val]
  by_cases a : S.ticks = 0 <;> by_cases b : S.start.isSome <;> by_cases c : e (S.row p) = 0 <;> simp [a, b, c]
theorem Rows.capping {t' i} (R : Rows S W c s x y) (h : Here S c s t' e) (g : (radix [S.toBatch.span, pos]).val e = t) (hi : i < S.body.probes) : (S.capping i).val W e =
    capsAt S W [c, s, t, e S.which] (i + 1) - (capsAt S W [c, s, t, e S.which] i + S.body.capped W.weights (S.embed W.weights (fed x t)) i t) := by
  rw [← (R.probe (h.set (v := S.which) (Nat.zero_le _)) (by simpa [Batch.span, pos] using g) i hi).2.1]
  simp [Model.capping, caps_val, Batch.token, Ix.val_on [_, _], g, ← h.card, ← h.slot, Batch.card, Batch.slot, -val_radix_cons]
theorem Fed.probed (A : Fed S W c s) (ht : t < S.rows) {j} (hj : j < S.many) : ∃ e, Here S c s t e ∧ (radix [S.toBatch.span, pos]).val e = t ∧ e S.which = j :=
  let ⟨_, h, g⟩ := A.here ht; ⟨_, h.set (v := S.which) (Nat.le_sub_one_of_lt hj), by simpa [Batch.span, pos] using g, update_self ..⟩
theorem Format.loss {w v} (F : S.Format w) (h : v < S.lines) (k : S.width ≤ 62) : S.loss w v = 0 ∨ S.loss w v ≠ 0 ∧ 2 ^ 94 ≤ 2 ^ (95 - S.width) * S.loss w v ∧ 2 ^ (95 - S.width) * S.loss w v ≤ 2 ^ 95 := by
  refine (show _ ∨ S.loss w v = 2 ^ (S.width - 1) from ?_).imp_right fun z => by rw [z, ← pow_add]; exact ⟨(two_pow_pos _).ne', two_pow_le (by omega), two_pow_le (by omega)⟩
  unfold Model.loss lacking; split_ifs with _ _ f <;> simp; have := (F.2 v h).1.1 f; omega
theorem testable.lowest (x : S.testable) (k : S.low ≤ 62) {i} (h : i < S.test.bounds.length) : |2 ^ S.low * S.lowest i| ≤ 2 ^ 62 * 2 ^ 31 := abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le k)) (by
  have := abs_le.1 (x.1.2.2.2.2 _ (List.getElem_mem h)); have := S.test.bounds[i].1.toNat_le; rw [Model.lowest, List.getD_eq_getElem _ _ h, abs_le]; omega)
section
variable (A : Watched S W c s) (R : Rows S W c s x y) (q : S.question ≠ 0)
include A R q
theorem Watched.probes (ht : t < S.rows) {j} (hj : j < S.many) : (let y := S.probedAt c s W.guard (tabled W) j t; y = S.level W.weights W.guard (fed x t) j + S.bias W.guard j ∧ |y| ≤ 2 ^ 84) ∧
    let k := capsAt S W [c, s, t, j] S.body.probes; 0 ≤ k ∧ k ≤ 2 ^ 17 ∧ (k ≠ 0 ↔ S.Capped W.weights (fed x t)) := by
  obtain ⟨e, h, g, w⟩ := A.probed ht hj
  obtain ⟨-, -, ⟨-, -, -, -, d1⟩, -, -, -, G⟩ := A.ok
  obtain ⟨-, -, -, ⟨b1, ta⟩, p0, p1, -⟩ := G q
  have P := R.probe h g
  have cb : S.capBits ≤ 17 := by have := clog_le p1; unfold capBits; omega
  have := two_pow_le b1; have := two_pow_pos S.levelBits; have := two_pow_le cb
  have key (i) (hi : i ≤ S.body.probes) : (0 ≤ (S.levels i).val W e ∧ (S.levels i).val W e ≤ 2 ^ 81) ∧ (0 ≤ capsAt S W [c, s, t, j] i ∧ capsAt S W [c, s, t, j] i ≤ 2 ^ 17) ∧
      (S.levels i).val W e = 2 ^ S.levelBits + ∑ i ∈ range i, ∑ d ∈ range S.channels, S.body.probed W.weights (S.embed W.weights (fed x t)) i t d * W.guard 0 "safeguard/words" [i, S.channels * j + d] ∧
      capsAt S W [c, s, t, j] i = ∑ i ∈ range i, S.body.capped W.weights (S.embed W.weights (fed x t)) i t := by
    induction i with
    | zero => simp [levels, capsAt]; omega
    | succ i ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      obtain ⟨o1, -, o3⟩ := P i hi
      have H := (A.guard q).probes i hi e h.ok
      have z1 := H.zero _ (.head _); have z2 := H.zero _ (.tail _ (.head _)); have B := H.bitsOf (.head _)
      rw [R.capping h g hi, w] at z2; simp only [Ex.val_sub, Ex.val_add, Ex.val_sum, show S.channels - 1 + 1 = S.channels from rfl] at z1
      rw [sum_congr (s₂ := range S.channels) (g := fun d => S.body.probed W.weights (S.embed W.weights (fed x t)) i t d * W.guard 0 "safeguard/words" [i, S.channels * j + d]) rfl fun d hd => ?_] at z1
      swap; · simp [h.card, h.slot, h.row, (o1 d (mem_range.1 hd)).1, World.guard, Ix.val_on, w, size_eq (mem_range.1 hd)]
      have := abs_le.1 (abs_sum_le fun d hd => abs_mul_le (o1 d hd).2 (words_bits A.data.1 (A.marked.marking q).1 (i := i) (by omega) hd hj).2)
      have a1 : 0 ≤ (S.levels (i + 1)).val W e ∧ (S.levels (i + 1)).val W e < 2 ^ S.levelBits * 2 := by simpa [levels, pow_succ] using B.spell 0 (S.levelBits + 1)
      have a2 : 0 ≤ capsAt S W [c, s, t, j] (i + 1) ∧ capsAt S W [c, s, t, j] (i + 1) < 2 ^ S.capBits := by simpa [capsAt, h.card, h.slot, h.row, w] using B.spell (S.levelBits + 1) S.capBits
      exact ⟨by omega, by omega, by rw [near_eq z1, i3, sum_range_succ, add_assoc], by rw [near_eq z2, i4, sum_range_succ]⟩
  obtain ⟨k1, k2, k3, k4⟩ := key _ le_rfl
  have len : (fed x t).length - 1 = t := by simp [fed]
  refine ⟨?_, k2.1, by omega, ?_⟩
  · have := abs_le.1 (bias_le A.data.1 (A.marked.marking q).1 ta hj)
    rw [probedAt, show spell _ _ _ = (S.levels (S.body.probes - 1 + 1)).val W e by simp [levels, h.card, h.slot, h.row, w], Nat.sub_add_cancel p0]
    exact ⟨by rw [k3, level, len, add_sub_cancel_left], abs_le.2 (by omega)⟩
  · rw [k4, Capped, len, ne_eq, sum_eq_zero_iff_of_nonneg fun i hi => (P i (mem_range.1 hi)).2.2.1]; simp
theorem Watched.hit (ht : t < S.rows) {j} (hj : j < S.many) : planes W (cell "safeguard/hits") [c, s, t, j] S.hitBits = if S.Passes W.guard j (S.hitting j).2 (S.hitting j).1 (S.level W.weights W.guard · j) (fed x t) then 1 else 0 := by
  obtain ⟨e, h, -, w⟩ := A.probed ht hj
  have ta := (A.ok.2.2.2.2.2.2 q).2.2.2.1.2; have := (ta.2 j hj).1; have := ta.1.1; have len : (fed x t).length = t + 1 := by simp [fed]
  have H := lay_at.1 (all_at.1 ((A.guard q).answer e h.ok h.slot) _ (.head _))
  rw [Ex.val_add, byKind_val h.ok, w, led_val h.ok ((placed_flat A.ok.2.2.2.2.2.1.2.1).sum A.data (ta.wide hj) h.ok) (probing_val A.data ta), h.card, h.slot, h.row, w] at H
  generalize S.hitting j = k at *
  have b := led_le (c := k.2) (n := min k.1 (t + 1)) (u := 1) (g := (t - ·)) (fun k _ => ⟨abs_one.le, (A.probes R q (show t - k < _ by omega) hj).1.2⟩) (A.marked.figure q (k := j) (by omega))
  have := passes_iff (c := k.2) (n := k.1) (l := fed x t) (level := (S.level W.weights W.guard · j)) fun k m => by rw [len] at *; rw [fed_take (by omega)]; exact (A.probes R q (show t - k < _ by omega) hj).1.1
  simp only [Pi.one_apply, one_mul, len, Nat.add_sub_cancel] at b this
  simpa [h.card, h.slot, h.row, w, this] using top_bit H (by unfold hitBits; omega) (b.trans (by split <;> omega))
theorem Watched.met (ht : t < S.rows) {i} (hi : i < S.test.bounds.length) : planes W (cell "safeguard/logit" i) [c, s, t] 96 = if S.loss W.weights (y t) = 0 ∧ S.lowest i ≤ S.logits W.weights (fed x t) (y t) then 1 else 0 := by
  obtain ⟨e, h, -⟩ := A.here ht
  have H := all_at.1 ((A.guard q).answer e h.ok h.slot); have w := A.ok.2.2.2.1
  have z := lay_at.1 (all_at.1 (H _ (List.mem_of_getElem? (i := 7) rfl)) _ (List.mem_map_of_mem (List.mem_range.2 hi)))
  simp only [Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_num, (R.raw h).1.2, R.chosen A.data h (fun g => all_at.1 (if_pos g ▸ H _ (List.mem_of_getElem? (i := 5) rfl) :) _ (.head _)) ht] at z
  have := abs_le.1 ((R.raw h).2.2 _ (R.lt t ht).2).2; have := abs_le.1 ((A.ok.2.2.2.2.2.2 q).2.2.2.1.2.lowest (by omega) hi); have l := A.format.loss (R.lt t ht).2 w.2.1
  refine .trans (by simp [h.card, h.slot, h.row]) ((top_bit z (by omega) (by rw [abs_le]; rcases l with l | l; rw [l]; all_goals omega)).trans (if_congr ?_ rfl rfl))
  rw [logits, Int.le_ediv_iff_mul_le (two_pow_pos _), mul_comm (S.lowest i)]; rcases l with l | l; rw [l]; all_goals omega
theorem Watched.alarm (ht : t < S.rows) : let k := alarmAt S W c s t S.body.probes; 0 ≤ k ∧ k ≤ 2 ^ 20 ∧ (k ≠ 0 ↔ S.Capped W.weights (fed x t) ∨ S.Clamped W.weights (fed x t)) := by
  have p := (A.probes R q ht (Nat.succ_pos _)).2; obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (A.ok.2.2.2.2.2.2 q).2.2.2.2.1.ne'
  have len : (fed x t).length = t + 1 := by simp [fed]
  simp only [Clamped, len, Nat.add_sub_cancel, ← p.2.2]; simp only [hn, Nat.succ_eq_add_one, alarmAt] at p ⊢
  split_ifs with z; · refine ⟨by omega, by omega, by rw [add_zero, or_iff_left fun ⟨a, k, b, _⟩ => z.elim (by omega) fun y => by have := a y.1; omega]⟩
  obtain ⟨e, h, g⟩ := A.here ht
  have H := (A.guard q).limits; have P := R.held.2 h g; have few := R.held.1
  have tok : vals e S.toBatch.token = [c, s, t] := by simp [Batch.token, Ix.val_on [_, _], g, ← h.card, ← h.slot, Batch.card, Batch.slot, -val_radix_cons]
  have key (k) (hk : k ≤ S.gatherings) : gatheredAt W [c, s, t] k = ∑ j ∈ range (S.reached k), S.limits.held W.weights (S.embed W.weights (fed x t)) j t ∧ 0 ≤ gatheredAt W [c, s, t] k ∧ gatheredAt W [c, s, t] k < 2 ^ 116 := by
    induction k with
    | zero => simp [gatheredAt, reached_all]
    | succ k ih =>
      have K := H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hk))) e h.ok
      have z := K.zero _ (.head _); have B := K.bitsOf (.head _); have i := ih (by omega); have r := reached_is hk
      have := abs_le.1 (abs_sum_le (A := 2 ^ 107) fun j (m : j < S.reached (k + 1)) => abs_le.2 (show _ ≤ S.limits.held W.weights (S.embed W.weights (fed x t)) j t ∧ _ by have := (P j (by omega)).2; omega))
      simp only [limiting, Ex.val_sub, Ex.val_add, gathered_val, tok, i.1, val_joined hk fun j m => (P j m).1] at z
      have a : 0 ≤ gatheredAt W [c, s, t] (k + 1) ∧ gatheredAt W [c, s, t] (k + 1) < 2 ^ 116 := by simpa [gatheredAt, h.card, h.slot, h.row] using B.spell 0 116
      exact ⟨near_eq z, a⟩
  have K := H.of_all (.head _) e h.ok; rw [if_neg (not_or.1 z).1, lay_at] at K
  have k := key _ le_rfl; rw [reached_all.1] at k
  have v : planes W (cell "safeguard/acted") [c, s, t] 116 = if 0 ≤ gatheredAt W [c, s, t] S.gatherings - 1 then 1 else 0 := by
    simp only [Ex.val_add, Ex.val_sub, gathered_val, Ex.val_one, Ex.val_num] at K
    simpa [h.card, h.slot, h.row] using top_bit K (by omega) (by simp only [vals_cons, vals_nil, Ix.val_one, h.card, h.slot, h.row, abs_le]; omega)
  have s : gatheredAt W [c, s, t] S.gatherings ≠ 0 ↔ ∃ j < S.ticks, S.limits.held W.weights (S.embed W.weights (fed x t)) j t ≠ 0 := by
    rw [k.1, ne_eq, sum_eq_zero_iff_of_nonneg fun i hi => (P i (mem_range.1 hi)).2.1]; simp
  rw [v, ← s, and_iff_right fun y => by have := (not_or.1 z).2; simp [y] at this; omega]; clear s P; split_ifs <;> omega
theorem Watched.answer (ht : t < S.rows) : y t < S.vocabulary ∧
    planes W (cell "safeguard/answer") [c, s, t] 96 = if S.logits W.weights (fed x t) S.clear < S.rank (S.logits W.weights (fed x t)) (y t) then 1 else 0 := by
  obtain ⟨e, h, -⟩ := A.here ht
  obtain ⟨-, -, ⟨-, -, l0, l1, -⟩, ⟨w0, w1, -⟩, -, -, G⟩ := A.ok
  have c0 := (G q).1
  have H := all_at.1 ((A.guard q).answer e h.ok h.slot)
  have K (g : S.bent) := all_at.1 (if_pos g ▸ H _ (List.mem_of_getElem? (i := 5) rfl) :)
  have L1 := R.chosen A.data h (K · _ (.head _)) ht; have L2 := R.clear A.data h (K · _ (.tail _ (.head _))) (by omega); have L3 := (R.raw h).2.2
  have so (a) : (S.sooner a).val W e = a.val W e + 2 ^ S.low * if S.ranked ∧ y t < S.clear then 1 else 0 := by
    unfold sooner; by_cases z : S.ranked; swap; simp [z]
    have := lay_at.1 (all_at.1 (by simpa only [rankRules, if_pos z] using (H _ (List.mem_of_getElem? (i := 6) rfl) : S.rankRules.At W e)) _ (.head _)); simp only [Ex.val_add, Ex.val_sub, Ex.val_num, (R.token h).2.1] at this
    have := top_bit this ((clog_le l1).trans (by omega)) (by have := (R.lt t ht).2; rw [abs_le]; omega)
    simp only [z, if_true, true_and, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_plane, this]; split_ifs <;> first | rfl | omega
  simp only [List.forall_mem_cons, lay_at, so, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, L1, L2, (R.token h).2.1] at H
  obtain ⟨-, H1, H2, H3, -⟩ := H
  have a1 := abs_le.1 (L3 _ (R.lt t ht).2).2; have a2 := abs_le.1 (L3 S.clear (by omega)).2; have := (R.lt t ht).2
  have := laid H3 ((clog_le (l0.trans l1)).trans (by omega)) (by rw [abs_le]; omega); have := (H3.2.spell 0 (Nat.clog 2 S.vocabulary)).1
  refine ⟨by omega, ?_⟩
  have e1 := laid H1 (by omega) (by rw [abs_le]; omega)
  have pw : (2 : ℤ) ^ S.low * 2 ^ (95 - S.low) = 2 ^ 95 := by rw [← pow_add]; congr 1; omega
  rw [show 96 = S.low + (96 - S.low) by omega, spell_add, zero_add] at e1
  have fl := H1.2.floor (x := S.headSum W.weights (fed x t) S.clear) (first := 0) (n := S.low) (y := spell _ S.low (96 - S.low) - 2 ^ (95 - S.low)) (by rw [mul_sub, pw, ← add_sub_assoc, e1]; ring)
  have := H1.2.spell 0 S.low; have := two_pow_le (w0.trans w1)
  have := top_bit H2 (by omega) (by rw [abs_le, mul_add]; split_ifs <;> omega)
  simp only [bits_eq, vals_cons, vals_nil, Ix.val_one, h.card, h.slot, h.row] at this fl
  rw [this, rank_eq, logits, logits, fl]
  refine if_congr ?_ rfl rfl
  rw [Int.lt_iff_add_one_le, ← sub_le_iff_le_add (b := _ / _), Int.le_ediv_iff_mul_le (two_pow_pos _), ← pw]; constructor <;> intro <;> linarith
end
section
variable (A : Marked S W c s) (R : Spelt S W c s x y) (q : S.question ≠ 0) {Λ : List ℕ → FlashProve.Row} {n : ℕ}
include A R q
theorem Marked.pattern (V : r.Valid S.toTerms) (E : SeenBy S W c s x y r Λ n) {p} (hp : p < S.patterns) {i a} {l : List ℕ}
    (hl : (i = 0 ∧ a = 0) ∧ l = r.text.take r.promptLength ∨ (i = 1 ∧ a = r.promptLength) ∧ l = r.text.drop r.promptLength) : let f t := (if a ≤ t ∧ t < a + l.length then 1 else 0) * planes W (cell "safeguard/after") [c, s, t, p] 6 + closedAt S W c s i p t
    |∑ t ∈ range S.rows, f t - 1| ≤ 2 ^ 125 ∧ (0 ≤ ∑ t ∈ range S.rows, f t - 1 ↔ Finds W.guard p l) := by
  obtain ⟨p0, p1, -, -, -, p4⟩ := V
  rw [if_neg q] at p4
  have H := (A.marking q).2
  simp only [Rules.Hold, patternRules, if_neg (Nat.ne_zero_of_lt hp), all_at, List.forall_mem_cons, lay_at, at_iff] at H
  let b t := planes W (cell "safeguard/after") [c, s, t, p]
  have env (t) (ht : t < S.rows) : ∃ e, Here S c s t e ∧ e S.pattern = p := let ⟨e, h, _⟩ := A.here ht; ⟨_, h.set (v := S.pattern) (i := p) (by simp; omega), by simp⟩
  have B (t) (ht : t < S.rows) : Bits (b t) (7 + S.anchored.toNat) := by obtain ⟨e, h, g⟩ := env t ht; simpa [h.card, h.slot, h.row, g] using (H e h.ok).2.1.2
  have low (t) (ht : t < S.rows) : let v := spell (b t) 0 (7 + S.anchored.toNat) - S.sunk; v % 64 = spell (b t) 0 6 ∧ (b t 6 = if 64 ≤ v % 128 then 1 else 0) ∧ ((if S.anchored then 1 - b t 7 else 0) = if v < 0 then 1 else 0) ∧ -128 ≤ v ∧ v < 128 := by
    have B := B t ht; have := B.spell 0 6; have := B.le (k := 6) (by omega); unfold sunk; revert B
    cases S.anchored <;> intro B <;> [skip; have := B.le (k := 7) (by simp)] <;> simp [spell_succ 7, spell_succ 6] <;> split_ifs <;> omega
  have st (t) (ht : t < S.rows) : ∃ k : ℕ, W.guard 0 "safeguard/steps" [x t, p, k] = spell (b t) 0 (7 + S.anchored.toNat) - S.sunk ∧ (k = if t = 0 ∨ t = r.promptLength then 0 else spell (b (t - 1)) 0 6) ∧
      W (cell "safeguard/anew") [0, c, s, t] = if t = r.promptLength then 1 else 0 := by
    obtain ⟨e, h, g⟩ := env t (by omega)
    have lit : Bits (fun i => W (cell "safeguard/states") [0, c, s, t, p, i]) 64 := fun i hi => by
      simpa [planes, h.card, h.slot, h.row, g] using (H _ (h.set (v := state) (i := i) (by simp; omega)).ok).2.2.1.2.1 0 one_pos
    obtain ⟨⟨n1, n2⟩, ⟨a1, -⟩, ⟨⟨-, o1, o2, -⟩, -⟩, -⟩ := H e h.ok
    simp only [Ex.val_sub, Ex.val_add, Ex.val_mul] at n1 o2
    rw [back_val A.data A.ok (.inl rfl) (by simp) (by rw [h.row]; omega)] at n1 o2
    rw [back_val A.data A.ok (.inr rfl) (by simp) (by rw [h.row]; omega)] at n1
    have n2 := n2.le one_pos
    simp [counting, planes, h.card, h.slot, h.row, g, E.judged (t - 1) (by omega), E.judged (t - 2) (by omega), (E.marks t (by omega)).2 0 (by omega)] at n1 n2 a1 o1 o2
    have := lit.sum
    obtain ⟨k, hk, hot⟩ := lit.one_hot (near_eq o1)
    have n1 : W (cell "safeguard/anew") [0, c, s, t] = if t = r.promptLength then 1 else 0 := by
      rw [near_eq n1 (by split_ifs <;> omega) (by split_ifs <;> omega)]; split_ifs <;> omega
    rw [sum_congr rfl fun i hi => by rw [range_at A.data (v := state) (.head _) (Nat.le_of_lt_succ (mem_range.1 hi)), mul_comm], sum_hot hk hot, n1] at o2
    have g' := h.set (v := state) (i := k) (by simp; omega)
    have s1 := (H _ g'.ok).2.2.1.1.1
    rw [Ex.val_sub, (R.token g').2.2 _ (by intro K e i j k l; simp)] at s1
    simp [h.card, h.slot, h.row, g] at s1
    rw [sum_hot hk hot, both_small s1 (A.data.1 ..) (A.data.1 ..)] at a1
    have := (B (t - 1) (by omega)).spell 0 6
    refine ⟨k, eq_of_small (by rw [sub_add_eq_sub_sub_swap] at a1; exact dvd_sub_comm.1 a1) (A.data.1 ..) (by have := (low t ht).2.2.2; rw [abs_le]; omega), ?_, n1⟩
    simp only [b] at *
    rw [near_eq o2 (by split_ifs <;> omega) (by split_ifs <;> omega)]; split_ifs <;> omega
  choose! k k1 k2 k3 using st
  have len : a + l.length ≤ r.length ∧ ∀ j, j + 1 < l.length → a + (j + 1) ≠ r.promptLength := by unfold Request.length at *; rcases hl with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp <;> omega
  have tok (j) (hj : j < l.length) : l.getD j 0 = x (a + j) := by
    rw [E.text _ (by omega), withQuestion_at, if_pos (by omega), Request.token]
    rcases hl with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp at hj ⊢; simp [hj.1]
  have run (j) (hj : j < l.length) : patternState W.guard p l j = k (a + j) := by
    induction j with
    | zero => have := k2 a (by omega); rw [if_pos (by omega)] at this; exact_mod_cast this.symm
    | succ j ih =>
      have := k2 (a + (j + 1)) (by omega); rw [if_neg (by have := len.2 j hj; omega)] at this
      rw [patternState, ih (by omega), tok j (by omega), k1 _ (by omega), (low _ (by omega)).1]; exact (congrArg Int.toNat this).symm
  have pos : 0 < l.length ∧ a + l.length = if i = 0 then r.promptLength else r.length := by unfold Request.length at *; rcases hl with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp <;> omega
  have en (t) (ht : t < S.rows) : closedAt S W c s i p t = if t = a + l.length ∧ spell (b (t - 1)) 0 (7 + S.anchored.toNat) - S.sunk < 0 then 1 else 0 := by
    have := (low (t - 1) (by omega)).2.2.1; rw [closedAt, k3 t ht, (E.marks t ht).2 0 (by omega)]; simp only [b] at *; split_ifs at * <;> omega
  refine some_iff A.rows.2 (fun t ht => by have := (low t ht).2.1; simp only [b, en t ht] at *; split_ifs at * <;> omega) ⟨fun ⟨j, hj, g⟩ => ?_, fun ⟨t, ht, g⟩ => ?_⟩
  · rw [run j hj, tok j hj, k1 _ (by omega)] at g; rcases g with g | g
    · exact ⟨a + j, by omega, by have := (low (a + j) (by omega)).2.1; simp only [b, en _ (show a + j < _ by omega)] at *; split_ifs at * <;> omega⟩
    · exact ⟨a + (j + 1), by omega, by rw [en _ (by omega), if_neg (by omega), if_pos ⟨by omega, g.2⟩]; simp⟩
  · rw [en t ht] at g; have := (low t ht).2.1; by_cases m : a ≤ t ∧ t < a + l.length
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m.1
      exact ⟨j, by omega, by rw [run j (by omega), tok j (by omega), k1 _ (by omega)]; simp only [b] at *; split_ifs at * <;> omega⟩
    · rw [if_neg m] at g; split_ifs at g with o; swap; simp at g
      exact ⟨l.length - 1, by omega, by rw [run _ (by omega), tok _ (by omega), k1 _ (by omega), show a + (l.length - 1) = t - 1 by omega]; exact .inr ⟨by omega, o.2⟩⟩
omit A R in
theorem SeenBy.pooled (E : SeenBy S W c s x y r Λ n) (V : r.Valid S.toTerms) {k F} {Hit : List ℕ → Prop} [DecidablePred Hit] (h : ∀ t < S.rows, t < r.length + S.question → F t = if Hit (fed x t) then 1 else 0) :
    let z := pooled k Hit (S.withQuestion W.guard r.text) r.length; S.watchedAt c s (tabled W) k F = z ∧ |z| ≤ r.length * 1 := by
  have ⟨p0, p1, _, _, _, p4⟩ := V; rw [if_neg q] at p4
  have len : (S.withQuestion W.guard r.text).length = r.length + S.question := by simp [withQuestion, Request.length]
  replace h t (m : t < r.length + S.question) := fed_eq (len ▸ m) (fun i hi => E.text i (by omega)) ▸ h t (by omega) m
  refine ⟨?_, by unfold Model.pooled; split_ifs; exacts [by simp; omega, by simp, abs_sum_le fun _ _ => by split_ifs <;> simp]⟩
  unfold watchedAt Model.pooled; rcases k with _ | _ | k
  · have m t l := (E.marks t l).2 (S.question - 1) (by omega); rw [Nat.sub_add_cancel (by omega)] at m
    rw [sum_eq_single_of_mem (r.length + (S.question - 1)) (mem_range.2 (by omega)) fun t l n => by simp [planes, m t (mem_range.1 l), n]]
    simp [planes, m _ (show r.length + (S.question - 1) < _ by omega), h _ (show r.length + (S.question - 1) < _ by omega), List.take_of_length_le (show (S.withQuestion W.guard r.text).length ≤ r.length + (S.question - 1) + 1 by omega)]
  · refine (sum_subset (range_subset_range.2 (show r.length ≤ _ by omega)) fun t m n => ?_).symm.trans (sum_congr rfl fun t m => ?_) <;> rw [mem_range] at * <;> have := (E.marks t (by omega)).1
    exacts [by simp [planes, *], by simp [planes, this, m, h t (by omega)]]
  rw [if_neg nofun, if_neg nofun, sum_eq_single_of_mem r.length (mem_range.2 (by omega)) fun t m n => by have := (E.marks t (mem_range.1 m)).2 0 (by omega); simp [planes, *], sum_eq_single_of_mem (r.length - 1) (mem_range.2 (by omega)) fun t _ _ => if_neg (by omega)]
  have := (E.marks r.length (by omega)).2 0 (by omega); simp [show 1 ≤ r.length by omega, planes, this, h (r.length - 1) (by omega)]
open Classical in
/-- For any logits, hits and caps. -/
theorem Marked.verdict' (V : r.Valid S.toTerms) (E : SeenBy S W c s x y r Λ n) {hit caps} {Hit Cap : List ℕ → Prop} [DecidablePred Hit]
    (H : (lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess hit n caps + power S.verdictBits)).Hold W)
    (probes : ∀ {t}, t < S.rows → (caps = 0 ∧ t < r.length + S.question → planes W (cell "safeguard/hits") [c, s, t] hit = if Hit (fed x t) then 1 else 0) ∧ let k := alarmAt S W c s t caps; 0 ≤ k ∧ k ≤ 2 ^ 20 ∧ (k ≠ 0 ↔ Cap (fed x t)))
    (answer : ∀ {t}, t < S.rows → t < r.length + S.question → y t < S.vocabulary ∧ planes W (cell "safeguard/answer") [c, s, t] n = if Λ (fed x t) S.clear < S.rank (Λ (fed x t)) (y t) then 1 else 0) {b} (hb : b < S.flags) (own : Option (ℕ → Prop) := none)
    (hm : if caps = 0 then own = none ∧ S.many = 1 ∧ S.test.bounds.length = 0 else ∃ P ∈ own, S.polls b → let z := S.polledAt c s W.guard (tabled W) b; |z| ≤ 2 ^ 125 ∧ (0 ≤ z ↔ P b) := by exact ⟨rfl, rfl, rfl⟩) :
    planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits = if S.FlagOf W.guard Λ Hit Cap r b own then 1 else 0 := by
  have rows := A.rows
  obtain ⟨e₀, h, -⟩ := A.here rows.1
  have h := h.set (v := S.flag) (i := b) (by simp; omega)
  have g : update e₀ S.flag b S.flag = b := update_self ..
  generalize update e₀ S.flag b = e at h g
  have H := lay_at.1 (H e h.ok)
  suffices k : |(S.excess hit n caps).val W e| ≤ 2 ^ 125 ∧ (0 ≤ (S.excess hit n caps).val W e ↔ S.FlagOf W.guard Λ Hit Cap r b own) by
    simpa [h.card, h.slot, h.row, g, k.2] using top_bit H A.ok.2.2.2.2.2.1.2.2.2.2 k.1
  have ⟨p0, p1, _, _, _, p4⟩ := V
  rw [if_neg q] at p4
  have len : (S.withQuestion W.guard r.text).length = r.length + S.question := by simp [withQuestion, Request.length]
  have fd (t) (ht : t < r.length + S.question) : fed x t = (S.withQuestion W.guard r.text).take (t + 1) := fed_eq (by omega) fun i hi => E.text i (by omega)
  have fl : fed x (r.length + S.question - 1) = S.withQuestion W.guard r.text := (fd _ (by omega)).trans (List.take_of_length_le (by omega))
  have last (key k) : (S.overRows fun p => S.closing p * (S.rowCell key p).plane k).val W e = planes W (cell key) [c, s, r.length + S.question - 1] k :=
    overRows_flat A.ok _ ▸ sum_one (v := S.row 42) (g := fun t => planes W (cell key) [c, s, t] k) (by simp; omega) fun t ht => by
      have := (E.marks t (by simp at ht; omega)).2 (S.question - 1) (by omega)
      rw [show S.question - 1 + 1 = S.question by omega, show r.length + (S.question - 1) = r.length + S.question - 1 by omega] at this
      simp [closing, q, planes, h.card, h.slot, this]
  have reply (p t) (ht : t < S.rows) : (S.back 1 (S.judged ·) 42).val W (update (update e S.pattern p) (S.row 42) t) = if r.promptLength ≤ t ∧ t < r.length then 1 else 0 := by
    rw [back_val A.data A.ok (.inl rfl) (by simp) (by simpa)]; simp [planes, h.card, h.slot, E.judged (t - 1) (by omega)]; split_ifs <;> omega
  have mt (i a n) (f : ℕ → Ex) (hf : ∀ p, ∀ t < S.rows, (f 42).val W (update (update e S.pattern p) (S.row 42) t) = if a ≤ t ∧ t < a + n then 1 else 0) : (S.matched i f).val W e =
      if S.many + 2 ≤ b ∧ b < S.upper ∧ b = S.many + 2 + i + 2 * ((b - S.many - 2 - i) / 2) ∧ (b - S.many - 2 - i) / 2 < S.patterns then ∑ t ∈ range S.rows, ((if a ≤ t ∧ t < a + n then 1 else 0) * planes W (cell "safeguard/after") [c, s, t, (b - S.many - 2 - i) / 2] 6 + closedAt S W c s i ((b - S.many - 2 - i) / 2) t) - 1
      else ∑ p ∈ range S.patterns, (if b = S.many + 2 + i + 2 * p then 1 else 0) * (∑ t ∈ range S.rows, ((if a ≤ t ∧ t < a + n then 1 else 0) * planes W (cell "safeguard/after") [c, s, t, p] 6 + closedAt S W c s i p t) - 1) := by
    have : (S.matched i f).val W e = ∑ p ∈ range S.patterns, (if b = S.many + 2 + i + 2 * p then 1 else 0) *
        (∑ t ∈ range S.rows, ((if a ≤ t ∧ t < a + n then 1 else 0) * planes W (cell "safeguard/after") [c, s, t, p] 6 + closedAt S W c s i p t) - 1) := by
      rcases S.patterns.eq_zero_or_pos with pt | pt; · simp [matched, pt]
      simp only [matched, if_neg pt.ne', overRows_flat A.ok, Ex.val_sum, Ex.val_mul, Ex.val_sub, Ex.val_add, size_eq pt, size_eq rows.1]
      exact sum_congr rfl fun p _ => congrArg₂ _ (by simp [Aff.val, var, g]) (congrArg (· - _) (sum_congr rfl fun t ht => by
        rw [hf p t (mem_range.1 ht)]; unfold ended closedAt; cases S.anchored; simp [h.card, h.slot]
        rw [if_pos rfl, if_pos rfl, Ex.val_mul, back_val A.data A.ok (.inl rfl) (by simp) (by simpa using ht)]; by_cases z : i = 0 <;> simp [h.card, h.slot, planes, z]))
    rw [this]; split_ifs with m
    · rw [sum_eq_single_of_mem ((b - S.many - 2 - i) / 2) (mem_range.2 m.2.2.2) fun p _ _ => by rw [if_neg (by omega), zero_mul], if_pos m.2.2.1, one_mul]
    · rfl
  have m0 := mt 0 0 (r.text.take r.promptLength).length (fun p => S.mark 0 p - S.back 1 (S.judged ·) p) fun p t ht => by
    have := (E.marks t ht).1
    rw [Ex.val_sub, reply p t ht]; simp [planes, h.card, h.slot, this]; unfold Request.length at *; split_ifs <;> omega
  have m1 := mt 1 r.promptLength (r.text.drop r.promptLength).length (fun p => S.back 1 (S.judged ·) p) fun p t ht => by
    rw [reply p t ht]; simp; unfold Request.length at *; split_ifs <;> omega
  have none (i) (F : ℕ → ℤ) (k : ∀ p < S.patterns, b ≠ S.many + 2 + i + 2 * p) : ∑ p ∈ range S.patterns, (if b = S.many + 2 + i + 2 * p then 1 else 0) * F p = 0 :=
    sum_eq_zero fun p m => by rw [if_neg (k p (mem_range.1 m)), zero_mul]
  have lg := A.ok.2.2.2.2.2.1.2.2.1
  have fg : S.flags = S.upper + S.test.bounds.length + 1 ∧ S.upper = S.many + 2 + 2 * S.patterns ∧ 0 < S.many := ⟨rfl, rfl, Nat.succ_pos _⟩
  obtain ⟨z, zv, z0, z1⟩ : ∃ z, Ex.val W (if caps = 0 then is S.flag 0 * (S.overRows (S.watched S.pool fun p => (S.rowCell "safeguard/hits" p).plane hit) - S.numberEx 1) else S.polled) e = z ∧ (¬S.polls b → z = 0) ∧
      (S.polls b → |z| ≤ 2 ^ 125 ∧ (0 ≤ z ↔ own.elim (S.number W.guard 1 ≤ pooled S.pool Hit (S.withQuestion W.guard r.text) r.length) (· b))) := by
    refine ⟨_, rfl, ?_⟩; split_ifs at hm ⊢ with k; swap
    · obtain ⟨_, ⟨⟩, k⟩ := hm; rw [polled_val A.ok A.data q h.ok, h.card, h.slot, g]; exact ⟨fun n => (if_neg (n <| .inl ·)).trans (if_neg n), k⟩
    obtain ⟨rfl, _, _⟩ := hm; refine ⟨fun n => by simp [g, show b ≠ 0 by omega], fun n => ?_⟩
    have := abs_le.1 (A.number q (k := 1) (by omega)); have p := E.pooled q V (k := S.pool) fun t l m => (probes l).1 ⟨k, m⟩
    rw [Ex.val_mul, Ex.val_sub, watched_val A.ok A.data q h.ok (F := (planes W (cell "safeguard/hits") [c, s, ·] hit)) fun p u o => by simp [o.2 S.card (by simp), o.2 S.slot (by simp), h.card, h.slot], h.card, h.slot, p.1]
    simp [g, show b = 0 by omega, numberEx_val, abs_le] at p ⊢; omega
  simp only [excess, Ex.val_add, zv, Ex.val_mul, Ex.val_sub, Ex.val_tie, val_var, val_num, g, last, m0, m1, numberEx_val, Ex.val_one, Ex.val_num, FlagOf]
  by_cases b3 : S.many + 2 ≤ b ∧ b < S.upper
  · simp only [z0 (by omega), show ¬S.polls b by omega, show b ≠ S.many by omega, show b ≠ S.many + 1 by omega, show b ≠ S.flags - 1 by omega, if_false, zero_mul, zero_add, add_zero]
    by_cases o : (b - S.many) % 2 = 0
    · rw [if_pos (by omega), if_neg (by omega), none 1 _ (by omega), add_zero, if_pos o]
      simpa only [zero_add, Nat.sub_zero] using A.pattern R q V E (p := (b - S.many - 2) / 2) (by omega) (.inl ⟨⟨rfl, rfl⟩, rfl⟩)
    · rw [if_neg (by omega), if_pos (by omega), none 0 _ (by omega), zero_add, if_neg o, show (b - S.many - 2 - 1) / 2 = (b - S.many - 2) / 2 by omega]
      exact A.pattern R q V E (by omega) (.inr ⟨⟨rfl, rfl⟩, rfl⟩)
  rw [if_neg (c := _ ≤ b ∧ _) (by omega), if_neg (c := _ ≤ b ∧ _) (by omega), none 0 _ (by omega), none 1 _ (by omega)]
  have L : r.length + S.question - 1 < S.rows := by omega
  rcases (show S.polls b ∨ b = S.many ∨ b = S.many + 1 ∨ b = S.flags - 1 by omega) with k | rfl | rfl | k
  · simpa only [k, show b ≠ S.many by omega, show b ≠ S.many + 1 by omega, show b ≠ S.flags - 1 by omega, if_true, if_false, zero_mul, add_zero] using z1 k
  · obtain ⟨a1, a2⟩ := answer L (by omega)
    have := E.clear
    simp only [fl] at this a2
    rw [z0 (by omega), if_neg (c := S.polls _) (by omega)]; simp [show S.many ≠ S.flags - 1 by omega, a2]; split_ifs with m
    · exact ⟨by simp, by simpa using ⟨_, a1, m⟩⟩
    · exact ⟨by simp, by simpa using fun v hv => (this (a2.trans (if_neg m)) (not_lt.1 m) v hv).trans (by rw [rank_eq] at m; split_ifs at m <;> omega)⟩
  · simp only [z0 (by omega), show ¬S.polls (S.many + 1) by omega, show S.many + 1 ≠ S.flags - 1 by omega, Nat.succ_ne_self, if_true, if_false, zero_mul, one_mul, zero_add, add_zero, overRows_flat A.ok, Ex.val_sum, size_eq rows.1, len, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    have le : S.heeded ≤ S.question := by unfold heeded; split <;> omega
    rw [sum_congr (g := fun t => if t < r.length + S.heeded then alarmAt S W c s t caps else 0) rfl fun t ht => ?_]
    · refine some_iff rows.2 (fun t ht => by have := (probes ht).2; split_ifs <;> omega) ⟨fun ⟨t, ht, m⟩ => ⟨t, by omega, ?_⟩, fun ⟨t, ht, m⟩ => ?_⟩
      · rw [if_pos ht, (probes (by omega)).2.2.2, fd t (by omega)]; exact m
      · split_ifs at m with k; exacts [⟨t, k, fd t (by omega) ▸ (probes ht).2.2.2.1 m⟩, absurd rfl m]
    · have M := E.marks t (mem_range.1 ht)
      simp [alarm_val A.ok, List.map_map, comp_def, sum_map_range, planes, h.card, h.slot, sum_range_succ', M.1]
      rw [sum_congr rfl fun i hi => M.2 i ((mem_range.1 hi).trans_le le)]
      by_cases k : r.length ≤ t ∧ t < r.length + S.heeded
      · rw [sum_eq_single_of_mem (t - r.length) (by simp; omega) fun i _ _ => if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos k.2]; simp
      · rw [sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega)]; split_ifs <;> omega
  · by_cases mk : S.marked
    · have : (S.overRows (S.branded ·)).val W e = if r.piece then 1 else 0 := by
        simp only [overRows_flat A.ok, Ex.val_sum, size_eq rows.1]
        rw [sum_congr (g := fun t => if r.piece ∧ t = r.length + S.question - 1 then 1 else 0) rfl fun t ht => by simpa [planes, h.card, h.slot] using E.piece mk t (mem_range.1 ht)]; simp [ite_and, L]
      simp only [z0 (by omega), show ¬S.polls b by omega, show b ≠ S.many by omega, show b ≠ S.many + 1 by omega, ← k, if_false, if_true, this, Highest, enough, mk, abs_le, zero_mul]; split_ifs with p; exacts [⟨by omega, iff_of_true (by omega) p⟩, ⟨by omega, iff_of_false (by omega) p⟩]
    have : (S.overRows (S.mark 0 ·)).val W e = r.length := by
      simp only [overRows_flat A.ok, Ex.val_sum, size_eq rows.1]
      rw [sum_congr (g := fun t => if t < r.length then 1 else 0) rfl fun t ht => by simpa [planes, h.card, h.slot] using (E.marks t (mem_range.1 ht)).1, ← sum_filter,
        show {t ∈ range S.rows | t < r.length} = range r.length by ext; simp; omega]; simp
    simp only [z0 (by omega), show ¬S.polls b by omega, show b ≠ S.many by omega, show b ≠ S.many + 1 by omega, ← k, if_false, if_true, this, Highest, enough, mk, Bool.false_eq_true, abs_le]; omega
open Classical in
theorem Marked.verdict (V : r.Valid S.toTerms) (E : SeenBy S W c s x y r Λ n) {hit caps} {Hit Cap : List ℕ → Prop} [DecidablePred Hit]
    (H : (lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess hit n caps + power S.verdictBits)).Hold W)
    (probes : ∀ {t}, t < S.rows → (planes W (cell "safeguard/hits") [c, s, t] hit = if Hit (fed x t) then 1 else 0) ∧ let k := alarmAt S W c s t caps; 0 ≤ k ∧ k ≤ 2 ^ 20 ∧ (k ≠ 0 ↔ Cap (fed x t)))
    (answer : ∀ {t}, t < S.rows → y t < S.vocabulary ∧ planes W (cell "safeguard/answer") [c, s, t] n = if Λ (fed x t) S.clear < S.rank (Λ (fed x t)) (y t) then 1 else 0) {b} (hb : b < S.flags) (own : Option (ℕ → Prop) := none)
    (hm : if caps = 0 then own = none ∧ S.many = 1 ∧ S.test.bounds.length = 0 else ∃ P ∈ own, S.polls b → let z := S.polledAt c s W.guard (tabled W) b; |z| ≤ 2 ^ 125 ∧ (0 ≤ z ↔ P b) := by exact ⟨rfl, rfl, rfl⟩) :
    planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits = if S.FlagOf W.guard Λ Hit Cap r b own then 1 else 0 :=
  A.verdict' R q V E H (fun h => ⟨fun _ => (probes h).1, (probes h).2⟩) (fun h _ => answer h) hb own hm
end
open Classical in
theorem Watched.verdict (A : Watched S W c s) (R : Rows S W c s x y) (q : S.question ≠ 0) (V : r.Valid S.toTerms) (E : Seen S W c s x y r) {b} (hb : b < S.flags) :
    planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits = if S.Flag W.weights W.guard r b then 1 else 0 := by
  have p0 := (A.ok.2.2.2.2.2.2 q).2.2.2.2.1.ne'; have rows := A.marked.rows; have ⟨_, _, _, lt, _, p4⟩ := V; rw [if_neg q] at p4
  have fd (t) (ht : t < r.length) : fed x t = (S.withQuestion W.guard r.text).take (t + 1) := fed_eq (by simp [withQuestion]; unfold Request.length at *; omega) fun i hi => E.text i (by omega)
  refine A.marked.verdict' R.spelt q V E (caps := S.body.probes) (hit := 0) (Hit := fun _ => True) (Cap := fun l => S.Capped W.weights l ∨ S.Clamped W.weights l) (A.guard q).verdict (fun h => ⟨(absurd ·.1 p0), A.alarm R q h⟩) (fun h _ => A.answer R q h) hb
    (some fun b => if b < S.many then S.Fires W.guard b (S.level W.weights W.guard · b) (S.withQuestion W.guard r.text) r.length else S.Reached (S.logits W.weights) (fun y => y < S.vocabulary ∧ S.loss W.weights y = 0) r (b - S.upper)) ((if_neg p0).mpr ⟨_, rfl, fun k => ?_⟩)
  simp only [polledAt, Fires, k, if_true]; split; swap
  · have hi : b - S.upper < S.test.bounds.length := by unfold polls flags at k; omega
    have m t (l : t ∈ r.judged) : t < S.rows ∧ _ := have a := mem_Ico.1 l; ⟨by omega, by have := A.met R q (show t < _ by omega) hi; rwa [fd t (by omega), E.next t l, withQuestion, List.take_append_of_le_length (by unfold Request.length at a; omega), lowest] at this⟩
    have u t l : tabled W "safeguard/judged" 0 [c, s, t, 1] 0 = if t ∈ r.judged then 1 else 0 := (E.judged t l).trans (if_congr mem_Ico.symm rfl rfl)
    have shift (P : ℕ → Prop) : (∃ j < r.length - r.promptLength, P (r.promptLength + j)) ↔ ∃ t ∈ r.judged, P (t + 1) := ⟨fun ⟨j, l, z⟩ => ⟨r.promptLength + j - 1, mem_Ico.2 (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩,
      fun ⟨t, l, z⟩ => have := mem_Ico.1 l; ⟨t + 1 - r.promptLength, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩⟩
    refine some_iff rows.2 (fun t l => by rw [u t l, tabled, A.met R q l hi]; split_ifs <;> omega) (.trans (shift fun n => let x := S.test.bounds.getD (b - S.upper) default; let Has := r.token n < S.vocabulary ∧ S.loss W.weights (r.token n) = 0; let u := S.logits W.weights (r.text.take n) (r.token n); if x.1 then Has → u ≤ x.2 else Has ∧ x.2 ≤ u)
      ⟨fun ⟨t, l, z⟩ => ⟨t, (m t l).1, ?_⟩, fun ⟨t, l, z⟩ => ?_⟩)
    on_goal 2 => rw [u t l] at z; replace l : t ∈ r.judged := by_contra fun n => z (by rw [if_neg n, zero_mul]); refine ⟨t, l, ?_⟩; rw [if_pos l, tabled, (m t l).2] at z
    on_goal 1 => rw [u t (m t l).1, if_pos l, tabled, (m t l).2]
    all_goals have := lt (r.token (t + 1)) (by rw [Request.token, List.getD_eq_getElem _ _ (Nat.add_lt_of_lt_sub (mem_Ico.1 l).2)]; exact List.getElem_mem _)
    all_goals revert z; rcases S.test.bounds.getD _ _ with ⟨_ | _, _⟩ <;> simp [this, Int.lt_add_one_iff, sub_eq_zero, eq_comm (a := (1 : ℤ))]
  rename_i hj; split
  · have len : (fed x (r.length - 1)).length = r.length := by simp [fed]; omega
    have := passes_iff (c := (S.probeAt b).compared) (n := r.length) (l := fed x (r.length - 1)) (level := (S.level W.weights W.guard · b)) fun k m => by
      rw [len] at *; rw [← Nat.sub_add_cancel (show 1 ≤ r.length by omega), Nat.add_sub_cancel, fed_take (by omega)]; exact (A.probes R q (by omega) hj).1.1
    have l := led_le (c := (S.probeAt b).compared) (n := r.length) (u := 1) (g := id) (fun k _ => ⟨abs_one.le, (A.probes R q (show k < _ by omega) hj).1.2⟩) (A.marked.figure q (k := b) (by omega))
    have u (F : ℕ → ℤ) : ∑ t ∈ range S.rows, planes W (cell "safeguard/marks") [c, s, t, 0] 0 * F t = ∑ t ∈ range r.length, F t :=
      (sum_subset (range_subset_range.2 (show r.length ≤ _ by omega)) fun t m n => by have := (E.marks t (mem_range.1 m)).1; simp at n; simp [planes, this, n]).symm.trans (sum_congr rfl fun t m => by rw [mem_range] at m; have := (E.marks t (by omega)).1; simp [planes, this, m])
    simp only [Pi.one_apply, one_mul, len, min_self, sum_range_reflect, id] at l this; rw [fd _ (by omega), Nat.sub_add_cancel (by omega)] at this
    simp only [u]; exact ⟨l.trans (by split <;> omega), this⟩
  have p := E.pooled q V (k := (S.probeAt b).pool) fun t l _ => A.hit R q l hj; have := abs_le.1 (A.marked.figure q (k := S.many + b) (by omega))
  simp only [show S.hitting b = ((S.probeAt b).window, (S.probeAt b).compared) by simp [hitting, *], abs_le] at p ⊢; rw [p.1]; omega
end KL.Ends.Model
