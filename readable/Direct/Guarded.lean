-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The safeguards' format on the committed rows. -/
import Direct.LaidGuard
import Direct.FormatRules
namespace Readable
open KL Bridge Function Model Finset Klv Allow.GuardRules HashCore.F128
open Ends (Player oneSlot)
open Direct
variable [M : Outline]
attribute [local irreducible] guardLayout

variable (fit : guardFits)
/-- Number j of the line behind the probe's. -/
def figureAt (words : ℕ → ZMod p128) (j : ℕ) : ZMod p128 := let per := (layers + 9) / 8
  ∑ i ∈ range 5, 65536 ^ i * words (rowWords * ((layers + 1) / per) + ((layers + 1) % per * volume channels + (5 * j + i)))
open Once in
/-- **What the safeguards' commit proof states** of the committed rows. -/
structure RowsFit (x y : ℕ → ZMod p128) : Prop where
  steps : ∀ n < 8 * (stepRows * rowWords), Among (-128) 127 (x n)
  words : ∀ n < 8 * rowWords, Among (-32896) 32639 (y n)
  question : ∀ k < M.terms.question, Among 0 (M.terms.vocabulary - 1) (figureAt y (2 + k))
  prompt : ∀ n ∈ M.terms.prompted, (∀ k < n, Among 0 (M.terms.vocabulary - 1) (figureAt y (3 + M.terms.question + k))) ∧
    ∀ x ∈ M.terms.start, figureAt y (3 + M.terms.question) = x
theorem among_least {a b : ℤ} {x : ZMod p128} (ha : -2 ^ 126 ≤ a := by norm_num) (hb : b ≤ 2 ^ 126 := by norm_num) : Once.Among a b x ↔ a ≤ x.valMinAbs ∧ x.valMinAbs ≤ b := by
  rw [← Once.among_small (least_small prime_eq x) ha hb]; erw [ZMod.coe_valMinAbs]
theorem by_card {P : ℕ → Prop} {m} : (∀ n < 8 * m, P n) ↔ ∀ a < 8, ∀ c < m, P (m * a + c) :=
  ⟨fun h a ha c hc => h _ (below ha hc), fun h n hn => Nat.div_add_mod n m ▸ h _ (Nat.div_lt_of_lt_mul (by omega)) _ (Nat.mod_lt _ (by omega))⟩
include fit
/-- Some rows have the format: all is 0 but for the prompt's first token. -/
theorem rowsFit_some {a b} (room : 2 ^ 23 ≤ a + 1 ∧ 8 * guardLayout.rows ≤ b + 1) (v : M.terms.start.getD 0 < M.terms.vocabulary ∧ M.terms.vocabulary ≤ 2 ^ 20) (some : M.terms.prompted ≠ some 0) :
    ∃ s, clip [a, b] s = s ∧ RowsFit (rawAt s 0) (rawAt s 1) := by
  obtain ⟨⟨f, g⟩, -, -, -, -, -, numbers⟩ := of_decide_eq_true fit; obtain ⟨_, _, _, ⟨-, -, le⟩, ⟨-, space⟩, -⟩ := guard_form fit
  generalize hx : M.terms.start.getD 0 = x at v
  obtain ⟨base, hb⟩ : ∃ base, base = rowWords * ((layers + 1) / ((layers + 9) / 8)) + (layers + 1) % ((layers + 9) / 8) * volume channels := ⟨_, rfl⟩
  let y (n : ℕ) : ℤ := if n = base + 5 * (3 + M.terms.question) then (x + 32896) % 65536 - 32896 else if n = base + 5 * (3 + M.terms.question) + 1 then (x + 32896) / 65536 else 0
  obtain ⟨s, c, h⟩ := spots_onto (F := ZMod p128) (fun x m => List.all_eq_true.1 f x (List.mem_append_right _ m)) g ⟨by simpa [rawSpots, rawSpot, spot] using room.1, room.2⟩ fun x n => if x.number = 1 then y n else 0
  have k {key i} (m : rawSpot key i ∈ rawSpots) (l : i < 2) (n) (hn : n < 8 * ([stepRows, 1][i]! * rowWords)) : rawAt s i n = if i = 1 then (y n : ZMod p128) else 0 := by
    have := h _ m n; rw [Spot.cell, (raw_spot fit key l).1, (raw_spot fit key l).2] at this; erw [Kept.limb_one] at this
    exact this (by simp only [tops, List.map, KL.volume_cons, volume_nil]; omega)
  have w (n) (hn : n < 8 * rowWords) : rawAt s 1 n = y n := k (.tail _ (.head _)) one_lt_two n (by simpa using hn)
  have z (j) (hj : j < 3 + M.terms.question + M.terms.prompted.getD 0) : figureAt (rawAt s 1) j = (if j = 3 + M.terms.question then x else 0 : ℤ) := by
    have (i) (m : i ∈ range 5) : rawAt s 1 (base + (5 * j + i)) = y (base + (5 * j + i)) := w _ (by
      have := mem_range.1 m; rw [hb, add_assoc, mul_comm _ (volume _)]
      exact below (Nat.div_lt_of_lt_mul (by omega)) ((below (Nat.mod_lt _ (by omega)) (by omega)).trans_le (space.trans le)))
    simp only [figureAt, ← add_assoc _ _ (5 * j + _), ← hb]
    rw [sum_congr rfl fun i m => by rw [this i m]]
    refine Eq.trans (b := ((∑ i ∈ range 5, 65536 ^ i * y (base + (5 * j + i)) : ℤ) : ZMod p128)) (by push_cast; rfl) (congrArg _ ?_)
    simp only [sum_range_succ, sum_range_zero, y]; clear * -; split_ifs <;> omega
  have t (j hj) : Once.Among 0 (M.terms.vocabulary - 1) (figureAt (rawAt s 1) j) := ⟨_, by split <;> omega, by split <;> omega, z j hj⟩
  refine ⟨s, c, fun n hn => ⟨0, by omega, by omega, (k (.head _) two_pos n hn).trans (by simp; rfl)⟩, fun n hn => ⟨y n, by unfold y; split_ifs <;> omega, by unfold y; split_ifs <;> omega, w n hn⟩, fun j hj => t _ (by omega), fun n m => ?_⟩
  rw [Option.mem_def.1 m] at z t some; have : n ≠ 0 := by simpa using some
  exact ⟨fun j hj => t _ (by simpa), fun u m => by rw [z _ (by simp; omega), if_pos rfl, ← hx, Option.mem_def.1 m]; simp⟩
section
variable {S : Ends.Model} (same : Matches S) (s : Blocks.Rows)
include same
theorem Matches.terms : S.many = 1 ∧ S.sunk = 128 ∧ S.question = M.terms.question ∧ S.prompted = M.terms.prompted ∧ S.start = M.terms.start ∧ ∀ j, S.shelf j = j := by
  obtain ⟨-, -, -, -, a, b, -⟩ := of_decide_eq_true fit
  simp [Ends.Model.many, Ends.Model.sunk, Ends.Model.shelf, same.manner, a, b]
theorem stored_eq {j} (h : j < 3 + M.terms.question + M.terms.prompted.getD 0) : let x := Allow.GuardRules.stored S rowWords S.channels (guardIn s) j
    x = S.figure (guardIn s) j ∧ figureAt (rawAt s 1) j = x := by
  obtain ⟨_, _, _, ⟨-, -, le⟩, ⟨-, room⟩, -⟩ := guard_form fit; have := (of_decide_eq_true fit).2.2.2.2.2.2
  have a : (layers + 1) / ((layers + 9) / 8) < 8 := Nat.div_lt_of_lt_mul (by omega)
  have e (i) (m : i ∈ range 5) : (layers + 1) % ((layers + 9) / 8) * volume channels + (5 * j + i) < rowWords := by
    have := mem_range.1 m; rw [mul_comm]; exact (below (Nat.mod_lt _ (by omega)) (by omega)).trans_le (room.trans le)
  simp only [Allow.GuardRules.stored, Ends.Model.figure, figureAt, first, Ends.Model.asker, same.cards, same.probes, same.channels, (same.terms fit).1, one_mul, add_assoc, Nat.reduceAdd, min_eq_right (Nat.le_sub_one_of_lt a), Int.cast_sum]
  refine ⟨sum_congr rfl fun i m => ?_, sum_congr rfl fun i m => ?_⟩ <;> rw [if_pos (e i m)]
  · have := mem_range.1 m; rw [words_view fit (by omega) (by omega)]
  · rw [word_rows fit a (e i m), pow_mul]; push_cast; norm_num
theorem guarded_iff (ok : S.ok) (small : S.prompted ≠ some 0 ∧ (S.prompted ≠ none → S.start.getD 0 ≤ 2 ^ 20)) :
    RowsFit (rawAt s 0) (rawAt s 1) ↔ Raw S rowWords S.channels (stepRows * rowWords) (guardIn s) ∧ Says.Facts.Ahead S (guardIn s) := by
  obtain ⟨many, sunk, q, pr, st, shelf⟩ := same.terms fit; have voc := small_vocabulary ok
  have pat : S.patterns ≠ 0 := by obtain ⟨_, _, _, -, -, ⟨-, -, e, pos, -⟩, -⟩ := guard_form fit; rw [same.patterns]; intro z; simp [e, z] at pos
  have a : (∀ n < 8 * rowWords, Once.Among (-32896) 32639 (rawAt s 1 n)) ↔ ∀ a < S.cards, ∀ c < rowWords, -32896 ≤ guardIn s 0 "safeguard/word_rows" [a, c] ∧ guardIn s 0 "safeguard/word_rows" [a, c] ≤ 32639 := by
    rw [by_card, same.cards]; exact forall₄_congr fun a ha c hc => by rw [word_rows fit ha hc, among_least]
  have b : (∀ n < 8 * (stepRows * rowWords), Once.Among (-128) 127 (rawAt s 0 n)) ↔ ∀ a < S.cards, ∀ c < stepRows * rowWords, -S.sunk ≤ guardIn s 0 "safeguard/step_rows" [a, c] ∧ guardIn s 0 "safeguard/step_rows" [a, c] ≤ 127 := by
    rw [by_card, same.cards, sunk]; exact forall₄_congr fun a ha c hc => by rw [step_rows fit ha hc, among_least]
  have few (w : ∀ n < 8 * rowWords, Once.Among (-32896) 32639 (rawAt s 1 n)) (j) : 2 * |Allow.GuardRules.stored S rowWords S.channels (guardIn s) j| < Spec.prime := by have := stored_small (pitch := S.channels) ok (a.1 w) j; rw [Spec.prime_val]; omega
  have c (w : ∀ n < 8 * rowWords, Once.Among (-32896) 32639 (rawAt s 1 n)) (j) (h : j < 3 + M.terms.question + M.terms.prompted.getD 0) : Once.Among 0 (M.terms.vocabulary - 1) (figureAt (rawAt s 1) j) ↔ 0 ≤ Allow.GuardRules.stored S rowWords S.channels (guardIn s) j ∧ Allow.GuardRules.stored S rowWords S.channels (guardIn s) j < S.vocabulary := by
    rw [(stored_eq fit same s h).2, ← same.vocabulary]; erw [Once.among_small (few w j) (by norm_num) (by omega)]; omega
  have d (w : ∀ n < 8 * rowWords, Once.Among (-32896) 32639 (rawAt s 1 n)) : (∀ n ∈ M.terms.prompted, (∀ k < n, Once.Among 0 (M.terms.vocabulary - 1) (figureAt (rawAt s 1) (3 + M.terms.question + k))) ∧
      ∀ x ∈ M.terms.start, figureAt (rawAt s 1) (3 + M.terms.question) = x) ↔ Says.Facts.Ahead S (guardIn s) := by
    simp only [Says.Facts.Ahead, Ends.Model.number, shelf, q, pr, st] at small ⊢
    refine forall₂_congr fun n m => ?_
    have z : M.terms.prompted.getD 0 = n := by rw [Option.mem_def.1 m]; rfl
    have : n ≠ 0 := fun e => small.1 (e ▸ m)
    refine and_congr (forall₂_congr fun k hk => by rw [c w (3 + M.terms.question + k) (by omega), (stored_eq fit same s (j := 3 + M.terms.question + k) (by omega)).1]) (forall₂_congr fun x u => ?_)
    have := small.2 (by simp [Option.mem_def.1 m]); rw [Option.mem_def.1 u] at this
    have y := stored_eq fit same s (j := 3 + M.terms.question) (by omega); rw [y.2, ← y.1]
    exact ⟨fun e => Spec.eq_of_small (Once.cast_eq.1 (e.trans (Int.cast_natCast x).symm)) (few w _) (by simp at this ⊢; omega), fun e => by rw [e, Int.cast_natCast]⟩
  exact ⟨fun h => have w := h.words; ⟨⟨a.1 w, fun _ => b.1 h.steps, fun k hk => by rw [many]; exact (c w (2 + k) (by omega)).1 (h.question k (q ▸ hk))⟩, (d w).1 h.prompt⟩,
    fun ⟨h, k⟩ => ⟨b.2 (h.rows pat), a.2 h.words, fun j hj => (c (a.2 h.words) (2 + j) (by omega)).2 (by simpa only [many] using h.question j (q ▸ hj)), (d (a.2 h.words)).2 k⟩⟩
theorem shaped_of_raw (h : Raw S rowWords S.channels (stepRows * rowWords) (guardIn s)) : S.Shaped (guardIn s) := by
  obtain ⟨many, sunk, q, pr, st, shelf⟩ := same.terms fit
  obtain ⟨_, _, _, ⟨-, -, le⟩, ⟨-, room⟩, ⟨-, -, size, -, deep⟩, -⟩ := guard_form fit; obtain ⟨j, d⟩ := (of_decide_eq_true fit).2.1.2
  refine ⟨fun i hi c hc => ?_, fun v hv p hp k hk => ?_, fun k hk => ?_⟩
  · rw [same.probes] at hi; rw [many, mul_one, same.channels] at hc
    rw [words_view fit hi hc, mul_comm]; exact h.words _ ((Nat.div_lt_of_lt_mul hi).trans_eq same.cards.symm) _ ((below (Nat.mod_lt _ (by omega)) hc).trans_le (room.trans le))
  · rw [same.lines] at hv; have hp' := same.patterns ▸ hp
    rw [steps_view fit hv hp' hk]
    exact h.rows (by omega) _ ((Nat.div_lt_of_lt_mul (by omega)).trans_eq same.cards.symm) _ ((below (below (Nat.mod_lt v (by omega)) hp') hk).trans_le (le_trans (by rw [size]; exact le_of_eq (by ring)) deep))
  · rw [Ends.Model.number, shelf, ← (stored_eq fit same s (j := 2 + k) (by omega)).1]; simpa only [many] using h.question k hk
end
theorem raw_pos : 0 < rowWords ∧ 0 < stepRows * rowWords := by
  obtain ⟨_, _, _, -, -, ⟨-, -, -, a, b⟩, -⟩ := guard_form fit; exact ⟨Nat.pos_of_mul_pos_left (a.trans_le b), a.trans_le b⟩
variable (s : Blocks.Rows) {T : Papers} {L : Setup} {P : Player} (hL : L.only .guard = [guardLaid]) (one : pairAt T L oneSlot = [P]) (same : Matches P.ends)
omit fit in
include hL in
theorem guard_tensors : tensors .guard (L.laid.getD 0 []) s = guardIn s :=
  tensors_only (L := L.toLayout) (L' := ⟨[], [guardLaid]⟩) (by rw [hL, Layout.only, List.map_singleton, List.filter_eq_self.2 fun x m => decide_eq_true (guardLaid_kind x m)]) 0 s
include hL one same
/-- In the place of Blocks.readFaults. -/
theorem guard_views : Blocks.Reads T L := by
  obtain ⟨many, -, q, pr, -⟩ := same.terms fit; have pos := raw_pos fit
  obtain ⟨_, _, _, ⟨-, -, le⟩, ⟨-, room⟩, ⟨-, -, size, some, deep⟩, -⟩ := guard_form fit; obtain ⟨-, ⟨-, d⟩, -, -, -, -, numbers⟩ := of_decide_eq_true fit
  simp only [Blocks.Reads, Blocks.Table.Views, Blocks.Table.values, Blocks.Table.raw, Blocks.tableOf, one, hL, raw_sizes fit, List.map, List.head?, Option.elim, List.foldl, Nat.zero_max, Blocks.sizesOf, Blocks.Sizes.Roomy,
    Blocks.Sizes.numbers, Blocks.Sizes.per, many, q, pr, same.probes, same.channels, same.lines, same.patterns, mul_one, List.getD_cons_zero, Nat.lt_one_iff, forall_eq, mul_zero, zero_add, add_zero]
  exact ⟨⟨⟨trivial, numbers, room.trans le⟩, d, by have := Nat.pos_of_mul_pos_left (size ▸ some); omega, pos.2, size ▸ deep⟩, fun s => ⟨fun i hi c hc => words_view fit hi hc s, fun v hv p hp k hk => steps_view fit hv hp hk s⟩⟩
variable (ok : P.ends.ok ∧ P.ends.question ≠ 0)
include ok
theorem guards_raw : guards T L s ↔ Raw P.ends rowWords P.ends.channels (stepRows * rowWords) (guardIn s) := by
  simp only [guards, guarding, guardingAt, Guards, one, hL, raw_sizes fit, List.map, List.head?, Option.elim, List.foldl, Nat.zero_max, guard_tensors s hL]
  rw [raw_iff (g := guardIn s) ok.1 ok.2 (raw_pos fit).1 (raw_pos fit).2 fun _ _ _ => least_small prime_eq _]
  exact and_iff_left_of_imp fun h => fun | 0, _, _, m => by cases m; exact guard_tensors s hL ▸ shaped_of_raw fit same s h | _ + 1, _, _, m => by cases m
/-- **The goal of the safeguards' commit proof**, without further settings. -/
theorem guards_iff (none : M.terms.prompted = none) : guards T L s ↔ RowsFit (rawAt s 0) (rawAt s 1) := by
  have := (same.terms fit).2.2.2.1.trans none
  rw [guards_raw fit s hL one same ok, guarded_iff fit same s ok.1 (by simp [this])]; simp [Says.Facts.Ahead, this]
/-- **The same with further settings** that make no number and no pattern public. -/
theorem shaped_iff {X : Says.Further} (k : X.toFacts.ok P.ends (Says.Further.cut T L)) (shown : X.steps.shown = [])
    (bare : X.reads.getD 0 none = none ∧ X.thresholds.getD 0 none = none ∧ X.counts.getD 0 none = none ∧ X.first = none) : (X.meaning T L).Shaped s ↔ RowsFit (rawAt s 0) (rawAt s 1) := by
  obtain ⟨many, -, q, -⟩ := same.terms fit
  have unread : X.toFacts.unread P.ends = [] := by simp only [Says.Facts.unread, many, List.range_one, List.flatMap_singleton, bare.1, Option.elim]
  have hold (g) : X.toFacts.Hold P.ends g := by simp only [Says.Facts.Hold, unread, many, Nat.lt_one_iff, forall_eq, bare]; simp
  have steps (g) : X.steps.Hold P.ends g := by simp [Says.Filed.Hold, shown]
  have w := (Blocks.widened_eq (L := L) s).trans (guard_tensors s hL)
  rw [guarded_iff fit same s ok.1 ⟨fun e => (k.2.2.2.2.2.2 0 e).1.false, fun e => let ⟨n, e⟩ := Option.ne_none_iff_exists'.1 e; (k.2.2.2.2.2.2 n e).2.2⟩]
  refine (and_congr_left' (guards_raw fit s hL one same ok)).trans (and_congr_right fun h => ⟨fun g => w ▸ (g.1.2 0 three_pos P (by simp [one])).2, fun a => ⟨⟨trivial, ?_⟩, fun _ m => ?_, ?_⟩⟩)
  · simp only [Says.Further.showing, one]; exact fun | 0, _, _, m => by cases m; exact ⟨hold _, w ▸ a⟩ | _ + 1, _, _, m => by cases m
  · simp [Says.Filed.Hold, shown]
  · have := (further_iff (P := X.steps) ok.1 ok.2 (raw_pos fit).1 (raw_pos fit).2 k (absurd shown) fun _ _ _ => least_small prime_eq _).2
      ⟨h, shaped_of_raw fit same s h, ⟨hold _, a, steps _⟩, fun j hj => (stored_eq fit same s (j := 2 * P.ends.many + j) (by omega)).1, by simp [Zeros, unread], absurd shown⟩
    simpa only [w, Says.Further.raw, Says.Further.rawData, Says.Further.filed, Says.Further.showing, Says.Further.marked, guarding, guardingAt, one, hL, raw_sizes fit, List.map, List.head?, Option.elim, List.foldl,
      Nat.zero_max, shown, if_true] using! this
end Readable
