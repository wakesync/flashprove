-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bent.lean: the curve that caps logits (functions/gained/format.py, CAP), and its rules in integers. -/
import KL.RaceKit
namespace KL.Ends.Bent
open Finset Spec
/-- By mark; the first isn't laid. A marker begins a run of pieces and has their width; the marks behind it number them. -/
def starts : List ℤ := [-4202496, -8192, -7168, 2048, 4096, 1024, 512, 1024, 2048, 5120, 1024, 7168, 8192, 2048, 12288, 16384]
def slopes : List ℤ := [0, 23, 49, 56, 148, 232, -21, -43, -91, 58, -21, 23, 11, -7, 1, 0]
def zeros : List ℤ := [0, 287, -727, 1550, -353, 278, 252, 503, 953, -460, -76, -287, -147, -4, -16, 0]
def lifts : List ℤ := [-1011126, -816795, -680224, 405011, 394123, 84848, 79645, 161058, 322184, 568050, 135310, 816566, 921486, 72416, 1031856, 1048450]
def widths : List ℤ := [36, 24, 25, 0, 0, 23, 0, 0, 0, 24, 0, 24, 25, 0, 26, 36]
def runs : List (ℕ × ℕ) := [(1, 2), (4, 3), (8, 1), (11, 1)]
/-- The pieces' marks, in order. -/
def codes : List ℤ := [0, 1, 2, 6, 10, 14, 16, 48, 80, 112, 144, 176, 208, 240, 256, 768, 1024, 2048, 6144, 8192, 16384]
def laid (l : List ℤ) : List ℤ := l.tail.zipWith (fun x w => if w = 0 then x else x - l.headD 0) widths.tail
def pick (l : List ℤ) (b : ℕ → ℤ) (f : ℕ) : ℤ := l.headD 0 + weigh b f (laid l)
def low (c : ℤ) : ℤ := 2 ^ 14 * pick starts (bit c) 0
def wide (c : ℤ) : ℕ := (pick widths (bit c) 0).toNat
def code (a : ℤ) : ℤ := (codes.find? fun c => a < low c + 2 ^ wide c).getD 16384
/-- **The curve**: straight pieces, level before the first and after the last. -/
def value (a : ℤ) : ℤ := let b := bit (code a); pick slopes b 0 * (a / 2 ^ 14 - pick zeros b 0) + pick lifts b 0
def ofWidth (w : ℕ) : List ℤ := widths.tail.map fun x : ℤ => if x = w then 1 else 0
def markers : List ℤ := widths.tail.map fun x => if x = 0 then 0 else 1
def inner : List ℤ := (starts.tail.dropLast ++ [0]).zipWith (· - ·) zeros.tail
def Marks (b : ℕ → ℤ) (f : ℕ) : Prop := prime ∣ weigh b f markers * (weigh b f markers - 1) ∧ ∀ q ∈ runs, prime ∣ (1 - b (f + q.1)) * weigh b (f + q.1 + 1) (.replicate q.2 1)
instance (b f) : Decidable (Marks b f) := by unfold Marks; infer_instance
def Point (b : ℕ → ℤ) (a : ℤ) : Prop := (Marks b 36 ∧ (∀ w ∈ [23, 24, 25, 26], prime ∣ weigh b 36 (ofWidth w) * tally b w (36 - w)) ∧ prime ∣ 2 ^ 14 * pick starts b 36 + spell b 0 36 - a) ∧ Bits b 51
abbrev lever (b : ℕ → ℤ) : ℤ := weigh b 36 inner + spell b 14 12
def planes (a : ℤ) : ℕ → ℤ := pack [(36, a - low (code a)), (15, code a)]

theorem Marks.mem {b} (h : Marks b 36) (B : Bits b 51) : spell b 36 15 ∈ codes := by
  simp only [Marks, runs, markers, widths, List.forall_mem_cons, List.tail, List.map, List.replicate, weigh, Int.reduceEq, if_true, if_false, Nat.reduceAdd, one_mul, zero_mul, add_zero, zero_add] at h
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := h
  have k : [36, 37, 40, 44, 46, 47, 49, 50, 38, 39, 41, 42, 43, 45, 48].Forall fun i => 0 ≤ b i ∧ b i ≤ 1 := List.forall_iff_forall_mem.2 fun i m => B.le (by revert i; decide)
  simp only [List.Forall] at k
  have n {x y : ℤ} (h : prime ∣ x * y) (a : -9 ≤ x ∧ x ≤ 9) (b : -9 ≤ y ∧ y ≤ 9) := never h (abs_le.2 a) (abs_le.2 b)
  replace h0 := n h0 (by omega) (by omega); replace h1 := n h1 (by omega) (by omega); replace h2 := n h2 (by omega) (by omega); replace h3 := n h3 (by omega) (by omega); replace h4 := n h4 (by omega) (by omega)
  have u : [36, 37, 40, 44, 46, 47, 49, 50, 38, 39, 41, 42, 43, 45, 48].Forall fun i => b i = 0 ∨ b i = 1 := List.forall_iff_forall_mem.2 fun i m => B i (by revert i; decide)
  iterate 15 all_goals (obtain ⟨x | x, u⟩ := (List.forall_cons ..).1 u <;> try omega)
  all_goals simp only [spell, sum_range_succ, sum_range_zero, Nat.reduceAdd, *]; decide
theorem marked : ∀ c ∈ codes, Marks (bit c) 0 := by decide +kernel
theorem pieces : ∀ c ∈ codes, let b := bit c; (|low c| ≤ 2 ^ 37 ∧ |pick slopes b 0| ≤ 2 ^ 8 ∧ |weigh b 0 inner| ≤ 2 ^ 14) ∧ (∀ w ∈ [23, 24, 25, 26], weigh b 0 (ofWidth w) = if w = wide c then 1 else 0) ∧
    (wide c = 36 ∧ pick slopes b 0 = 0 ∨ wide c ∈ [23, 24, 25, 26] ∧ weigh b 0 inner = pick starts b 0 - pick zeros b 0) ∧ (0 ≤ pick slopes b 0 ∧ -2 ^ 21 ≤ value (low c) ∧ value (low c + 2 ^ wide c - 1) ≤ 2 ^ 21) ∧
    ∀ d ∈ codes, d = c ∨ low d + 2 ^ wide d ≤ low c ∧ d < c ∨ low c + 2 ^ wide c ≤ low d ∧ c < d := by decide +kernel
theorem joined : ∀ c ∈ codes, low c ≤ -2 ^ 36 ∧ c = 0 ∨ ∃ d ∈ codes, d < c ∧ low d + 2 ^ wide d = low c := by decide +kernel
theorem value_zero : value 0 = 0 := by decide +kernel
variable {a c : ℤ} {b b' : ℕ → ℤ}
theorem code_spec (a) : code a ∈ codes ∧ (a < low (code a) + 2 ^ wide (code a) ∨ 2 ^ 36 < a ∧ code a = 16384) ∧ ∀ d ∈ codes, d < code a → low d + 2 ^ wide d ≤ a := by
  unfold code; cases h : codes.find? _ with
  | none => exact have k d m := not_lt.1 (of_decide_eq_false (Bool.eq_false_iff.2 (List.find?_eq_none.1 h d m))); ⟨by decide, .inr ⟨lt_of_lt_of_le (by decide +kernel) (k 16384 (by decide)), rfl⟩, fun d m _ => k d m⟩
  | some c =>
    obtain ⟨y, l, r, e, k⟩ := List.find?_eq_some_iff_append.1 h
    have s : codes.Pairwise (· < ·) := by decide
    rw [e] at s ⊢
    refine ⟨by simp, .inl (of_decide_eq_true y), fun d m lt => (List.mem_append.1 m).elim (fun m => by simpa using k d m) fun m => absurd lt (not_lt.2 ?_)⟩
    exact (List.mem_cons.1 m).elim Eq.ge fun m => (List.rel_of_pairwise_cons (List.pairwise_append.1 s).2.1 m).le
theorem code_eq (m : c ∈ codes) (h : low c ≤ a ∧ a < low c + 2 ^ wide c) : code a = c := by
  obtain ⟨x, y, z⟩ := code_spec a
  have := z c m; have := (show ∀ c ∈ codes, c ≤ 16384 by decide) c m
  rcases (pieces c m).2.2.2.2 _ x with k | k | k <;> omega
theorem low_le (h : -2 ^ 36 ≤ a) : low (code a) ≤ a := let ⟨x, _, z⟩ := code_spec a; (joined _ x).elim (·.1.trans h) fun ⟨d, m, u, v⟩ => v ▸ z d m u
theorem value_le (a) : |value a| ≤ 2 ^ 21 := by
  obtain ⟨x, y, z⟩ := code_spec a
  obtain ⟨-, -, k, ⟨s, u, v⟩, -⟩ := pieces _ x
  have p := two_pow_pos (wide (code a))
  rw [value, code_eq x (by omega)] at u v; rw [value]
  rcases k with k | k; · rw [k.2] at u v ⊢; rw [abs_le]; omega
  have : low (code a) ≤ a := (joined _ x).elim (fun e => absurd (e.2 ▸ k.1) (by decide +kernel)) fun ⟨d, m, u, v⟩ => v ▸ z d m u
  replace y := y.resolve_right fun e => absurd (e.2 ▸ k.1) (by decide +kernel)
  have := mul_le_mul_of_nonneg_left (show low (code a) / 2 ^ 14 ≤ a / 2 ^ 14 by omega) s; have := mul_le_mul_of_nonneg_left (show a / 2 ^ 14 ≤ (low (code a) + 2 ^ wide (code a) - 1) / 2 ^ 14 by omega) s
  rw [mul_sub] at *; rw [abs_le]; omega
theorem marks_congr (h : ∀ k < 15, b (36 + k) = bit c k) : (∀ l : List ℤ, l.length ≤ 15 → weigh b 36 l = weigh (bit c) 0 l) ∧ (Marks b 36 ↔ Marks (bit c) 0) := by
  have w (l : List ℤ) (k : l.length ≤ 15) : weigh b 36 l = weigh (bit c) 0 l := weigh_congr l fun i hi => by rw [h i (by omega), zero_add]
  refine ⟨w, and_congr (by rw [w _ (by decide)]) (forall₂_congr fun q m => ?_)⟩
  have : q.1 + 1 + q.2 ≤ 15 := by revert q; decide
  rw [h _ (by omega), zero_add, weigh_congr (b' := bit c) (first' := q.1 + 1) _ fun i hi => by rw [List.length_replicate] at hi; rw [← h _ (by omega)]; congr 1; omega]
/-- **The rules leave one setting**, with the curve's value. -/
theorem Point.forced (h : Point b a) : ∃ x, prime ∣ x - a ∧ |x| ≤ 2 ^ 38 ∧ (∀ k < 51, b k = planes x k) ∧ pick slopes b 36 * lever b + pick lifts b 36 = value x ∧ |pick slopes b 36| ≤ 2 ^ 8 ∧ |lever b| ≤ 2 ^ 15 := by
  obtain ⟨⟨m, q, z⟩, B⟩ := h
  have n := B.spell 36 15; have o := B.spell 0 36; have r := B.spell 14 12
  obtain ⟨w, -⟩ := marks_congr fun k hk => B.bit_spell (first := 36) (n := 15) hk
  replace m := m.mem B
  generalize e : spell b 36 15 = c at *
  obtain ⟨⟨p1, p2, p3⟩, p4, p5, -⟩ := pieces _ m
  have fit : spell b 0 36 < 2 ^ wide c := by
    rcases p5 with g | g; · exact g.1 ▸ o.2
    have := q _ g.1; have le : wide c ≤ 26 := by have := g.1; simp at this; omega
    have t := tally_le B (wide c) (36 - wide c)
    rw [w _ (by simp [ofWidth, widths]), p4 _ g.1, if_pos rfl, one_mul] at this
    rw [← Nat.add_sub_cancel' (show wide c ≤ 36 by omega), spell_add, show spell b (0 + wide c) _ = 0 from sum_eq_zero fun i hi => by
      rw [zero_add, (tally_zero B (by omega)).1 (zero_of_le this (by omega) (by omega)) i (mem_range.1 hi), mul_zero]]
    simpa using (B.spell 0 (wide c)).2
  have ce : code (low c + spell b 0 36) = c := code_eq m (by omega)
  simp (disch := decide) only [pick, lever, w] at z ⊢
  refine ⟨low c + spell b 0 36, z, by rw [abs_le] at *; omega, fun k hk => ?_, ?_, p2, by rw [abs_le] at *; omega⟩
  · simp only [planes, pack, ce, add_sub_cancel_left]; split_ifs with x y
    exacts [(congrArg b (zero_add k)).symm.trans (B.bit_spell x), by rw [← e, ← B.bit_spell y]; congr 1; omega, by omega]
  rw [value, ce]; rcases p5 with g | g
  · simp only [pick] at g ⊢; simp only [g.2, zero_mul]
  have le : wide c ≤ 26 := by have := g.1; simp at this; omega
  have := two_pow_le le; have := B.spell 0 14; have := B.spell 26 10
  have s : spell b 0 36 = spell b 0 14 + 2 ^ 14 * (spell b 14 12 + 2 ^ 12 * spell b 26 10) := (spell_add 14 22).trans (by rw [show spell b (0 + 14) 22 = _ from spell_add 12 10])
  rw [g.2, show pick starts (bit c) 0 - pick zeros (bit c) 0 + spell b 14 12 = (low c + spell b 0 36) / 2 ^ 14 - pick zeros (bit c) 0 by rw [low]; omega]; rfl
theorem Point.fill (B : Bits b 51) (h : |a| ≤ 2 ^ 36) (e : ∀ k, b k = planes a k) : Point b a := by
  obtain rfl := funext e
  obtain ⟨x, y, -⟩ := code_spec a
  rw [abs_le] at h
  have l := low_le h.1
  obtain ⟨-, p4, p5, -⟩ := pieces _ x
  have le : wide (code a) ≤ 36 := by rcases p5 with g | ⟨g, -⟩; exacts [g.1.le, by simp at g; omega]
  have := two_pow_le le
  obtain ⟨w, k⟩ := marks_congr (b := planes a) (c := code a) fun k hk => by simp [planes, pack, hk]
  have o : spell (planes a) 0 36 = a - low (code a) := spell_pack_head.trans (Int.emod_eq_of_lt (by omega) (by omega))
  refine ⟨⟨k.2 (marked _ x), fun u m => ?_, ⟨0, by rw [o, pick, w _ (by decide), low, pick]; ring⟩⟩, B⟩
  rw [w _ (by simp [ofWidth, widths]), p4 u m]; split_ifs with g; swap; · simp
  subst g
  rw [(tally_zero B (by omega)).2 fun i hi => ?_]; · simp
  rw [← zero_add (_ + i), B.bit_spell (n := 36) (by omega), o, ← bit_div, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp [bit]
end KL.Ends.Bent
