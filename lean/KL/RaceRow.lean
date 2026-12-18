-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RaceRow.lean: the rules of one row's two races, in integers: what they force, and planes that keep them. -/
import KL.ModelKit
namespace KL.Ends
open Finset FlashProve Spec Model
/-- A row's sums, its next token's heat, and the planes of its tables. -/
structure Track extends Manner where
  (low width : ℕ) (row : Row) (own : ℕ)
  (races : ℕ → ℤ) (degrees final heat counts : ℕ → ℕ → ℤ) (depths : ℕ → ℕ → ℕ → ℤ)
namespace Track
variable (A : Track)
abbrev tall : ℕ := A.width - A.low + 1
abbrev half : ℤ := (A.members / 2 + 1 : ℕ)
def Deep (w low : ℕ) (p : ℕ → ℤ) (d : ℤ) : Prop := (Stairs p 0 w w (low + 8) depthRuns ∧ prime ∣ (1 - p (w + 7)) * tally p 0 (w + 7) ∧ prime ∣ d - (spell p 0 w + climbed p w (low + 8) depthRuns + p (w + 7))) ∧ Bits p (w + 8)
/-- The rules at member m, heat h, mark k and degree i. -/
def Point (m h k i : ℕ) : Prop := let w := A.width; let n := A.tall; let q := A.heat h; let f := A.final m; let b := A.races
  Deep w A.low (A.depths m h) (spell q (21 + n) w - A.row (A.heats * m + h)) ∧
  (Stairs q (29 + n + w) 16 (45 + n + w) 6 massRuns ∧ prime ∣ A.counts k h - (∑ m ∈ range A.members, (1 - A.depths m h (w + k)) - A.half) ∧
    prime ∣ ∑ i ∈ range 161, A.degrees i 0 - 1 ∧ prime ∣ ∑ i ∈ range 161, A.degrees i 0 * i - spell b (2 * n + 1) 8 ∧
    prime ∣ ∑ k ∈ range 8, (∑ i ∈ range 161, A.degrees i 0 * (fall i k + if k = 7 then 2 ^ 24 else 0)) * A.counts k h -
      (spell q (29 + n + w) 16 + climbed q (45 + n + w) 6 massRuns + 2 ^ 24 * spell q (21 + n + w) 8 - (A.half - 1) * (4096 + 2 ^ 24)) ∧
    prime ∣ spell q 15 (6 + n) + 2 ^ 6 * spell q 0 15 + (spell q (21 + n + (A.low - 6)) (w - (A.low - 6)) * 2 ^ (6 - A.low) + spell b (2 * n) 9 * weigh q (45 + n + w) logs) - (2 ^ 6 * (spell b 0 n + 1) - 1) ∧
    prime ∣ spell f 15 (A.low + n) + 2 ^ A.low * spell f 0 15 + A.row (A.heats * m + A.own) - (2 ^ A.low * (spell b n n + 1) - 1)) ∧
  Bits b (3 * n + 13) ∧ Bits (A.degrees i) 1 ∧ Bits f (w + 16) ∧ Bits q (85 + n + w)
def sized : Prop := 0 < A.members ∧ A.members ≤ 256 ∧ A.own < A.heats ∧ A.low < A.width ∧ A.width ≤ 62
section
variable (M : Manner) (low width : ℕ) (row : Row) (T : ℕ) (N : ℕ → ℤ) (own : ℕ)
def bestHeat : ℤ := largest M.heats fun h => M.runner low row T h / 2 ^ 6 + N h
def bestMember : ℤ := largest M.members fun m => row (M.heats * m + own) / 2 ^ low + N (M.heats + m)
def heatFields (h : ℕ) : List (ℕ × ℤ) := [(15, N h), (6 + (width - low + 1), 2 ^ 6 * (bestHeat M low row T N - N h + 1) - 1 - M.runner low row T h), (width, M.top row h), (8, M.unmarked low row h 7 - 1),
  (16, stairRest massRuns 6 (M.mass low row T h - 4096))]
/-- The honest planes, under noise N. -/
def honest (rest : ℤ) : Track := let n := width - low + 1
  { M with
    low, width, row, own
    races := pack [(n, bestHeat M low row T N), (n, bestMember M low row N own), (9, T), (n + 4, rest)]
    degrees i := bit (if i = T / 2 then 1 else 0)
    final m := pack [(15, N (M.heats + m)), (low + n, 2 ^ low * (bestMember M low row N own - N (M.heats + m) + 1) - 1 - row (M.heats * m + own))]
    heat h k := if k < 45 + n + width then pack (heatFields M low width row T N h) k else stairMark massRuns 6 (M.mass low row T h - 4096) (k - (45 + n + width))
    counts k h := M.unmarked low row h k - (M.members / 2 + 1 : ℕ)
    depths m h k := let d := M.top row h - row (M.heats * m + h); if k < width then bit (stairRest depthRuns (low + 8) (d - if d = 0 then 0 else 1)) k else Manner.depthMark low d (k - width) }
theorem honest_bits (rest) : let A := honest M low width row T N own rest; ∀ a b n, Bits A.races n ∧ Bits (A.degrees a) n ∧ Bits (A.final a) n ∧ Bits (A.heat a) n ∧ Bits (A.depths a b) n := fun a b n =>
  ⟨fun k _ => pack_bit _ k, bit_bits _ _, fun k _ => pack_bit _ k, fun k _ => by simp only [honest]; split_ifs; exacts [pack_bit _ k, mark_bits _ _ _ _ _ (Nat.lt_succ_self _)],
    fun k _ => by simp only [honest]; split; exacts [bit_bits _ _ _ k.lt_succ_self, depth_bits _ _ _ _ (Nat.lt_succ_self _)]⟩
theorem unmarked_le (h k) : 0 ≤ M.unmarked low row h k ∧ M.unmarked low row h k ≤ M.members := Bits.sum fun m _ => by have := depth_bits low (M.top row h - row (M.heats * m + h)) _ k k.lt_succ_self; omega
end
variable {A}
theorem Deep.forced {w low p d} (h : Deep w low p d) (hw : low < w ∧ w ≤ 62) {x} (e : x = spell p 0 w + climbed p w (low + 8) depthRuns + p (w + 7)) :
    (0 ≤ x ∧ x ≤ 2 ^ 80) ∧ (∀ k < 8, p (w + k) = Manner.depthMark low x k) ∧ spell p 0 w = stairRest depthRuns (low + 8) (x - if x = 0 then 0 else 1) := by
  obtain ⟨⟨a, b, -⟩, B⟩ := h
  have c := climbed_le (l := depthRuns) (s := low + 8) (m := w) B (by simp); have := B.spell 0 w; have := two_pow_le hw.2; have := two_pow_le (show low ≤ 62 by omega); have := tally_le B 0 (w + 7)
  have u := B (w + 7) (by omega)
  simp only [fullest, pow_add] at c
  have z : p (w + 7) = if x = 0 then 0 else 1 := by
    rcases never b (A := 1) (B := 2 ^ 10) (by rw [abs_le]; omega) (by rw [abs_le]; omega) with z | z; · split_ifs <;> omega
    have z := (tally_zero B (by omega)).1 z
    rw [climbed_zero fun i hi => by simpa using z (w + i) (by simp at hi; omega), spell, sum_eq_zero fun i hi => by rw [z i (by have := mem_range.1 hi; omega), mul_zero]] at e
    split_ifs <;> omega
  have f := a.forced (x := x - if x = 0 then 0 else 1) B (by omega) (by simp) (by omega) (by omega)
  refine ⟨by omega, fun k hk => ?_, f.2⟩
  unfold Manner.depthMark
  by_cases g : k = 7; · simp only [g, z, if_true]
  rw [f.1 k (by simp; omega), if_neg g]; split_ifs with y; exacts [(stair_low (by simp [y])).1 k, rfl]
theorem Deep.one {w low p p' d} (h : Deep w low p d) (h' : Deep w low p' d) (hw : low < w ∧ w ≤ 62) : ∀ k < w + 8, p' k = p k := fun k hk => by
  have a := h.forced hw rfl; have b := (h'.forced hw rfl).1
  have b := h'.forced hw (near_eq (sub_sub_sub_cancel_left _ _ d ▸ h'.1.2.2.sub h.1.2.2))
  by_cases g : k < w; · exact h.2.inj h'.2 (b.2.2.trans a.2.2.symm) k.zero_le (by omega)
  rw [← Nat.add_sub_cancel' (not_lt.1 g), a.2.1 _ (by omega), b.2.1 _ (by omega)]
theorem weighed {d h} (hd : d < 161) (hot : ∀ i < 161, A.degrees i 0 = if i = d then 1 else 0) {C : ℕ → ℤ} (c : ∀ k < 8, A.counts k h = C k - A.half) :
    ∑ k ∈ range 8, (∑ i ∈ range 161, A.degrees i 0 * (fall i k + if k = 7 then 2 ^ 24 else 0)) * A.counts k h = ∑ k ∈ range 8, fall d k * C k + 2 ^ 24 * C 7 - A.half * (4096 + 2 ^ 24) := by
  rw [sum_congr rfl fun k m => by rw [sum_hot hd hot, c k (mem_range.1 m)], ← (fall_le d hd).2]; simp [sum_range_succ]; ring
/-- **Each margin is the distance from the best.** -/
theorem forced (z : A.sized) (H : ∀ m < A.members, ∀ h < A.heats, ∀ k < 8, ∀ i < 161, A.Point m h k i) (small : ∀ k h, 2 * |A.counts k h| < prime) (few : ∀ m < A.members, ∀ h < A.heats, |A.row (A.heats * m + h)| ≤ 2 ^ 63)
    {T : ℕ} (hT : spell A.races (2 * A.tall) 9 = T) : (∀ h < A.heats, spell (A.heat h) 21 A.tall = spell A.races 0 A.tall - spell (A.heat h) 0 15 - A.runner A.low A.row T h / 2 ^ 6) ∧
      ∀ m < A.members, spell (A.final m) (15 + A.low) A.tall = spell A.races A.tall A.tall - spell (A.final m) 0 15 - A.row (A.heats * m + A.own) / 2 ^ A.low := by
  obtain ⟨m0, m1, o, w0, w1⟩ := z
  obtain ⟨-, ⟨-, -, d1, d2, -⟩, B, -⟩ := H 0 m0 _ o 0 (by omega) 0 (by omega)
  have D : Bits (A.degrees · 0) 161 := fun i hi => (H 0 m0 _ o 0 (by omega) i hi).2.2.2.1 0 one_pos
  have := D.sum
  obtain ⟨d, hd, hot⟩ := D.one_hot (near_eq d1)
  have n0 := two_pow_le (show A.tall ≤ 63 by unfold tall; omega); have := two_pow_le w1
  have b0 := B.spell 0 A.tall; have b1 := B.spell A.tall A.tall; have := B.spell (2 * A.tall) 9; have := B.spell (2 * A.tall + 1) 8
  rw [sum_hot hd hot] at d2
  obtain rfl : d = T / 2 := by have := B.floor (hT.symm.trans (spell_add 1 8)); have := near_eq d2; omega
  refine ⟨fun h hh => ?_, fun m hm => ?_⟩
  · obtain ⟨-, ⟨s, -, -, -, ms, mg, -⟩, -, -, -, Q⟩ := H 0 m0 h hh 0 (by omega) 0 (by omega)
    have := Q.spell (21 + A.tall) A.width
    generalize ht : spell (A.heat h) (21 + A.tall) A.width = top at *
    have P (m) (hm : m < A.members) : 0 ≤ top - A.row (A.heats * m + h) ∧ ∀ k < 8, A.depths m h (A.width + k) = Manner.depthMark A.low (top - A.row (A.heats * m + h)) k := by
      have p := (H m hm h hh 0 (by omega) 0 (by omega)).1; have a := (p.forced ⟨w0, w1⟩ rfl).1; have := abs_le.1 (few m hm h hh)
      simp only [ht] at p; have b := p.forced ⟨w0, w1⟩ (near_eq p.1.2.2); exact ⟨b.1.1, b.2.1⟩
    let C k := ∑ m ∈ range A.members, (1 - Manner.depthMark A.low (top - A.row (A.heats * m + h)) k)
    have c (k) : 0 ≤ C k ∧ C k ≤ 256 := (Bits.sum fun m _ => by have := depth_bits A.low (top - A.row (A.heats * m + h)) _ k k.lt_succ_self; omega).imp_right (·.trans (by omega))
    rw [weighed hd hot (C := C) fun k hk => eq_of_small (by have := (H 0 m0 h hh k hk 0 (by omega)).2.1.2.1; rwa [sum_congr rfl fun m x => by rw [(P m (mem_range.1 x)).2 k hk]] at this) (small ..) (by have := c k; rw [abs_le, half]; omega)] at ms
    have := weighed_le hd fun k _ => c k; have := c 7; have := Q.spell (29 + A.tall + A.width) 16; have := Q.spell (21 + A.tall + A.width) 8
    have cl := climbed_le (l := massRuns) (s := 6) (m := 45 + A.tall + A.width) Q (by simp; omega)
    rw [show fullest massRuns 6 = 982080 from rfl] at cl
    have ms := near_eq ms
    obtain ⟨m, hm, y⟩ := exists_of_sum_ne (show C 7 ≠ 0 by omega)
    have tp : A.top A.row h = top := le_antisymm (largest_le m0 fun m hm => sub_nonneg.1 (P m hm).1) (le_trans (by unfold Manner.depthMark at y; split_ifs at y <;> omega) (le_largest (fun m => A.row (A.heats * m + h)) hm))
    have f := (s.forced (x := A.mass A.low A.row T h - 4096) Q (by unfold tall; omega) (by simp; omega) (by omega) (by simp only [Manner.mass, Manner.unmarked, tp, C] at *; omega)).1
    have up := Q.floor (first := 21 + A.tall) (n := A.low - 6) (y := spell (A.heat h) (21 + A.tall + (A.low - 6)) (A.width - (A.low - 6))) (ht.symm.trans (by rw [← spell_add, Nat.add_sub_cancel' (by omega)]))
    have lg := logs_le Q (f := 45 + A.tall + A.width) (by omega); have := Q.spell 15 (6 + A.tall); have := Q.spell 0 15
    have := abs_le.1 (abs_mul_le ((Q.abs_spell (21 + A.tall + (A.low - 6)) (A.width - (A.low - 6))).trans (two_pow_le (show _ ≤ 62 by omega))) ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (Nat.sub_le 6 A.low))))
    have := abs_le.1 (abs_mul_le (B.abs_spell (2 * A.tall) 9) (abs_le.2 (show -1422 ≤ _ ∧ _ from ⟨le_trans (by omega) lg.1, lg.2⟩)))
    have := two_pow_le (show 6 + A.tall ≤ 69 by unfold tall; omega)
    have mg := near_eq mg
    rw [← Q.floor (first := 15) (n := 6) (spell_add 6 A.tall), ← margin_div, Manner.runner, tp, up, ← hT, ← weigh_congr (b := A.heat h) (first := 45 + A.tall + A.width) logs fun k hk => by rw [zero_add]; exact f k hk]
    congr 1; omega
  obtain ⟨-, ⟨-, -, -, -, -, -, mg⟩, -, -, Q, -⟩ := H m hm _ o 0 (by omega) 0 (by omega)
  have e : A.low + A.tall = A.width + 1 := by unfold tall; omega
  have := Q.spell 15 (A.low + A.tall); have := two_pow_le (show A.low + A.tall ≤ 63 by omega); have := abs_le.1 (few m hm _ o); have l := (abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (show A.low ≤ 61 by omega))
  have := abs_le.1 (abs_mul_le l (Q.abs_spell 0 15)); have := abs_le.1 (abs_mul_le l (show |spell A.races A.tall A.tall + 1| ≤ 2 ^ 63 by rw [abs_le]; omega))
  rw [← Q.floor (first := 15) (n := A.low) (spell_add A.low A.tall), ← margin_div]
  congr 1; linear_combination near_eq mg
end Track
end KL.Ends
