-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RaceFill.lean: the honest planes keep the rules of the two races. -/
import KL.ModelFill
namespace KL.Ends.Track
open Finset FlashProve Spec Model
variable {M : Manner} {low w : ℕ} {row : Row} {T : ℕ} {N : ℕ → ℤ} {own : ℕ} {rest : ℤ}
theorem Deep.fill {d : ℤ} {p} (B : ∀ n, Bits p n) (h : 0 ≤ d ∧ d < 2 ^ w) (a : ∀ k < w, p k = bit (stairRest depthRuns (low + 8) (d - if d = 0 then 0 else 1)) k) (b : ∀ k, p (w + k) = Manner.depthMark low d k) : Deep w low p d := by
  have x : 0 ≤ d - if d = 0 then 0 else 1 := by split_ifs <;> omega
  have r := (rest_le (l := depthRuns) (s := low + 8) x).1
  have e : spell p 0 w = _ := (spell_congr (first' := 0) fun k hk => by rw [zero_add, a k hk]).trans (spell_fit ⟨r.1, by split_ifs at * <;> omega⟩)
  have f := Stairs.fill (m := w) B x (fun i hi => by
    rw [b, Manner.depthMark, if_neg (c := i = 7) (by simp at hi; omega)]; split_ifs with y; exacts [((stair_low (by simp [y])).1 i).symm, rfl]) e
  refine ⟨⟨f.1, zero_dvd ?_, zero_dvd (by rw [← f.2, b]; simp [Manner.depthMark])⟩, B _⟩
  by_cases y : d = 0; swap; · simp [b, Manner.depthMark, y]
  refine mul_eq_zero_of_right _ ((tally_zero (B _) (.inl le_rfl)).2 fun i _ => ?_)
  by_cases g : i < w; · exact (B _).zero (by rw [e]; simp only [y, if_true] at *; omega) g le_rfl
  rw [zero_add, ← Nat.add_sub_cancel' (not_lt.1 g), b, Manner.depthMark, if_pos y]
theorem fill (z : (honest M low w row T N own rest).sized) (room : low + 15 ≤ w) (hT : T ≤ 320) (hN : ∀ u, 0 ≤ N u ∧ N u < 2 ^ 15)
    (few : ∀ m < M.members, ∀ h < M.heats, 0 ≤ row (M.heats * m + h) ∧ row (M.heats * m + h) + 2 ^ low * 2 ^ 14 ≤ 2 ^ w) : let A := honest M low w row T N own rest
    (∀ m < M.members, ∀ h < M.heats, ∀ k i, A.Point m h k i) ∧ (spell A.races 0 A.tall = bestHeat M low row T N ∧ spell A.races A.tall A.tall = bestMember M low row N own ∧ spell A.races (2 * A.tall) 9 = T) ∧
      (∀ u, spell (A.heat u) 0 15 = N u ∧ spell (A.final u) 0 15 = N (M.heats + u)) ∧ (0 ≤ rest ∧ rest < 2 ^ (A.tall + 4) → spell A.races (2 * A.tall + 9) (A.tall + 4) = rest) := by
  intro A
  obtain ⟨m0, m1, o, -, w1⟩ : 0 < M.members ∧ M.members ≤ 256 ∧ own < M.heats ∧ low < w ∧ w ≤ 62 := z
  have B := honest_bits M low w row T N own rest
  obtain ⟨n, rfl⟩ : ∃ n, w = low + 15 + n := ⟨w - (low + 15), by omega⟩
  have tl : A.tall = 16 + n := show low + 15 + n - low + 1 = _ by omega
  have p := two_pow_pos low; have q := two_pow_pos n
  have down {x : ℤ} (h : 0 ≤ x ∧ x + 2 ^ low * 2 ^ 14 ≤ 2 ^ (low + 15 + n)) : 0 ≤ x / 2 ^ low ∧ x / 2 ^ low ≤ 2 ^ 15 * 2 ^ n - 2 ^ 14 :=
    ⟨Int.ediv_nonneg h.1 p.le, Int.ediv_le_of_le_mul p (by rw [pow_add, pow_add] at h; linarith [h.2])⟩
  have tp (h) (hh : h < M.heats) := few _ ((first_spec M.members fun m => row (M.heats * m + h)).1 m0) h hh
  have one (h) (k) : 1 ≤ M.unmarked low row h k := le_trans (by simp [Manner.depthMark, Manner.top, largest]) (single_le_sum (f := fun m => 1 - Manner.depthMark low (M.top row h - row (M.heats * m + h)) k)
    (fun m _ => by have := depth_bits low (M.top row h - row (M.heats * m + h)) _ k k.lt_succ_self; omega) (mem_range.2 ((first_spec M.members fun m => row (M.heats * m + h)).1 m0)))
  have run (h) (hh : h < M.heats) : 0 ≤ M.runner low row T h ∧ M.runner low row T h / 2 ^ 6 ≤ 2 ^ 15 * 2 ^ n - 2 ^ 13 := by
    have l := logs_le (f := 0) (mark_bits massRuns 6 (M.mass low row T h - 4096) 40) le_rfl; have d := down (x := M.top row h) (tp h hh)
    have := mul_nonneg (Nat.cast_nonneg T) l.1; have := mul_le_mul (show (T : ℤ) ≤ 320 by omega) l.2 l.1 (by omega)
    have e : M.top row h / 2 ^ (low - 6) * 2 ^ (6 - low) / 2 ^ 6 = M.top row h / 2 ^ low := scaled_div ..
    unfold Manner.runner; omega
  have b0 : 0 ≤ bestHeat M low row T N ∧ bestHeat M low row T N < 2 ^ (16 + n) := by
    have i := (first_spec M.heats fun h => M.runner low row T h / 2 ^ 6 + N h).1 (by omega); have := run _ i; have := hN (firstMaximum M.heats fun h => M.runner low row T h / 2 ^ 6 + N h)
    simp only [bestHeat, largest, pow_add]; omega
  have b1 : 0 ≤ bestMember M low row N own ∧ bestMember M low row N own < 2 ^ (16 + n) := by
    have i := (first_spec M.members fun m => row (M.heats * m + own) / 2 ^ low + N (M.heats + m)).1 m0; have := down (few _ i _ o); have := hN (M.heats + firstMaximum M.members fun m => row (M.heats * m + own) / 2 ^ low + N (M.heats + m))
    simp only [bestMember, largest, pow_add]; omega
  have r0 : spell A.races 0 A.tall = _ := pack_at _ 0 _ _ _ rfl rfl (tl ▸ b0)
  have r1 : spell A.races A.tall A.tall = _ := pack_at _ 1 _ _ _ rfl rfl (tl ▸ b1)
  have r2 : spell A.races (2 * A.tall) 9 = T := pack_at _ 2 _ _ _ rfl (by simp [heatFields, tl]; omega) (by omega)
  have H (h f k x) (i) (a : f + k ≤ 45 + A.tall + A.width) (b c d) : spell (A.heat h) f k = x :=
    (spell_congr fun j hj => if_pos (show f + j < 45 + A.tall + A.width by omega)).trans (pack_at (heatFields M low (low + 15 + n) row T N h) i f k x b c d)
  have nz (u) : spell (A.heat u) 0 15 = N u ∧ spell (A.final u) 0 15 = N (M.heats + u) := ⟨H u _ _ _ 0 (by omega) rfl rfl (hN _), pack_at _ 0 _ _ _ rfl rfl (hN _)⟩
  refine ⟨fun m hm h hh k i => ?_, ⟨r0, r1, r2⟩, nz, pack_at _ 3 _ _ _ rfl (by simp [heatFields, tl]; omega)⟩
  have t := tp h hh; have f := few m hm h hh; have le := le_largest (fun m => row (M.heats * m + h)) hm
  have s2 : spell (A.heat h) (21 + A.tall) A.width = M.top row h := H h _ _ _ 2 (by omega) rfl (by simp [heatFields, tl]; omega) ⟨t.1, lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) t.2⟩
  have hot (i) (_ : i < 161) : A.degrees i 0 = if i = T / 2 then 1 else 0 := bit_when _
  have ms := weighed_le (i := T / 2) (by omega) fun k _ => And.intro (one h k) ((unmarked_le M low row h k).2.trans (show _ ≤ (256 : ℤ) by omega))
  have x : 0 ≤ M.mass low row T h - 4096 := by unfold Manner.mass; omega
  have rs := rest_le (l := massRuns) (s := 6) x
  rw [show fullest massRuns 6 = 982080 from rfl, show 6 + massRuns.length = 16 from rfl] at rs
  have mk (j) : A.heat h (45 + A.tall + A.width + j) = stairMark massRuns 6 (M.mass low row T h - 4096) j := (if_neg (Nat.not_lt.2 (Nat.le_add_right ..))).trans (congrArg _ (Nat.add_sub_cancel_left ..))
  have st := Stairs.fill (r := 29 + A.tall + A.width) (n := 16) (fun n => (B h 0 n).2.2.2.1) x (fun j _ => mk j) (H h _ _ _ 4 (by omega) rfl (by simp [heatFields, tl, show A.width = low + 15 + n from rfl]; omega) (by unfold Manner.mass at *; omega))
  have dp (m j) : A.depths m h (A.width + j) = Manner.depthMark low (M.top row h - row (M.heats * m + h)) j := (if_neg (Nat.not_lt.2 (Nat.le_add_right ..))).trans (congrArg _ (Nat.add_sub_cancel_left ..))
  refine ⟨s2 ▸ Deep.fill (fun n => (B m h n).2.2.2.2) ⟨sub_nonneg.2 le, show row _ - row (M.heats * m + h) < 2 ^ (low + 15 + n) by omega⟩ (fun _ c => if_pos c) (dp m), ⟨st.1, zero_dvd ?_, zero_dvd ?_, zero_dvd ?_, zero_dvd ?_, zero_dvd ?_, zero_dvd ?_⟩,
    (B 0 0 _).1, (B i 0 _).2.1, (B m 0 _).2.2.1, (B h 0 _).2.2.2.1⟩
  · simp only [dp]; exact sub_self _
  · simpa [sub_eq_zero] using sum_hot (show T / 2 < 161 by omega) hot 1
  · rw [sum_hot (by omega) hot, spell_high (k := 1) (fun n => (B 0 0 n).1) r2]; omega
  · have := one h 7; have := (unmarked_le M low row h 7).2
    rw [weighed (by omega) hot (C := M.unmarked low row h) fun _ _ => rfl, ← st.2, H h (21 + A.tall + A.width) 8 _ 3 (by omega) rfl (by simp [heatFields, tl, show A.width = low + 15 + n from rfl]; omega) (by omega), Manner.mass]; ring
  · have := run h hh; have := hN h; have : _ ≤ bestHeat M low row T N := le_largest (fun h => M.runner low row T h / 2 ^ 6 + N h) hh
    rw [H h 15 (6 + A.tall) _ 1 (by omega) rfl rfl (by rw [pow_add, tl]; omega), (nz h).1, r0, r2, spell_high (b := A.heat h) (k := A.low - 6) (n := A.width - (A.low - 6)) (fun n => (B h 0 n).2.2.2.1) (.trans (congrArg _ (Nat.add_sub_cancel' (show low - 6 ≤ low + 15 + n by omega))) s2),
      weigh_congr (first' := 0) logs fun j _ => (mk j).trans (by rw [zero_add]), Manner.runner, show A.low = low from rfl]; ring
  have g := few m hm _ o; have := mul_nonneg p.le (hN (M.heats + m)).1; have := Int.lt_mul_ediv_self_add (x := row (M.heats * m + own)) p; have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt b1.2) p.le
  have := mul_le_mul_of_nonneg_left (show _ ≤ bestMember M low row N own from le_largest (fun m => row (M.heats * m + own) / 2 ^ low + N (M.heats + m)) hm) p.le
  rw [show spell (A.final m) 15 (A.low + A.tall) = _ from pack_at _ 1 _ _ _ rfl rfl (by rw [pow_add, tl]; simp only [A, honest, mul_add, mul_sub] at *; omega), (nz m).2, r1]; simp only [A, honest]; ring
end KL.Ends.Track
