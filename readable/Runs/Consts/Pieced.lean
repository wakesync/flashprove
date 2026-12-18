-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
/- Numbers of 16 bits have two pieces, so a menu's tables have them if the gains are small. -/
open KL KL.Spec KL.Bf16 KL.Bf16.Frame KL.Says KL.Says.Fix
namespace Consts
theorem limbed_eq (w : ℕ) : let s := w / 128 % 256 - 1; limbed (limbOf w) = (-1) ^ (w / 2 ^ 15) * (w % 2 ^ 15 - 128 * s) * 2 ^ s := by
  intro s; simp only [Spec.limbed, limbOf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  rw [if_pos (by omega), mul_left_comm, ← pow_add, Nat.div_add_mod]
def wordFine (y : ℕ) : Bool := let w := Frame.wordOf y; let s := w / 128 - 1; w.ble 32767 && ((w - 128 * s) * 2 ^ s).beq (y * 2 ^ 81)
theorem fines : (List.range 55).all (fun s => (List.range 256).all fun a => wordFine (a * 2 ^ s)) = true := by kern
theorem eight (a) (h : a < 256) (s) (k : s < 55) : let y := a * 2 ^ s; let w := Frame.wordOf y; w < 2 ^ 15 ∧ limbed (limbOf w) = y * 2 ^ 81 ∧ limbed (limbOf (w + 2 ^ 15)) = -y * 2 ^ 81 ∧ (w = 0 → y = 0) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 fines s (List.mem_range.2 k)) a (List.mem_range.2 h); intro y w
  simp only [wordFine, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at this; change w ≤ _ ∧ (w - 128 * (w / 128 - 1)) * 2 ^ (w / 128 - 1) = y * _ at this; clear_value w y
  obtain ⟨b, c⟩ := this; have d := congrArg (Nat.cast : ℕ → ℤ) c; rw [Nat.cast_mul, Nat.cast_sub (by omega)] at d; push_cast at d
  refine ⟨by omega, ?_, ?_, fun z => by subst z; omega⟩ <;> rw [limbed_eq]
  · rw [show w / 2 ^ 15 = 0 by omega, show w / 128 % 256 = w / 128 by omega, show (w : ℤ) % 2 ^ 15 = w by omega]; linarith
  · rw [show (w + 2 ^ 15) / 2 ^ 15 = 1 by omega, show (w + 2 ^ 15) / 128 % 256 = w / 128 by omega, show ((w + 2 ^ 15 : ℕ) : ℤ) % 2 ^ 15 = w by omega]; linarith
theorem worth {top v : ℤ} {w} (lt : w < 2 ^ 16) (e : limbed (limbOf w) = v * 2 ^ 81) (le : |v| ≤ top * 2 ^ 52) : (worths top (2 ^ 16)).getD w none = some v := by
  rw [Array.getD_eq_getD_getElem?, worths, Array.getElem?_map, Array.getElem?_range, if_pos lt, Option.map_some, Option.getD_some, if_pos, e, Int.mul_ediv_cancel _ (by norm_num)]
  rw [abs_le] at le; simp only [Among.has, e, decide_eq_true_eq]; omega
theorem one {top x : ℤ} (le : |x| ≤ top * 2 ^ 52) (four : top ≤ 4) {y a s : ℕ} (e : y = a * 2 ^ s) (h : a < 256) (l : y ≤ x.natAbs) : (worths top (2 ^ 16)).getD (if x < 0 ∧ Frame.wordOf y ≠ 0 then Frame.wordOf y + 2 ^ 15 else Frame.wordOf y) none = some (if x < 0 then -y else y : ℤ) := by
    have b : (y : ℤ) ≤ top * 2 ^ 52 := by rw [Int.abs_eq_natAbs] at le; omega
    obtain ⟨a, h, s, k, rfl⟩ : ∃ a < 256, ∃ s < 55, y = a * 2 ^ s := by
      cases a; · exact ⟨0, h, 0, by omega, by simpa using e⟩
      refine ⟨_, h, s, (Nat.pow_lt_pow_iff_right one_lt_two).1 ?_, e⟩; rw [Nat.succ_mul] at e; omega
    obtain ⟨c, d, f, g⟩ := eight a h s k; generalize a * 2 ^ s = y at *
    split_ifs with u v v
    exacts [worth (by omega) f (by rwa [abs_neg, Nat.abs_cast]), absurd u.1 v, worth (by omega) (by rw [d, g (not_not.1 fun z => u ⟨v, z⟩)]; rfl) (by rwa [abs_neg, Nat.abs_cast]), worth (by omega) d (by rwa [Nat.abs_cast])]
theorem lowest {m s : ℕ} (few : m ≤ 2 ^ 16) : ∃ a < 256, m * 2 ^ s % 2 ^ ((m * 2 ^ s).log2 - 7) = a * 2 ^ s := by
    generalize hk : (m * 2 ^ s).log2 - 7 = k
    by_cases c : k ≤ s; · exact ⟨0, by omega, by rw [zero_mul]; exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 c).mul_left _)⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.1 c).le
    refine ⟨m % 2 ^ j, ?_, by rw [pow_add, Nat.mul_mod_mul_right]⟩
    rcases few.eq_or_lt with rfl | few
    · rw [← pow_add, Nat.log2_two_pow] at hk; obtain rfl : j = 9 := by omega
      decide
    have : (m * 2 ^ s).log2 < 16 + s := (Nat.log2_lt (by rintro z; rw [z] at hk; simp at hk; omega)).2 (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right few (by positivity))
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right two_pos (show j ≤ 8 by omega))
theorem splits_both {A x u v} (a : A.getD (pieceOf x 0) none = some u) (b : A.getD (pieceOf x 1) none = some v) (c : u + v = x) : splitsBy A x := by rw [splitsBy, a, b]; exact decide_eq_true c
theorem splits {top x : ℤ} {m s : ℕ} (e : x.natAbs = m * 2 ^ s) (few : m ≤ 2 ^ 16) (le : |x| ≤ top * 2 ^ 52) (four : top ≤ 4) : splitsBy (worths top (2 ^ 16)) x := by
  have up := Nat.lt_log2_self (n := x.natAbs); have dm := Nat.div_add_mod' x.natAbs (2 ^ (x.natAbs.log2 - 7))
  have high : x.natAbs / 2 ^ (x.natAbs.log2 - 7) < 256 := Nat.div_lt_of_lt_mul (up.trans_le (by rw [show 256 = 2 ^ 8 from rfl, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨a, h, low⟩ := lowest (s := s) few; rw [← e] at low
  have u := one le four (y := x.natAbs - x.natAbs % 2 ^ (x.natAbs.log2 - 7)) (s := x.natAbs.log2 - 7) (by omega) high (by omega); have v := one le four low h (by omega)
  have e (h) : pieceOf x h = let w := Frame.wordOf (if h = 0 then x.natAbs - x.natAbs % 2 ^ (x.natAbs.log2 - 7) else x.natAbs % 2 ^ (x.natAbs.log2 - 7)); if x < 0 ∧ w ≠ 0 then w + 2 ^ 15 else w := by rw [pieceOf, Nat.one_shiftLeft]
  generalize worths top _ = A at u v ⊢
  exact splits_both (by rw [e, if_pos rfl]; exact u) (by rw [e, if_neg one_ne_zero]; exact v) (by split <;> omega)
theorem splits_rounded {top n : ℤ} {x : ℝ} (e : Fix.rounded x = n / 2 ^ 52) (le : |x| ≤ 2) (two : 2 ≤ top ∧ top ≤ 4) : splitsBy (worths top (2 ^ 16)) n := by
  obtain rfl : sixteen (2 ^ 52 * x) = n := by rw [Fix.rounded, div_left_inj' (by norm_num)] at e; exact_mod_cast e
  generalize hy : 2 ^ 52 * x = y; have b : |y| ≤ 2 ^ 53 := by rw [← hy, abs_mul, abs_of_pos (by positivity)]; linarith
  have l := lost_le y; have s : lost y ≤ 53 := by
    by_contra c; have := (l.2 (by omega)).trans b; rw [pow_le_pow_iff_right₀ one_lt_two] at this; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' s
  have g (k : ℕ) (h : |y| ≤ 2 ^ (k + lost y)) : |sixteen y| ≤ 2 ^ k * 2 ^ lost y := by
    rw [pow_add, abs_le] at h; exact abs_le.2 ⟨neg_mul (_ : ℤ) _ ▸ (sixteen_grid y (-2 ^ k)).2 (by push_cast; linarith), (sixteen_grid y (2 ^ k)).1 (by push_cast; linarith)⟩
  have u := g j (hj ▸ b); rw [← pow_add, ← hj] at u; have v := g 16 (add_comm 16 _ ▸ l.1.le)
  refine splits (m := ⌊y / 2 ^ lost y + 1 / 2⌋.natAbs) (s := lost y) (by simp [sixteen, Int.natAbs_mul, Int.natAbs_pow]) ?_ (by omega) two.2
  rw [sixteen, abs_mul, abs_of_pos (a := (2 : ℤ) ^ _) (by positivity), mul_le_mul_iff_left₀ (by positivity), Int.abs_eq_natAbs] at v; exact_mod_cast v
def tame (x : Re) : Bool := x.ball.any fun a => |a.1| + a.2 ≤ 2
theorem tame_le {x} (h : tame x) : |x.val| ≤ 2 := by
  obtain ⟨a, u, h⟩ := (Option.any_eq_true ..).1 h; have := x.ball_ok u; have k : |(a.1 : ℝ)| + a.2 ≤ 2 := by exact_mod_cast of_decide_eq_true h
  have := abs_sub_abs_le_abs_sub x.val a.1; rw [abs_sub_comm] at *; linarith [abs_sub_comm x.val a.1]
def gains (Z : Frame) : Bool := !Z.rows.isEmpty && ((Z.kinds 1).all fun x => (List.range 64).all fun p => tame (Row.gain ⟨x.1, x.2, 1, none⟩ p)) && Z.rows.all fun r => (List.range (r.stepOf Z.turns + 1)).all fun k => tame (r.gain 0 * r.lateTerm k)
theorem pieced {Z : Frame} {top} (c : gains Z) (two : ∀ j, 2 ≤ top j ∧ top j ≤ 4) : Z.pieced top := decide_eq_true fun _ => by
  simp only [gains, Bool.and_eq_true, List.all_eq_true, List.mem_range] at c
  refine ⟨by simpa using c.1.1, ?_⟩
  simp only [piecedBy, rowsSplit, columnsSplit, List.all_map, List.all_flatMap, List.all_eq_true, Function.comp_def, id, Task.spawn, Bool.and_eq_true, List.mem_range]
  intro j hj r hr p hp t ht
  have zero := splits_rounded (n := 0) (rounded_zero.trans (by simp)) (by simp) (two j)
  have cut {x : ℤ} (h : splitsBy (worths (top j) (2 ^ 16)) x) : splitsBy (worths (top j) (2 ^ 16)) (if |x| ≤ 2 ^ 55 then x else 0) := by split; exacts [h, zero]
  suffices ∀ k < 2, splitsBy (worths (top j) (2 ^ 16)) (Z.valueBy Z.rows (.pure Z.made) j r (Z.tableAt Z.rows j r) (Z.moving j) t p k) from ⟨this 0 two_pos, this 1 one_lt_two⟩
  intro k hk; have lt : j < 2 := by simp at hj; omega
  rw [valueBy, List.getElem?_eq_getElem hr, Option.elim_some, tableAt]; generalize Option.elim _ _ _ = n
  split
  · refine cut ?_
    rw [if_pos rfl, show (j + 2 * n) % 2 = j by omega, show (j + 2 * n) / 2 = n by omega, show ((Thunk.pure Z.made).get.tables.getD j []) = (Z.kinds j).map (tableOf Z.turns j) by interval_cases j <;> rfl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    cases e : (Z.kinds j)[n]?; · simpa using zero
    rename_i x; rw [Option.map_some, Option.getD_some, show (tableOf Z.turns j x).getD p none = columnOf Z.turns (angleTerm p x.1) (if j = 0 then .num 1 else Row.gain ⟨x.1, x.2, 1, none⟩ p) by simp [tableOf, hp, Task.spawn]]
    cases u : columnOf _ _ _; · simpa using zero
    refine splits_rounded (columnOf_ok u ht hk).1 ?_ (two j)
    rw [abs_mul]; refine (mul_le_of_le_one_right (abs_nonneg _) (by split; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _])).trans ?_
    split; · simp [Re.val]
    obtain rfl : j = 1 := by omega
    exact tame_le (c.1.2 x (List.mem_of_getElem? e) p hp)
  split; swap; · exact zero
  refine cut ?_
  rw [if_neg (by simp), List.getD_cons_zero, List.getElem?_eq_getElem hr, Option.elim_some, if_neg (by simp), if_neg (by simp), if_neg ‹_›]
  split; · exact splits_rounded (rounded_one.trans (by norm_num)) (by simp) (two j)
  rw [show (Thunk.pure Z.made).get.stills.getD r #[] = stillOf Z.turns Z.rows[r] by simp [Frame.made, hr, Thunk.get, Thunk.pure], stillOf, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  generalize Row.stepOf _ (List.getD _ 1 0) = n; split; swap; · exact zero
  rw [Option.map_some, Option.getD_some]; cases u : numberOf _; · exact zero
  exact splits_rounded (number_ok u).1 (tame_le (c.2 _ (List.getElem_mem hr) _ ‹_›)) (two j)
theorem whole_pieced {X : Whole} (c : gains X.Z) : X.pieced := pieced c fun _ => by split <;> omega
end Consts
