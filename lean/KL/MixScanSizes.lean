-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanSizes.lean: the sizes of the scan's numbers, and the words of its norm. -/
import KL.MixScanForced
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Scan
open Finset Function Spec Nemotron Dy
variable {K : Scan} {Z : Frame} {B : Batch} {i : ℕ} {w : Layer} {X : ℕ → ℕ → ℚ}

theorem Lies.margin {t p e r} (h : Lies t p e r) (k) : (0 ≤ margin t p e r k ∧ margin t p e r k ≤ 2 ^ 274) ∧ (k = 1 → margin t p e r k ≠ 0) := by
  obtain ⟨⟨-, l, -⟩, a, b⟩ := h
  have : (2 : ℚ) ^ e ≤ 2 ^ 12 := pow_le_pow_right₀ one_le_two l
  refine ⟨?_, by rintro rfl; exact (sub_pos.2 b).ne'⟩
  simp only [Scan.margin]; split_ifs at * <;> first | omega | (constructor <;> linarith)
theorem floor_is (s g t) : let f := floor Z w X s g t; f ≤ 252 ∧ ∀ k, |unit f * floored Z w X s g k t| ≤ 2 ^ 132 + 2 ^ 118 := by
  have l : floor Z w X s g t ≤ 252 := Nat.le_of_lt_succ (LT.lt.trans_eq (show _ < (List.range 253).length from List.findIdx_lt_length.2 ⟨252, by simp, decide_eq_true fun k _ => by
    have := abs_le.1 (silu_le (conv Z w X "scan_bc" [s, g, k] t)); simp only [Low, unit, full]; norm_num at this ⊢; constructor <;> linarith⟩) List.length_range)
  refine ⟨l, fun k => ?_⟩
  have := abs_le.1 (silu_le (conv Z w X "scan_bc" [s, g, k] t)); rw [← full] at this; rw [floored]
  have u : 0 < unit (floor Z w X s g t) ∧ unit (floor Z w X s g t) ≤ 2 ^ 119 := ⟨by rw [unit]; positivity, (div_le_iff₀ (by positivity)).2 ((pow_le_pow_right₀ one_le_two l).trans_eq (by norm_num))⟩
  generalize unit _ = y, full .. = v at *
  have a := mul_le_mul_of_nonneg_left (Int.floor_le (v / y + 1 / 2)) u.1.le; have b := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (v / y + 1 / 2)).le u.1.le
  rw [mul_add, mul_div_cancel₀ _ u.1.ne'] at a b; rw [abs_le]; constructor <;> linarith
variable (hZ : Z.width < 2 ^ 14) (hw : Plain Z w) (hX : ∀ t d, Short (X t d))
include hZ hw hX
theorem product_le (key l t) : |product Z w X key l t| ≤ 2 ^ 270 := (line_le hZ hw.norms.1 (hX t) (hw.short _) (hw.short _) _).2
theorem conv_fits (key l t) : scanGate.Fits (conv Z w X key l t) :=
  ⟨(add_le (sum_le (A := 2 ^ 128 * 2 ^ 270) (fun _ _ => mul_le (hw.short ..).2 (by split; exacts [product_le hZ hw hX .., by simp])) le_rfl) (hw.short ..).2).trans (show _ ≤ (2 : ℚ) ^ (402 : ℕ) by norm_num), by simp [scanGate]⟩
theorem placed (g h t) : ∃ p e r, Lies (argument Z w X g h t) p e r := lies (by
  have := abs_le.1 (add_le (product_le hZ hw hX "scan_step" [g, h] t) (hw.short "scan_bias" [g, h]).2); rw [argument, abs_le]; constructor <;> linarith)
theorem height_is (g h t) : (-40 * 2 ^ 20 ≤ log Z w X g h t ∧ log Z w X g h t ≤ 15 * 2 ^ 20) ∧ -40 * 2 ^ 20 ≤ height Z w X g h t ∧ height Z w X g h t < 23 * 2 ^ 20 := by
  obtain ⟨_, _, _, l⟩ := placed hZ hw hX g h t
  have := l.softly.2; have : 0 ≤ (walked Z w X g h t).1 ∧ (walked Z w X g h t).1 < _ := walk_lt ..; simp only [height, depth, log] at *; omega
omit hZ hw hX in
theorem walk_mono {d : ℕ → ℤ} (hd : ∀ t, 0 ≤ d t) {j t} (h : j ≤ t) : 2 ^ 51 * (walk d j).2 + (walk d j).1 ≤ 2 ^ 51 * (walk d t).2 + (walk d t).1 := by
  induction h with
  | refl => rfl
  | step _ ih => have := hd ‹ℕ›.succ; simp only [walk, Nat.succ_eq_add_one] at *; omega
theorem scanned_le (g c) {t} (ht : t < 8192) : |scanned Z w X g c t| ≤ 2 ^ 432 := by
  have small {y : ℤ} {n : ℕ} (h : 0 ≤ y ∧ y ≤ 2 ^ n) : |(y : ℚ) / 2 ^ n| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast h.1) (by positivity)), div_le_one (by positivity)]; exact_mod_cast h.2
  have q := (at_le (depth Z w X g (c / 64) t)).2.2.2
  simp only [scanned, mul_assoc _ (unit _), mul_div_assoc (w ..)]; rw [mul_sum (a := unit _), mul_sum]
  refine (add_le (sum_le (A := 2 ^ (15 : ℤ) * ((128 : ℕ) * ((2 ^ 132 + 2 ^ 118) * (2 ^ 132 + 2 ^ 118))) * 2 ^ 128) (fun j m => ?_) ht) (mul_le (mul_le (hw.short ..).2 (small (at_le _).2.2.1)) (nearest_short _).2)).trans (by norm_num)
  have u : |asked Z w X g (c / 64) t / 2 ^ 19 * window ((walked Z w X g (c / 64) t).2 - (walked Z w X g (c / 64) j).2) * (2 : ℚ) ^ (height Z w X g (c / 64) j / 2 ^ 20)| ≤ 2 ^ (15 : ℤ) := by
    have o : (walked Z w X g (c / 64) j).2 ≤ (walked Z w X g (c / 64) t).2 := (age_is (d := decays Z w X g (c / 64)) (fun _ => fading_le _) t j (by omega)).1
    have mono : 2 ^ 51 * (walked Z w X g (c / 64) j).2 + (walked Z w X g (c / 64) j).1 ≤ 2 ^ 51 * (walked Z w X g (c / 64) t).2 + (walked Z w X g (c / 64) t).1 := walk_mono (d := decays Z w X g (c / 64)) (fun _ => (fading_le _).1) (show j ≤ t by omega)
    have r (s) : 0 ≤ (walked Z w X g (c / 64) s).1 ∧ (walked Z w X g (c / 64) s).1 < 2 ^ 51 := by cases s <;> simp only [walked, walk] <;> omega
    have l := (height_is hZ hw hX g (c / 64) j).1.2; have := r j; have := r t
    obtain ⟨n, e⟩ : ∃ n : ℕ, depth Z w X g (c / 64) t / 2 ^ 20 = n := Int.eq_ofNat_of_zero_le (by unfold depth; omega)
    have n7 : n ≤ 7 := by unfold depth at e; omega
    have a : |(asked Z w X g (c / 64) t : ℚ) / 2 ^ 19| ≤ 2 ^ (-n : ℤ) := by
      have a : (asking.at (depth Z w X g (c / 64) t) : ℚ) ≤ 2 ^ 12 := by exact_mod_cast q.2
      have b : (0 : ℚ) ≤ asking.at (depth Z w X g (c / 64) t) := by exact_mod_cast q.1
      simp only [asked, e, Int.toNat_natCast]; push_cast; rw [abs_of_nonneg (by positivity)]; interval_cases n <;> norm_num <;> linarith
    unfold window; split; swap; · simp
    refine (mul_le (mul_le a (abs_of_pos (by positivity)).le) (abs_of_pos (by positivity)).le).trans ?_
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; refine zpow_le_zpow_right₀ one_le_two ?_
    unfold height; unfold depth at e ⊢; omega
  refine le_of_eq_of_le (congrArg _ ?_) (mul_le (mul_le u (sum_le (fun k _ => mul_le ((floor_is (Z := Z) (w := w) (X := X) 1 g t).2 k) ((floor_is (Z := Z) (w := w) (X := X) 0 g j).2 k)) le_rfl)) (show Short (entry Z w X g c j) from nearest_short _).2)
  rw [paired, sum_congr (f := fun k => unit _ * _ * _) rfl fun k _ => mul_mul_mul_comm .., ← mul_sum]; ring
omit hZ hw hX
theorem norm_fill (ok : K.frame.width < 2 ^ 14) {N} (hN : Normal K.frame N) {X : List ℕ → ℕ → ℚ} (hX : ∀ l d, Short (X l d)) : FillAt i (normTags "norm_scan") fun L => ∀ W, Beside (longData Z B) W L →
    (∀ e, Ok e → let g k := (Dy.sum piece (weights i "scan_numbers" [.num k, .on [piece]])).val L e; let Y := X [e B.card, e B.slot, row B e, e K.group]; (g 0 = ∑ j ∈ range 4, N [0, j] ∧ g 1 = ∑ j ∈ range 4, N [1, j]) ∧
      (Dy.sums [K.member, lane64] ((K.outs B i).value * (K.outs B i).value)).val L e = ∑ c ∈ range K.frame.width, Y c * Y c) → (K.normed' B i).Hold L := by
  choose m k T V h using fun l : List ℕ => factor_is ok hN (hX l)
  refine ((K.words B i).fill (fun l => let u : ℤ := (m l * 2 ^ k l) ^ 2; let v : ℤ := ((m l + 1) * 2 ^ k l) ^ 2; [(32, m l - 8192), (32, 16383 - m l), (224, 2 ^ k l), (224, 2 ^ (223 - k l)), (256, m l * 2 ^ k l), (480, u), (480, v),
    (576, T l), (576, V l - u * T l), (576, v * T l - V l - 1)]) (by simp [words, normWords]) (by simp [words, normWords])).imp fun L ⟨_, f, r⟩ W b hx => .all (List.forall_mem_cons.2 ⟨r _ W b (words_in (i := i).1 ""), List.forall_mem_singleton.2 fun e he => exactly_of ?_⟩)
  have H := here (B := B) he
  replace f := f [e B.card, e B.slot, row B e, e K.group]
  obtain ⟨⟨m0, m1, k0⟩, -, ⟨t, t0⟩, ⟨v, v0⟩, lo, hi⟩ := h [e B.card, e B.slot, row B e, e K.group]
  generalize hb : pack _ = p at f
  have s := spells_pack _ 0 fun j => (congrFun hb.symm _).trans (by rw [zero_add])
  generalize m _ = m at *; generalize k _ = k at *; generalize T _ = T at *; generalize V _ = V at *
  have p0 := two_pow_pos k; have p1 := two_pow_le k0; have p2 := two_pow_pos (223 - k); have p3 := two_pow_le (Nat.sub_le 223 k); have p4 : (2 : ℚ) ^ k * 2 ^ (223 - k) = 2 ^ 223 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  zify at lo hi
  have q (n : ℤ) (h : 0 ≤ n ∧ n ≤ 16384) : n * 2 ^ k ≤ 2 ^ 188 ∧ (n * 2 ^ k) ^ 2 ≤ (2 ^ 188) ^ 2 := have := (mul_le_mul h.2 p1 p0.le (by omega)).trans_eq (by norm_num); ⟨this, pow_le_pow_left₀ (mul_nonneg h.1 p0.le) this 2⟩
  have := q m (by omega); have := q (m + 1) (by omega); have : (0 : ℤ) ≤ (m * 2 ^ k) ^ 2 * T := by positivity
  have : ((m + 1 : ℤ) * 2 ^ k) ^ 2 * T ≤ 2 * ((m * 2 ^ k) ^ 2 * T) := by
    have := mul_le_mul_of_nonneg_right (show (m + 1 : ℤ) ^ 2 ≤ 2 * m ^ 2 by nlinarith) (show (0 : ℤ) ≤ (2 ^ k) ^ 2 * T by positivity); linarith
  simp only [Spells, Nat.reduceAdd] at s
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := s
  simp only [words, normWords, List.forall_mem_cons, Nat.reduceMul, s0 (by omega) (by omega), s1 (by omega) (by omega), s2 (by omega) (by omega), s3 (by omega) (by omega), s4 (by positivity) (by omega), s5 (by positivity) (by omega),
    s6 (by positivity) (by omega), s7 (by omega) (by omega), s8 (by omega) (by omega), s9 (by omega) (by omega)] at f
  reals [words, normWords, hx e he, H.tok, f, ← v]; push_cast
  exact ⟨by linarith, by linarith, by ring, by ring, by ring, by ring, by ring, by ring, nofun⟩
end KL.Bf16.Mix.Scan
