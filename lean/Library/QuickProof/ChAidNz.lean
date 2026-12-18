-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
QuickProof/ChAidNz.lean: the law of Quick/ChAidNz.
-/
import Quick.ChAidNz
import QuickProof.RunNoise
import QuickProof.NetsNoise
namespace Quick.Nz
open HashCore Quick.Nets Quick.Run Finset

theorem xor_ones {x n : ℕ} (h : x < 2 ^ n) : x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.sub_sub, Nat.add_comm 1 x, Nat.testBit_two_pow_sub_succ h]
  by_cases g : i < n
  · simp [g]
  · simp [g, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 g)))]

theorem flip_n (x : UInt64) (n : ℕ) (s m : UInt64) (hs : s.toNat = n) (hm : m.toNat = 2 ^ (n + 1) - 1) (hn : n < 32) (h : x.toNat < 2 ^ (n + 1)) :
    (x ^^^ ((x >>> s) * m)).toNat = if x.toNat < 2 ^ n then x.toNat else 2 ^ (n + 1) - 1 - x.toNat := by
  have e : (x >>> s).toNat = x.toNat / 2 ^ n := by rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [UInt64.toNat_xor, UInt64.toNat_mul, e, hm]
  split
  · rename_i g; rw [Nat.div_eq_of_lt g]; simp
  · rename_i g
    have := m.toNat_lt
    rw [show x.toNat / 2 ^ n = 1 from Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at h; omega), Nat.one_mul,
      Nat.mod_eq_of_lt (by omega), xor_ones h]

theorem lt_bit (k c : UInt64) (hk : k.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) : (k - c) >>> 63 = if k.toNat < c.toNat then 1 else 0 := by
  rw [← UInt64.toNat_inj]
  split <;> simp only [UInt64.toNat_shiftRight, UInt64.toNat_sub, UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod] <;> omega

theorem bl_eq {k j : ℕ} (h1 : 2 ^ j ≤ k) (h2 : k < 2 ^ (j + 1)) : Md.bitlength k = j + 1 := by
  have : k ≠ 0 := by have := Nat.two_pow_pos j; omega
  rw [Md.bitlength, if_neg this, (Nat.log2_eq_iff this).2 ⟨h1, h2⟩]

theorem tail_eq (D k : ℕ) (hD : D = 5 ∨ D = 10 ∨ D = 15) (h1 : 2 ^ (D + 10) ≤ k) (h2 : k < 2 ^ (D + 15)) :
    Md.bitlength (k / 2 ^ D * 2 ^ D) = Md.bitlength k ∧ 2 ^ 11 * (k / 2 ^ D * 2 ^ D) / 2 ^ Md.bitlength k = 2 ^ 11 * k / 2 ^ Md.bitlength k := by
  have c : ∃ i, (i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14) ∧ 2 ^ (D + i) ≤ k ∧ k < 2 ^ (D + i + 1) := by
    by_cases a : k < 2 ^ (D + 11); · exact ⟨10, by omega, h1, a⟩
    by_cases b : k < 2 ^ (D + 12); · exact ⟨11, by omega, Nat.not_lt.1 a, b⟩
    by_cases c : k < 2 ^ (D + 13); · exact ⟨12, by omega, Nat.not_lt.1 b, c⟩
    by_cases d : k < 2 ^ (D + 14); · exact ⟨13, by omega, Nat.not_lt.1 c, d⟩
    exact ⟨14, by omega, Nat.not_lt.1 d, h2⟩
  obtain ⟨i, hi, a, b⟩ := c
  rw [bl_eq a b, bl_eq (j := D + i)]
  all_goals rcases hD with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.reducePow, true_and] at * <;> omega

theorem rep_idx (W : UInt64) (hW : W.toNat < 2 ^ 32) :
    rep (idx W).toNat < 2 ^ 31 ∧ Md.noiseSlot (rep (idx W).toNat) = Md.noiseSlot W.toNat := by
  have e1 := flip_n W 31 31 0xFFFFFFFF rfl rfl (by decide) hW
  unfold idx
  dsimp only
  generalize W ^^^ _ = x at e1 ⊢
  have hx : x.toNat < 2 ^ 31 := by rw [e1]; split <;> omega
  have e2 := flip_n x 30 30 0x7FFFFFFF rfl rfl (by decide) hx
  generalize x ^^^ _ = k at e2 ⊢
  have hk : k.toNat < 2 ^ 30 := by rw [e2]; split <;> omega
  have es : (x >>> 30).toNat = x.toNat / 2 ^ 30 := by
    simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.shiftRight_eq_div_pow]
  generalize x >>> 30 = s at es
  have fin : ∀ (h j : ℕ), j < 4 → h = (s.toNat * 4 + j) * 32768 + k.toNat * 2 ^ (j * 5) / 32768 → k.toNat * 2 ^ (j * 5) < 2 ^ 30 →
      (j < 3 → 2 ^ 25 ≤ k.toNat * 2 ^ (j * 5)) → rep h < 2 ^ 31 ∧ Md.noiseSlot (rep h) = Md.noiseSlot W.toNat := by
    intro h j hj eh b1 b2
    have t : ∃ k', h % 32768 * 32768 / 2 ^ (h / 32768 % 4 * 5) = k' ∧ k' < 2 ^ 30 ∧ Md.bitlength k' = Md.bitlength k.toNat ∧
        2 ^ 11 * k' / 2 ^ Md.bitlength k.toNat = 2 ^ 11 * k.toNat / 2 ^ Md.bitlength k.toNat := by
      rw [show h / 32768 % 4 = j by omega, show h % 32768 = k.toNat * 2 ^ (j * 5) / 32768 by omega]
      have o : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases o with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reducePow] at b1 b2 ⊢
      · exact ⟨k.toNat / 2 ^ 15 * 2 ^ 15, by omega, by omega, tail_eq 15 _ (by omega) (by omega) (by omega)⟩
      · exact ⟨k.toNat / 2 ^ 10 * 2 ^ 10, by omega, by omega, tail_eq 10 _ (by omega) (by omega) (by omega)⟩
      · exact ⟨k.toNat / 2 ^ 5 * 2 ^ 5, by omega, by omega, tail_eq 5 _ (by omega) (by omega) (by omega)⟩
      · exact ⟨k.toNat, by omega, by omega, rfl, rfl⟩
    obtain ⟨k', t0, t1, t2, t3⟩ := t
    unfold rep Md.noiseSlot
    dsimp only
    rw [t0, show (if W.toNat < 2 ^ 31 then W.toNat else 2 ^ 32 - 1 - W.toNat) = x.toNat from e1.symm]
    by_cases g : x.toNat < 2 ^ 30
    · rw [if_pos g] at e2
      rw [if_pos (show h < 131072 by omega), if_pos (show k' < 2 ^ 31 by omega), if_neg (show ¬ 2 ^ 30 ≤ k' by omega),
        if_neg (show ¬ 2 ^ 30 ≤ x.toNat by omega), if_neg (by decide), if_neg (by decide), ← e2, t2, t3]
      exact ⟨by omega, rfl⟩
    · rw [if_neg g] at e2
      rw [if_neg (show ¬ h < 131072 by omega), if_pos (show 0x7FFFFFFF - k' < 2 ^ 31 by omega), if_pos (show 2 ^ 30 ≤ 0x7FFFFFFF - k' by omega),
        if_pos (show 2 ^ 30 ≤ x.toNat by omega), if_pos rfl, if_pos rfl, show 2 ^ 31 - 1 - (0x7FFFFFFF - k') = k' by omega,
        show 2 ^ 31 - 1 - x.toNat = k.toNat by omega, t2, t3]
      exact ⟨by omega, rfl⟩
  have m : ∀ y : UInt64, (y &&& 0x3FFFF).toNat = y.toNat % 2 ^ 18 := fun y => by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 18
  rw [lt_bit k _ (by omega) (by decide)]
  split <;> rename_i c <;> rw [lt_bit _ _ (by simp [Nat.shiftLeft_eq] at c ⊢; omega) (by decide)] <;> split <;> rename_i d
  · refine fin _ 3 (by decide) ?_ ?_ ?_ <;> simp [m, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at c d ⊢ <;> omega
  · refine fin _ 2 (by decide) ?_ ?_ ?_ <;> simp [m, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at c d ⊢ <;> omega
  · refine fin _ 1 (by decide) ?_ ?_ ?_ <;> simp [m, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at c d ⊢ <;> omega
  · refine fin _ 0 (by decide) ?_ ?_ ?_ <;> simp [m, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at c d ⊢ <;> omega

variable {tn : Array ℕ} {t : Tb}

/-- The entry of W. -/
def ent (tn : Array ℕ) (W : UInt64) : ℕ := tn[(slotQ W).toNat]!

theorem tb_some (ht : tbOf tn = some t) : t.a = fill 262144 (fun h => (entU tn (rep h).toUInt64).toUInt32) ∧ ∀ i : ℕ, tn[i]! < 2 ^ 25 := by
  have h : ∀ {a ok}, tbIf a ok = some t → t.a = a ∧ ok = true := fun h => by
    unfold tbIf at h
    split at h <;> cases h
    exact ⟨rfl, ‹_ ∧ _›.2⟩
  replace h := h ht
  refine ⟨h.1, fun i => ?_⟩
  by_cases g : i < tn.size
  · rw [getElem!_pos tn _ g]; simpa using Array.all_eq_true.1 h.2 _ g
  · rw [getElem!_neg tn _ g]; decide

theorem entU_ent (ht : tbOf tn = some t) (W : UInt64) : (entU tn W).toNat = ent tn W := by
  have := (tb_some ht).2 (slotQ W).toNat
  rw [entU, ent, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega

theorem at_idx (ht : tbOf tn = some t) (W : UInt64) (hW : W.toNat < 2 ^ 32) : t.at (idx W) = UInt64.ofNat (ent tn W) := by
  have q : ∀ V, slotQ V = slotU V := fun V => by simp only [slotQ, slotU, lenQ_eq]
  have m : idx W &&& 0x3FFFF = idx W := by unfold idx; rw [UInt64.and_assoc, UInt64.and_self]
  have l : (idx W).toNat < 2 ^ 18 := by rw [← m, UInt64.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right
  have ix : (idx W &&& 0x3FFFF).toUSize.toNat = (idx W).toNat := by
    have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> (rw [h]; try decide)
    rw [m, UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r1, r2⟩ := rep_idx W hW
  have rn : (rep (idx W).toNat).toUInt64.toNat = rep (idx W).toNat := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have e : ent tn (rep (idx W).toNat).toUInt64 = ent tn W := by
    rw [ent, ent, q, q, slotU_n _ hW, slotU_n _ (by omega), rn, r2]
  have b : ent tn W < 2 ^ 25 := (tb_some ht).2 _
  rw [← UInt64.toNat_inj, Tb.at]
  simp only [Array.uget, (tb_some ht).1, fill_getElem, ix, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, entU_ent ht, e, UInt64.toNat_ofNat']
  omega

/-- Limb l's lane r. -/
def Ac.tot (s : Ac) : ℕ → ℕ → UInt64
  | 0, 0 => s.a0_0 | 0, 1 => s.a0_1 | 0, 2 => s.a0_2 | 0, _ => s.a0_3
  | 1, 0 => s.a1_0 | 1, 1 => s.a1_1 | 1, 2 => s.a1_2 | 1, _ => s.a1_3
  | 2, 0 => s.a2_0 | 2, 1 => s.a2_1 | 2, 2 => s.a2_2 | 2, _ => s.a2_3
  | 3, 0 => s.a3_0 | 3, 1 => s.a3_1 | 3, 2 => s.a3_2 | 3, _ => s.a3_3
  | _, 0 => s.a4_0 | _, 1 => s.a4_1 | _, 2 => s.a4_2 | _, _ => s.a4_3

/-- The terms of lane r. -/
def lane (r : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ := if j % 4 = r then f j else 0

theorem lane_le (r B : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j ≤ B) (n : ℕ) : ∑ j ∈ range (4 * n), lane r f j ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, sum_range_add, show (n + 1) * B = n * B + B by rw [Nat.add_mul, Nat.one_mul]]
    generalize ∑ j ∈ range (4 * n), lane r f j = X at ih ⊢
    simp only [sum_range_succ, range_zero, sum_empty, Nat.zero_add, Nat.add_zero]
    have := hf (4 * n); have := hf (4 * n + 1); have := hf (4 * n + 2); have := hf (4 * n + 3)
    unfold lane
    split_ifs <;> omega

theorem lane_sum (f : ℕ → ℕ) (n : ℕ) : ∑ j ∈ range n, lane 0 f j + ∑ j ∈ range n, lane 1 f j + ∑ j ∈ range n, lane 2 f j + ∑ j ∈ range n, lane 3 f j =
    ∑ j ∈ range n, f j := by
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold lane
  split_ifs <;> omega

/-- Limb l of a. -/
def lim (a : F) (l : ℕ) : ℕ := a.val / 2 ^ (32 * l) % 4294967296

theorem m32_limb (x : ℕ) (a : F) (l : ℕ) : m32 (.ofNat x) (limb a l) = .ofNat (x * lim a l) := by
  rw [m32, UInt64.ofNat_mul]
  congr 1
  rw [← UInt64.toNat_inj, lo32_n, limb, lim, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega

theorem two_val (s : Acc) (l : ℕ) (a b c d : UInt64) :
    (two s (p32 l) (p32 (l + 1)) a b c d).val = s.val + (2 ^ (32 * l) * (a.toNat + b.toNat + c.toNat + d.toNat) : ℕ) := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  have e1 : ((a &&& 0xFFFFFFFF) + (b &&& 0xFFFFFFFF) + (c &&& 0xFFFFFFFF) + (d &&& 0xFFFFFFFF)).toNat =
      a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32 + c.toNat % 2 ^ 32 + d.toNat % 2 ^ 32 := by
    simp only [UInt64.toNat_add, lo32_n]; omega
  have e2 : ((a >>> 32) + (b >>> 32) + (c >>> 32) + (d >>> 32)).toNat = a.toNat / 2 ^ 32 + b.toNat / 2 ^ 32 + c.toNat / 2 ^ 32 + d.toNat / 2 ^ 32 := by
    simp only [UInt64.toNat_add, hi32_n]; omega
  rw [two, Acc.val_macU_lt _ _ (by rw [e2]; omega), Acc.val_macU_lt _ _ (by rw [e1]; omega), e1, e2, p32, p32, F.ofNat_eq,
    F.ofNat_eq, add_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mul_succ, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add]
  congr 3; omega

theorem lims (a : F) : ∑ l ∈ range 5, 2 ^ (32 * l) * lim a l = a.val := by
  have := a.isLt
  rw [F.p_lit] at this
  simp only [sum_range_succ, range_zero, sum_empty, lim, Nat.reduceMul, Nat.reducePow]
  omega

end Quick.Nz
