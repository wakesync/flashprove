-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Bytes, words and bits of elements of E: what the instructions of the group view compute, in the terms of KL's views. -/
import FV.Lower.Known
import KL.BinKit
import KL.BinLaw
import QuickProof.RunHash
namespace FV.Low.View
open KL (In)
open KL.Bin (word coinE ofBits)
open FV.Op.View (entry bytesOf)
open FlashProve.Compiler (Bytes number littleEndian)
open HashCore.F128 (p128 p128_gt)

theorem entry_eq (b : Bytes) (width j) : entry b width j = number b / 2 ^ (8 * (width * j)) % 2 ^ (8 * width) :=
  (Quick.Run.ofLE_take _ _).trans (congrArg (· % _) (Quick.Run.ofLE_drop _ _))
theorem val_word {n : ℕ} (h : n < 2 ^ 64) : (n : Z).val = n := ZMod.val_cast_of_lt (by have := p128_gt; omega)
theorem val_entry (b : Bytes) (j) : (entry b 8 j : Z).val = entry b 8 j := val_word (by rw [entry_eq]; omega)

theorem bit_eq (v : Val) (i) : v.bit i = ((number v.bytes).testBit i).toNat := by
  have byte : v.byte (i / 8) = number v.bytes / 2 ^ (8 * (i / 8)) % 2 ^ 8 := by
    have step : number v.bytes / _ = v.byte (i / 8) + _ := (Quick.Run.ofLE_drop _ _).symm.trans (Quick.Run.ofLE_drop_step v.bytes (i / 8))
    have := v.byte_lt (i / 8)
    rw [step]; omega
  rw [Val.bit, ← Nat.toNat_testBit, byte, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Nat.mod_add_div]; rfl

theorem word_bit (v : Val) {k} (h : k < 64) (j) : v.bit (k + 64 * j) = ((entry v.bytes 8 j).testBit k).toNat := by
  rw [bit_eq, entry_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true h, ← mul_assoc]; rfl

theorem entry_written (g : ℕ → KL.E) {n j h} (lt : j < n) (le : h ≤ 1) :
    entry ((List.range n).flatMap fun j => bytesOf (g j)) 8 (2 * j + h) = ((g j).co h).toNat := by
  have len (x) : (littleEndian 8 x).length = 8 := Quick.Run.le_length ..
  have back (a : HashCore.Bf) : number (littleEndian 8 a.toNat) = a.toNat := (Quick.Run.ofLE_le ..).trans (Nat.mod_eq_of_lt a.v_lt)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_of_lt lt)
  rw [entry, List.range_add, List.range_succ, List.append_assoc, List.flatMap_append, mul_add, ← List.drop_drop,
    List.drop_left' (by simp [bytesOf, len]; omega), List.singleton_append, List.flatMap_cons, bytesOf, List.append_assoc]
  interval_cases h
  · rw [mul_zero, List.drop_zero, List.take_left' (len _), back]; rfl
  · rw [List.drop_left' (len _), List.take_left' (len _), back]; rfl

/-- The bits of a table's words. -/
theorem written_ok {ν : Values} {r n} : (emit .view 4 [r] [n]).Post ν fun b => ∀ j < n, ∀ h ≤ 1, ∀ k < 64,
    (ν b).bit (k + 64 * (2 * j + h)) = ((((ν r).e j).co h).toNat.testBit k).toNat :=
  emit_ok.mono fun b same j lt h le k hk => by rw [word_bit _ hk, same]; exact congrArg (fun x => (Nat.testBit x k).toNat) (entry_written _ lt le)

theorem co_ofBits (n : ℕ → Bool) {h k} (le : h ≤ 1) (lt : k < 64) : ((ofBits n).co h).toNat.testBit k = n (64 * h + k) := by
  have whole (a : KL.E) : ofBits (fun i => (a.co (i / 64)).toNat.testBit (i % 64)) = a := by
    refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) (KL.Bin.words a)
    rw [KL.Bin.word_bits, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    simp only [show (64 * h + i) / 64 = h by omega, show (64 * h + i) % 64 = i by omega]; ring
  simpa only [show (64 * h + k) / 64 = h by omega, show (64 * h + k) % 64 = k by omega] using
    KL.Bin.ofBits_inj (whole (ofBits n)) (64 * h + k) (by unfold KL.extTop; omega)

/-- View 3 of 128 bits. -/
theorem column_sum (n : ℕ → Bool) :
    ∑ k ∈ Finset.range 128, ((n k).toNat : KL.E) * (KL.Bin.y ^ (k / 64) * KL.Bin.x ^ (k % 64)) = coinE 128 fun k => n k := by
  rw [coinE, ofBits]
  refine (KL.sum_range_mul _ 2 64).trans (Finset.sum_congr rfl fun h hh => ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi; have : h < 2 := Finset.mem_range.1 hh
  simp only [show (64 * h + i) / 64 = h by omega, show (64 * h + i) % 64 = i by omega, dif_pos (show 64 * h + i < 128 by omega)]
  cases n (64 * h + i) <;> simp
end FV.Low.View
