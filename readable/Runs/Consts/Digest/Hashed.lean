-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The digest of a file, from the number of its bytes. -/
import Consts.Digest.Words
import Consts.Str
open Run.Blake2b HashCore
namespace Consts.Digest
theorem number_eq : ∀ l, numberOf l = 2 ^ (8 * l.length) + ofLE l ∧ ofLE l < 2 ^ (8 * l.length)
  | [] => ⟨rfl, by decide⟩
  | a :: l => by
    have := number_eq l; have := a.toNat_lt
    rw [show numberOf (a :: l) = numberOf l * 256 + a.toNat from rfl, show ofLE (a :: l) = a.toNat + 256 * ofLE l from rfl, List.length_cons, Nat.mul_succ 8, pow_add]; omega
theorem log_number (l) : (numberOf l).log2 = 8 * l.length := have := number_eq l; (Nat.log2_eq_iff (by omega)).2 (by omega)
/-- The logarithm by halving. -/
noncomputable def halving (k : ℕ) : ℕ → ℕ := Nat.rec Nat.log2 (fun k ih n => forceN (Nat.shiftLeft 8 k) fun s => Nat.rec (ih n) (fun m _ => Nat.add s (ih m.succ)) (Nat.shiftRight n s)) k
theorem halving_eq : ∀ k n, halving k n = n.log2
  | 0, _ => rfl
  | k + 1, n => by
    simp only [halving, forceN_eq (Nat.shiftLeft 8 k)]; generalize Nat.shiftLeft 8 k = s; cases e : Nat.shiftRight n s; · exact halving_eq k n
    rename_i m; show s + halving k (m + 1) = _; replace e : n / 2 ^ s = _ := (Nat.shiftRight_eq_div_pow ..).symm.trans e
    have := (Nat.log2_eq_iff m.succ_ne_zero).1 (halving_eq k _).symm; generalize halving .. = j at this
    rw [Nat.succ_eq_add_one, ← e, Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← pow_add] at this
    rw [eq_comm, Nat.log2_eq_iff (by rintro rfl; simp at e), Nat.add_comm s, Nat.add_right_comm]; exact this
noncomputable def log (n : ℕ) : ℕ := cond (Nat.ble n 18446744073709551615) (halving 3 n) (halving 24 n)
theorem log_eq (n) : log n = n.log2 := by rw [log, halving_eq, halving_eq, Bool.cond_self]
noncomputable def join (a b : ℕ) : ℕ := forceN a fun a => Nat.add a (Nat.shiftLeft (Nat.sub b 1) (log a))
theorem join_number (l m) : join (numberOf l) (numberOf m) = numberOf (l ++ m) := by
  rw [join, forceN_eq, log_eq]; show _ + (_ - 1) <<< _ = _; rw [log_number, Nat.shiftLeft_eq]; have := number_eq m
  induction l with
  | nil => show 1 + (numberOf m - 1) * 1 = numberOf m; omega
  | cons a l ih => show numberOf l * 256 + _ + _ = numberOf (l ++ m) * 256 + _; rw [← ih, List.length_cons, Nat.mul_succ 8, pow_add]; ring
theorem byte_at : ∀ (l : List UInt8) i, (l.getD i 0).toNat = ofLE l >>> (8 * i) % 256
  | [], _ => by simp [ofLE]
  | a :: l, 0 => by have := a.toNat_lt; show a.toNat = (a.toNat + 256 * _) % 256; omega
  | a :: l, i + 1 => by
    have := a.toNat_lt
    rw [List.getD_cons_succ, byte_at l i, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8, show ofLE (a :: l) / 2 ^ 8 = ofLE l from show (a.toNat + 256 * ofLE l) / 256 = _ by omega]
theorem load_eq (l : List UInt8) (k) : load64Plain l.toByteArray k = word (ofLE l >>> (8 * k)) := by
  have b j : (byteOrZero l.toByteArray (k + j)).toNat = ofLE l >>> (8 * k) >>> (8 * j) % 2 ^ 8 := by
    rw [← Nat.shiftRight_add, ← Nat.mul_add]; erw [← byte_at]; unfold byteOrZero; split <;> rename_i c <;> rw [List.size_toByteArray] at c <;> simp [c]
  refine UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq fun i => ?_); show _ = (_ % 2 ^ 64).testBit i
  simp only [load64Plain, UInt64.toNat_or, UInt64.toNat_shiftLeft, b, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  generalize ofLE l >>> _ = x; simp only [Nat.testBit_shiftRight]
  by_cases h : i < 64; swap; · simp [h]
  interval_cases i <;> simp
noncomputable def blockAt (M j : ℕ) : MessageBlock := forceN (M >>> (1024 * j) % 2 ^ 1024) blockOf
theorem block_eq (l : List UInt8) (j) : Blake.blockPlain l.toByteArray (128 * j) = blockAt (ofLE l) j := by
  have w k (h : k < 16) : load64Plain l.toByteArray (128 * j + 8 * k) = word (Nat.shiftRight (ofLE l >>> (1024 * j) % 2 ^ 1024) (8 * (0 + 8 * k))) := by
    rw [load_eq]; refine UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq fun i => ?_); show (_ % 2 ^ 64).testBit i = (_ >>> _ % 2 ^ 64).testBit i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; by_cases c : i < 64; swap; · simp [c]
    rw [decide_eq_true (show 8 * (0 + 8 * k) + i < 1024 by omega), Bool.true_and]; congr 2; omega
  rw [blockAt, forceN_eq]; unfold Blake.blockPlain; iterate 16 rw [w _ (by decide)]
  rfl
theorem update_eq {blk blk'} : ∀ k i i' S, (∀ j < k, blk (i + j) = blk' (i' + j)) → updateBlocks blk k i S = updateBlocks blk' k i' S
  | 0, _, _, _, _ => rfl
  | k + 1, i, i', S, h => by
    rw [updateBlocks, updateBlocks, show blk i = blk' i' from h 0 k.succ_pos]; exact update_eq k _ _ _ fun j c => by rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega)]
theorem update_add {blk k} : ∀ i j S, updateBlocks blk (i + k) j S = updateBlocks blk k (j + i) (updateBlocks blk i j S)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | i + 1, j, S => by rw [Nat.add_right_comm, updateBlocks, updateBlocks, update_add i, Nat.add_assoc, Nat.add_comm 1]
/-- The state behind i blocks. -/
def Reached (M i : ℕ) (S : State) : Prop := updateBlocks (blockAt M) i 0 (firstState 0 64) = S
noncomputable def further (M i k : ℕ) : State → State := forceN (M >>> (1024 * i) % 2 ^ (1024 * k)) fun n => blocks k (blockAt n) k 0
theorem Reached.start {M} : Reached M 0 (firstState 0 64) := rfl
theorem Reached.next {M i S S'} (k) (e : further M i k S = S') (h : Reached M i S) : Reached M (i + k) S' := by
  rw [Reached, update_add, h, ← e, further, forceN_eq, blocks_eq]; refine update_eq _ _ _ _ fun j c => congrArg (forceN · blockOf) (Nat.eq_of_testBit_eq fun b => ?_)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; by_cases d : b < 1024; swap; · simp [d]
  rw [decide_eq_true (show 1024 * (0 + j) + b < 1024 * k by omega), Bool.true_and]; congr 2; omega
/-- With the tag of files, and without the leading 1. -/
noncomputable def tagging (N : ℕ) : ℕ := join N (if log N / 8 % 2 = 0 then 265 else 100608)
noncomputable def bared (N : ℕ) : ℕ := N - 1 <<< log N
noncomputable def ending (n M _i : ℕ) (S : State) : String :=
  KL.Dsl.hexOf (Dig.bytes ((unfolded% blake2b message) (fun _ _ _ => (unfolded% message updateBlocks) (fun _ _ _ _ => S) (blockAt M) n S) []))
#copy further ending
theorem loop_eq (b : ByteArray) (i r) : ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih => rw [ih, List.drop_eq_getElem_cons h, List.reverse_cons, List.append_assoc]; exact congrArg (_ ++ · :: _) (getElem!_pos b.data i h)
  | case2 i r h => rw [List.drop_of_length_le (Nat.le_of_not_lt h), List.append_nil]
theorem digest_of {s : String} {N n M i S d} (e : number s = N) (m : bared (tagging N) = M ∧ log (tagging N) / 8 = n ∧ (n - 1) / 128 = i) (h : Reached M i S) (last : ending n M i S = d) : KL.Dsl.fileDigest s = d := by
  obtain ⟨rfl, rfl, rfl⟩ := m; subst e last; cases h
  obtain ⟨l, t, u⟩ : ∃ l, FlashProve.Compiler.tagged 9 (bytes s) = l ∧ tagging (number s) = numberOf l ∧ spreadBytes l = l := by
    refine ⟨_, rfl, ?_⟩; unfold tagging FlashProve.Compiler.tagged number; rw [log_eq, log_number, Nat.mul_div_cancel_left _ (by omega)]
    split; exacts [⟨join_number _ [9], spreadBytes_last (u := 9) (by simp) (by decide)⟩, ⟨join_number _ [0, 137], spreadBytes_last (u := 137) (by simp) (by decide)⟩]
  rw [KL.Dsl.fileDigest, show s.toUTF8.toList = bytes s from loop_eq _ 0 [], t, KL.Hash.blake_eq, KL.Hash.off (by simp), Quick.Run.L_toByteArray, u.1, bared, log_eq, log_number, Nat.one_shiftLeft, (number_eq l).1, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by omega), blake2b, u.2, ending]
  simp only [block_eq, List.size_toByteArray, message]
end Consts.Digest
