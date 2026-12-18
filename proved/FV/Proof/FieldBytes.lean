-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- field_bytes.rs reads KL.Act.element, KL.Act.entry and KL.coinOf. -/
import FV.Proof.FieldLoop
import FV.Proof.ByteIo
import FV.Gen.Funs
import KL.ActOk
open Aeneas Aeneas.Std Result Tie fv Finset FV.Field
namespace FV.FieldBytes
open FV.ByteIo HashCore.F128
open FlashProve.Compiler (number number_eq)
open Quick.Run (L ofLE_take ofLE_drop rd8_toNat)

/-- The little-endian number of n bytes from place o on. -/
def numberAt (l : List UInt8) (o n : ℕ) : ℕ := number ((l.drop o).take n)

theorem numberAt_add (l o n m) : numberAt l o (n + m) = numberAt l o n + 2 ^ (8 * n) * numberAt l (o + n) m := by
  simp only [numberAt, number_eq, ofLE_take, ← List.drop_drop (i := n) (j := o), ofLE_drop _ n]
  rw [Nat.mul_add, pow_add, Nat.mod_mul]

theorem numberAt_part (l : List UInt8) {o n p m : ℕ} (h : p + m ≤ n) : numberAt ((l.drop o).take n) p m = numberAt l (o + p) m := by
  rw [numberAt, List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]; rfl

theorem rd8_eq (a : ByteArray) (o : ℕ) : (Quick.Run.rd8 a o).toNat = numberAt (L a) o 8 := by
  rw [rd8_toNat, numberAt, number_eq, ofLE_take]

theorem toZ_entry (plain : Bool) (a : ByteArray) (j : ℕ) :
    KL.Word.toZ (KL.Act.entry plain a j) = (if plain then numberAt (L a) (16 * j) 16 else numberAt (L a) (8 * j) 8 : ℕ) := by
  cases plain <;>
    simp only [KL.Act.entry, KL.Act.element, KL.Word.toZ, KL.Word.low_val, KL.Word.cast_mod, rd8_eq, if_true, Bool.false_eq_true, if_false,
      UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
  rw [numberAt_add _ _ 8 8]

variable (out : Slice field.F) (o n j : Usize) (plain : Bool) (s : Slice U8)

@[step] theorem take_128_spec : field_bytes.take_128 s o ⦃ r => o.val + 16 ≤ s.val.length ∧ r.val = numberAt (bytes s.val) o.val 16 ⦄ok := by
  unfold field_bytes.take_128; simp only [lift, bind_tc_ok]
  ob (take_spec _ _ _) => x ⟨room, hx⟩; ob (take_word_spec _ _) => a ⟨-, ha⟩; ob (take_word_spec _ _) => b ⟨-, hb⟩
  rw [Array.val_to_slice, hx, bytes_take, bytes_drop] at ha hb
  refine ospec_mono (join_spec _ _) fun r h => ⟨room, ?_⟩
  rw [h, numberAt_add _ _ 8 8, ha.trans (numberAt_part _ (p := 0) (n := 16) (by decide)), hb.trans (numberAt_part _ (p := 8) (n := 16) (by decide))]; rfl

@[step] theorem element_spec : field_bytes.element s j ⦃ r => z r = KL.Word.toZ (KL.Act.element (bytes s.val).toByteArray j.val) ⦄ok := by
  unfold field_bytes.element; ob (o_mul _ _) => k hk; ob (take_128_spec _ _) => r ⟨-, h⟩; oend
  refine Eq.trans ?_ (toZ_entry true _ _).symm
  rw [z, h, hk, Quick.Run.L_toByteArray]; rfl

@[step] theorem entry_spec : field_bytes.entry plain s j ⦃ r => z r = KL.Word.toZ (KL.Act.entry plain (bytes s.val).toByteArray j.val) ⦄ok := by
  unfold field_bytes.entry; cases plain
  · rw [if_neg Bool.false_ne_true]; ob (o_mul _ _) => k hk; ob (take_word_spec _ _) => w ⟨-, hw⟩
    exact ospec_mono (of_u64_spec _) fun r h => by rw [h, hw, hk, toZ_entry, Quick.Run.L_toByteArray]; rfl
  · exact element_spec j s

@[step] theorem entries_spec : field_bytes.entries out o n plain s ⦃ r =>
    Wrote out.val r.val o.val n.val fun j => KL.Word.toZ (KL.Act.entry plain (bytes s.val).toByteArray j) ⦄ok :=
  update_spec fun j _ _ _ => entry_spec j plain s

@[step] theorem coin_of_spec (a b : U128) : field_bytes.coin_of a b ⦃ r => z r = KL.coinOf p128 (a.val + 2 ^ 128 * b.val) ⦄ok := by
  unfold field_bytes.coin_of; ob (o_add _ _) => g hg
  have gap : (2 : ZMod (p128 - 2)) ^ 128 = g.val := by
    have : 2 ^ 128 = p128 - 2 + g.val := by rw [hg, gap_val, p128_eq]; rfl
    have := congrArg (Nat.cast (R := ZMod (p128 - 2))) this
    rwa [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_pow, Nat.cast_ofNat] at this
  ob (reduce_spec gap a b) => x hx
  have hx : x.val % (p128 - 2) = (a.val + 2 ^ 128 * b.val) % (p128 - 2) :=
    (ZMod.natCast_eq_natCast_iff' ..).1 (by rw [hx, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat])
  refine ospec_mono (P := fun r => r.val = 2 + x.val % (p128 - 2)) ?_ fun r h => by rw [z, h, hx, KL.coinOf]
  have lt := lt128 x; have p := P_val.trans p128_eq; have two : (2#u128).val = 2 := rfl; have four : (4#u128).val = 4 := rfl
  clear hx gap; rw [p128_eq]
  ob (o_sub _ _) => m ⟨-, hm⟩
  split <;> rename_i c <;> rw [UScalar.lt_equiv] at c
  · ob (o_add _ _) => r hr; oend; omega
  · ob (o_sub _ _) => k ⟨-, hk⟩; ob (o_sub _ _) => r ⟨-, hr⟩; oend; omega

@[step] theorem coin_spec : field_bytes.coin s j ⦃ r => z r = KL.coinOf p128 (numberAt (bytes s.val) (32 * j.val) 32) ⦄ok := by
  unfold field_bytes.coin; simp only [lift, bind_tc_ok]
  ob (o_mul _ _) => k hk; ob (take_spec _ _ _) => x ⟨-, hx⟩; ob (take_128_spec _ _) => a ⟨-, ha⟩; ob (take_128_spec _ _) => b ⟨-, hb⟩
  rw [Array.val_to_slice, hx, bytes_take, bytes_drop, hk] at ha hb
  refine ospec_mono (coin_of_spec a b) fun r h => ?_
  rw [h, numberAt_add _ _ 16 16, ha.trans (numberAt_part _ (p := 0) (n := 32) (by decide)), hb.trans (numberAt_part _ (p := 16) (n := 32) (by decide))]; rfl

/-- String j of a run of strings, such as FV.Hash.strings or KL.File.Drawn.bytes. -/
theorem numberAt_strings {f : ℕ → List UInt8} (h : ∀ i, (f i).length = 32) {lo n j : ℕ} (hj : j < n) :
    numberAt ((List.range' lo n).flatMap f) (32 * j) 32 = number (f (lo + j)) := by
  induction j generalizing lo n with
  | zero => obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; simp [numberAt, List.range'_succ, h]
  | succ j ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [numberAt, List.range'_succ, List.flatMap_cons, Nat.mul_succ, Nat.add_comm _ 32, ← List.drop_drop, List.drop_left' (h lo), ← numberAt, ih (by omega)]
    congr 2; omega

end FV.FieldBytes
