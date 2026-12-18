-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- ext_columns.rs gives the columns of Made.lanes, in the form of KL's column_val (KL/BinLaw.lean). -/
import FV.Proof.ExtBytes
import FV.Gen.Funs
import KL.BinField
open Aeneas Aeneas.Std Result Tie fv Finset
open KL (Ef)
open FV.ByteIo (bytes)
open FlashProve.Compiler (littleEndian number)
namespace FV.Ext

def bitAt (l : List U8) (i : ℕ) : Bool := (number (bytes l)).testBit i
noncomputable def column (l : List U8) (j : ℕ) : Ef := KL.Bin.coinE 128 fun k => bitAt l (KL.lane k j)

theorem numAt_bit (l o) {n p} (h : p < 8 * n) : (numAt l o n).testBit p = bitAt l (8 * o + p) := by
  rw [numAt_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true h, add_comm]; rfl

theorem column_strings {l : List U8} {s : ℕ → ℕ} {n j} (h : bytes l = (List.range' 0 n).flatMap fun i => littleEndian 32 (s i))
    (hj : 16 * (j / 32 + 1) ≤ n) : column l j = KL.Bin.coinE 128 fun k => (s (KL.lane k j / 256)).testBit (KL.lane k j % 256) := by
  rw [column]; refine congrArg (KL.Bin.coinE 128) (funext fun k => ?_)
  have := numAt_bit l (32 * (KL.lane k j / 256)) (n := 32) (p := KL.lane k j % 256) (by omega)
  rw [numAt_strings h (by unfold KL.lane; omega), Nat.testBit_mod_two_pow, decide_eq_true (by omega), zero_add] at this
  exact .trans (congrArg _ (by omega)) this.symm

/-- Bit q.2 of word q.1. -/
def bitOf (x : Std.Array U64 32#usize) (q : ℕ × ℕ) : Bool := (x.val[q.1]!).val.testBit q.2
/-- Where exchange takes a bit from. -/
def source (S mask : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  if mask.testBit q.2 then (q.1 / 2, q.2 + S * (q.1 % 2)) else (q.1 / 2 + 16, q.2 - S * (1 - q.1 % 2))

theorem not_bit (m : U64) {p} (h : p < 64) : (~~~m).val.testBit p = !m.val.testBit p :=
  (BitVec.getLsbD_not (x := m.bv) (i := p)).trans (by rw [decide_eq_true h]; rfl)

theorem exchange_spec (S : U32) (x : Std.Array U64 32#usize) (mask : U64) (fit : ∀ p < S.val, mask.val.testBit p) :
    ext_columns.exchange S x mask ⦃ r => ∀ m < 32, ∀ p < 64, bitOf r (m, p) = bitOf x (source S.val mask.val (m, p)) ⦄ok := by
  refine for_inv (fun k r => ∀ m < 2 * k, ∀ p < 64, bitOf r (m, p) = bitOf x (source S.val mask.val (m, p))) (by simp) fun k t _ _ inv => ?_
  unfold ext_columns.exchange_loop.body; for_next hk
  · simp only [lift, bind_tc_ok]
    ob o_aidx _ _ => a ha; ob o_add _ _ => k' (hk' : _ = _ + 16); ob o_aidx _ _ => b hb; ob o_shl _ _ => up ⟨-, (hu : _ = _ % 2 ^ 64)⟩
    ob o_mul _ _ => e (he : _ = 2 * _); ob o_aupdate _ _ _ => t1 ⟨-, h1⟩; ob o_shr _ _ => down ⟨-, hd⟩
    ob o_add _ _ => e' (he' : _ = _ + 1); ob o_aupdate _ _ _ => t2 ⟨-, h2⟩; oend
    refine ⟨hk, ‹_›, rfl, fun m hm p hp => ?_⟩
    replace hk : k.val < 16 := hk
    have len : t.val.length = 32 := by simp
    rw [hk'] at hb; rw [h1, he', he] at h2
    obtain h | rfl | rfl : m < 2 * k.val ∨ m = 2 * k.val ∨ m = 2 * k.val + 1 := by omega
    · rw [← inv m h p hp]
      simp only [bitOf, h2, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · simp only [bitOf, h2, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
      simp only [Option.getD_some, UScalar.val_or, UScalar.val_and, Nat.testBit_or, Nat.testBit_and, not_bit _ hp, hu, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, source]
      cases c : mask.val.testBit p
      · have : S.val ≤ p := not_lt.1 fun h => by simp [fit p h] at c
        simp [hb, hp, this]
      · simp [ha]
    · simp only [bitOf, h2, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_set_self (by rw [List.length_set]; omega)]
      simp only [Option.getD_some, UScalar.val_or, UScalar.val_and, Nat.testBit_or, Nat.testBit_and, not_bit _ hp, hd, Nat.testBit_shiftRight, source,
        show (2 * k.val + 1) / 2 = k.val by omega, show (2 * k.val + 1) % 2 = 1 by omega]
      cases mask.val.testBit p
      · simp [hb]
      · simp [ha, add_comm]
  · replace hk : 16 ≤ k.val := hk
    exact (ospec_ok _).2 fun m hm => inv m (by omega)

/-- Bit p of word m of x is g (m, p). -/
def Shows (x : Std.Array U64 32#usize) (g : ℕ × ℕ → Bool) : Prop := ∀ m < 32, ∀ p < 64, bitOf x (m, p) = g (m, p)

theorem Shows.exchange {x g} (h : Shows x g) (S : U32) (mask : U64) (fit : ∀ p < S.val, mask.val.testBit p := by decide +kernel)
    (room : ∀ p < 64, mask.val.testBit p → p + S.val < 64 := by decide +kernel) :
    ext_columns.exchange S x mask ⦃ r => Shows r fun q => g (source S.val mask.val q) ⦄ok := by
  refine ospec_mono (exchange_spec S x mask fit) fun r e m hm p hp => (e m hm p hp).trans ?_
  have := Nat.mul_le_mul_left S.val (show m % 2 ≤ 1 by omega)
  simp only [source]; split
  · exact h _ (by omega) _ (by have := room p hp ‹_›; omega)
  · exact h _ (by omega) _ (by omega)

theorem block_words_spec (x : Slice U8) (o : Usize) : ext_columns.words x o ⦃ r => Shows r fun q => bitAt x.val (8 * o.val + (64 * q.1 + q.2)) ⦄ok := by
  unfold ext_columns.words
  ob o_add _ _ => e (he : _ = _ + 256); ob o_srange' _ _ => own ⟨-, -, h⟩
  simp only [he, Nat.add_sub_cancel_left] at h
  refine for_inv (fun k (r : Std.Array U64 32#usize) => ∀ m < k, (r.val[m]!).val = numAt x.val (o.val + 8 * m) 8) (by simp) fun k t _ _ inv => ?_
  unfold ext_columns.words_loop.body; for_next hk
  · ob o_mul _ _ => p (hp : _ = 8 * _); ob word_spec _ _ => w hw; ob o_aupdate _ _ _ => r ⟨(lt : _ < 32), hr⟩; oend
    refine ⟨hk, ‹_›, rfl, Nat.forall_lt_succ_right.2 ⟨fun m hm => ?_, ?_⟩⟩
    · rw [← inv m hm, hr, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
    · rw [hr, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simpa using lt), Option.getD_some, hw, h, numAt_part _ _ (by omega), hp]
  · refine (ospec_ok _).2 fun m hm p hp => ?_
    rw [bitOf, inv m (lt_of_lt_of_le hm hk), numAt_bit _ _ hp]; exact congrArg _ (by dsimp only; omega)

theorem half_spec (x : Slice U8) (o : Usize) : ext_columns.half x o ⦃ r => Shows r fun q => bitAt x.val (8 * o.val + (32 * q.2 + q.1)) ⦄ok := by
  unfold ext_columns.half
  ob block_words_spec _ _ => t h
  ob h.exchange 32#u32 0x00000000ffffffff#u64 => t h
  ob h.exchange 16#u32 0x0000ffff0000ffff#u64 => t h
  ob h.exchange 8#u32 0x00ff00ff00ff00ff#u64 => t h
  ob h.exchange 4#u32 0x0f0f0f0f0f0f0f0f#u64 => t h
  ob h.exchange 2#u32 0x3333333333333333#u64 => t h
  refine ospec_mono (h.exchange 1#u32 0x5555555555555555#u64) fun r e m hm p hp => (e m hm p hp).trans (congrArg (fun i => bitAt x.val (8 * o.val + i)) ?_)
  clear * - hm hp; revert p; revert m; decide +kernel

theorem block_spec (out : Slice ext.E) (o n : Usize) (x : Slice U8) (b : Usize) :
    ext_columns.block out o n x b ⦃ r => Wrote out.val r.val o.val n.val fun j => column x.val (32 * b.val + j) ⦄ok := by
  unfold ext_columns.block
  ob o_mul _ _ => p (hp : _ = 512 * _); ob half_spec _ _ => low hl; ob o_add _ _ => q (hq : _ = _ + 256); ob half_spec _ _ => high hh
  refine update_spec fun j _ _ _ => ?_
  ob o_aidx _ _ => u hu; ob o_aidx _ _ => v hv
  have hj : j.val < 32 := by simpa using (List.getElem?_eq_some_iff.1 hu).1
  refine ospec_mono (of_words_spec _ _) fun r e => e.trans ((KL.Bin.of_words fun h => if h = 0 then u.val else v.val).symm.trans ?_)
  rw [column, KL.Bin.coinE, KL.Bin.ofBits]
  refine sum_congr rfl fun h lt => ?_
  rw [KL.Bin.word_bits, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  replace lt : h < 2 := mem_range.1 lt; rw [mem_range] at hi
  replace hl := hl _ hj i hi; replace hh := hh _ hj i hi
  simp only [bitOf, List.getElem!_eq_getElem?_getD, hu, hv, Option.getD_some] at hl hh
  have bit : (if h = 0 then u.val else v.val).testBit i = bitAt x.val (KL.lane (64 * h + i) (32 * b.val + j.val)) := by
    unfold KL.lane; split
    exacts [hl.trans (congrArg _ (by omega)), hh.trans (congrArg _ (by omega))]
  simp only [bit, dif_pos (show 64 * h + i < 128 by omega)]; ring

@[step] theorem columns_spec (out : Slice ext.E) (o n : Usize) (x : Slice U8) :
    ext_columns.columns out o n x ⦃ r => Wrote out.val r.val o.val n.val (column x.val) ⦄ok := by
  unfold ext_columns.columns
  ob o_assert _ => _ room; ob o_div _ _ => q ⟨-, (hq : _ = _ / 32)⟩
  refine ospec_bind (P := fun r => Wrote out.val r.val o.val (32 * q.val) (column x.val)) ?_ fun t w => ?_
  · refine for_inv (fun k (r : Slice ext.E) => Wrote out.val r.val o.val (32 * k) (column x.val)) (.nothing room) fun k t _ le w => ?_
    unfold ext_columns.columns_loop.body; for_next hk
    · ob o_mul _ _ => p (hp : _ = 32 * _); ob o_add _ _ => e he; ob block_spec _ _ _ _ _ => r h; oend
      rw [he, hp] at h
      exact ⟨hk, ‹_›, rfl, w.append h fun _ _ => rfl⟩
    · oend; rwa [show q.val = k.val by clear * - le hk; scalar_tac]
  · ob o_rem _ _ => m ⟨-, (hm : _ = _ % 32)⟩
    rw [show n.val = 32 * q.val + m.val by omega]
    split
    · ob o_div _ _ => k ⟨-, (hk : _ = _ / 32)⟩; ob o_mul _ _ => p (hp : _ = 32 * _); ob o_add _ _ => e he
      refine ospec_mono (block_spec _ _ _ _ _) fun r h => ?_
      rw [he, hp, hk, ← hq] at h
      exact w.append h fun _ _ => rfl
    · oend; rwa [show m.val = 0 by scalar_tac]

end FV.Ext
