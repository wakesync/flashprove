-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- ext_bytes.rs, against the words that KL's rd8 reads and the coins of Made.ext. -/
import FV.Proof.ExtLoop
import FV.Proof.ByteIo
import FV.Gen.Funs
open Aeneas Aeneas.Std Result Tie fv Finset
open KL (Ef)
open KL.Bin (word)
open FV.ByteIo (bytes take_word_spec)
open FlashProve.Compiler (littleEndian number)
namespace FV.Ext

/-- The number in n bytes from byte o on. -/
def numAt (l : List U8) (o n : ℕ) : ℕ := number (((bytes l).drop o).take n)
/-- The element of the two words from byte o on (see mk_words). -/
def eltAt (l : List U8) (o : ℕ) : Ef := ⟨.ofNat (numAt l o 8), .ofNat (numAt l (o + 8) 8)⟩

theorem numAt_eq (l o n) : numAt l o n = number (bytes l) / 2 ^ (8 * o) % 2 ^ (8 * n) :=
  (Quick.Run.ofLE_take _ _).trans (congrArg (· % _) (Quick.Run.ofLE_drop _ _))
theorem numAt_part (l : List U8) (o) {m p n} (h : p + n ≤ m) : numAt ((l.drop o).take m) p n = numAt l (o + p) n := by
  simp only [numAt, ByteIo.bytes_take, ByteIo.bytes_drop, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]
theorem numAt_rd8 {l : List U8} {a : ByteArray} (h : bytes l = Quick.Run.L a) (o) : numAt l o 8 = (Quick.Run.rd8 a o).toNat := by
  rw [Quick.Run.rd8_toNat, ← h]; exact Quick.Run.ofLE_take _ 8
theorem eltAt_eq (l o) : eltAt l o = ofNat (numAt l o 16) := by
  ext1 <;> apply ofNat64_congr <;> simp only [numAt_eq, mul_add, pow_add, ← Nat.div_div_eq_div_mul] <;>
    generalize number (bytes l) / 2 ^ (8 * o) = m <;> omega

/-- The premise is the form of Drawn.ok. -/
theorem numAt_strings {l : List U8} {s : ℕ → ℕ} {lo n j} (h : bytes l = (List.range' lo n).flatMap fun i => littleEndian 32 (s i)) (hj : j < n) :
    numAt l (32 * j) 32 = s (lo + j) % 2 ^ 256 := by
  have len (m) : (littleEndian 32 m).length = 32 := by simp [littleEndian]
  rw [numAt, h]; clear h
  induction j generalizing lo n with
  | zero =>
    obtain _ | n := n; · omega
    rw [List.range'_succ, List.flatMap_cons, mul_zero, List.drop_zero, List.take_left' (len _), FlashProve.Compiler.littleEndian_eq]
    exact Quick.Run.ofLE_le 32 _
  | succ j ih =>
    obtain _ | n := n; · omega
    rw [List.range'_succ, List.flatMap_cons, show 32 * (j + 1) = 32 + 32 * j by omega, ← List.drop_drop, List.drop_left' (len _), ih (by omega)]
    congr 2; omega
theorem coinOf_strings {l : List U8} {s : ℕ → ℕ} {lo n j} (h : bytes l = (List.range' lo n).flatMap fun i => littleEndian 32 (s i)) (hj : j < n) :
    coinOf (numAt l (32 * j) 32) = coinOf (s (lo + j)) := by
  rw [numAt_strings h hj, ← coinOf_mod, Nat.mod_mod_of_dvd _ (by decide), coinOf_mod]

/-- coinOf is how E reads KL's leaf of coins. -/
theorem coinOf_made {p} [KL.Big p] (gen) (s : ℕ → ℕ) {n i} (h : i < n) : KL.Bin.ext (p := p) ((KL.Made.ext n).val gen s) [i] = coinOf (s i) := by
  refine .trans (sum_congr rfl fun j hj => ?_) (Ef.of_sum _).symm
  have lt : KL.extWord (s i) j < 2 ^ 64 := by unfold KL.extWord; split <;> omega
  have := KL.Big.low (p := p)
  rw [show (KL.Made.ext n).val gen s ([i] ++ [j]) = ((KL.extWord (s i) j : ℕ) : ZMod p) from
    if_pos (show KL.In [i, j] [n - 1, KL.extTop] from .cons (by omega) (.cons (mem_range_succ_iff.1 hj) .nil)), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rfl

theorem word_spec (x : Slice U8) (o : Usize) : byte_io.take_word x o ⦃ r => r.val = numAt x.val o.val 8 ⦄ok :=
  ospec_mono (take_word_spec x o) fun _ h => h.2

@[step] theorem read_spec (x : Slice U8) (o : Usize) : ext_bytes.read x o ⦃ r => o.val + 16 ≤ x.val.length ∧ r.val = eltAt x.val o.val ⦄ok := by
  unfold ext_bytes.read
  ob o_add _ _ => e (he : _ = _ + 16); ob o_srange' _ _ => own ⟨-, le, h⟩
  simp only [he, Nat.add_sub_cancel_left] at le h
  ob word_spec _ _ => a (ha : _ = numAt _ 0 8); ob word_spec _ _ => b (hb : _ = numAt _ 8 8)
  rw [h, numAt_part _ _ (by decide)] at ha hb
  exact ospec_mono (of_words_spec _ _) fun r e => ⟨le, by rw [e, ha, hb]; rfl⟩

@[step] theorem coin_spec (x : Slice U8) (j : Usize) : ext_bytes.coin x j ⦃ r => r.val = coinOf (numAt x.val (32 * j.val) 32) ⦄ok := by
  unfold ext_bytes.coin
  ob o_mul _ _ => o (ho : _ = 32 * _); ob read_spec _ _ => a ⟨-, ha⟩; ob bits_spec _ => n hn
  refine ospec_mono (coin_of_spec _) fun r e => ?_
  rw [e, hn, ha, eltAt_eq, toNat_ofNat, ho, ← coinOf_mod (numAt _ _ 32), numAt_eq, numAt_eq]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]

variable (out : Slice ext.E) (o n : Usize) (x : Slice U8)

@[step] theorem elements_spec : ext_bytes.elements out o n x ⦃ r => Wrote out.val r.val o.val n.val fun j => eltAt x.val (16 * j) ⦄ok := by
  refine update_spec fun j _ _ _ => ?_
  ob o_mul _ _ => p (hp : _ = 16 * _); exact ospec_mono (read_spec _ _) fun r e => hp ▸ e.2

@[step] theorem words_spec : ext_bytes.words out o n x ⦃ r => Wrote out.val r.val o.val n.val fun j => word (numAt x.val (8 * j) 8) ⦄ok := by
  refine update_spec fun j _ _ _ => ?_
  ob o_mul _ _ => p (hp : _ = 8 * _); ob word_spec _ _ => w hw; rw [← hp, ← hw]; exact of_word_spec _

end FV.Ext
