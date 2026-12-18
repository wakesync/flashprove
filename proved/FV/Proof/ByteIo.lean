-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rust's bytes as Lean's, and byte_io.rs. -/
import FV.Gen.Funs
import FV.Ok
import FaceProof.CompilerBase
import QuickProof.RunHash
open Aeneas Aeneas.Std Result fv Tie
open FlashProve.Compiler (littleEndian number)
namespace FV.ByteIo

def u8 (x : U8) : UInt8 := ⟨x.bv⟩
def bytes (l : List U8) : List UInt8 := l.map u8

@[simp] theorem toNat_u8 (x : U8) : (u8 x).toNat = x.val := rfl
theorem u8_inj {x y : U8} : u8 x = u8 y ↔ x = y := ⟨fun h => UScalar.eq_of_val_eq (congrArg UInt8.toNat h), congrArg _⟩
theorem bytes_inj {a b : List U8} : bytes a = bytes b ↔ a = b := List.map_inj_right fun _ _ => u8_inj.1
@[simp] theorem bytes_length (l : List U8) : (bytes l).length = l.length := List.length_map _
@[simp] theorem bytes_nil : bytes [] = [] := rfl
@[simp] theorem bytes_cons (x : U8) (l : List U8) : bytes (x :: l) = u8 x :: bytes l := rfl
@[simp] theorem bytes_append (a b : List U8) : bytes (a ++ b) = bytes a ++ bytes b := List.map_append
@[simp] theorem bytes_take (l : List U8) (n : ℕ) : bytes (l.take n) = (bytes l).take n := List.map_take
@[simp] theorem bytes_drop (l : List U8) (n : ℕ) : bytes (l.drop n) = (bytes l).drop n := List.map_drop
@[simp] theorem bytes_replicate (n : ℕ) (x : U8) : bytes (.replicate n x) = .replicate n (u8 x) := List.map_replicate
@[simp] theorem u8_zero : u8 0#u8 = 0 := rfl
theorem bytes_getD {l : List U8} {i : ℕ} {x : U8} (h : l[i]? = some x) : (bytes l).getD i 0 = u8 x := by simp [bytes, h]

/-- &a[i..j] of an array. -/
theorem range_spec {α : Type} {n : Usize} (a : Std.Array α n) (r : core.ops.range.Range Usize) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a r ⦃ t =>
      r.start.val ≤ r.end.val ∧ r.end.val ≤ n.val ∧ t.val = (a.val.drop r.start.val).take (r.end.val - r.start.val) ⦄ok :=
  ospec_mono (o_srange a.to_slice r) fun _ h => by simpa using h

@[step] theorem take_spec (N : Usize) (x : Slice U8) (o : Usize) :
    byte_io.take N x o ⦃ r => o.val + N.val ≤ x.val.length ∧ r.val = (x.val.drop o.val).take N.val ⦄ok := by
  unfold byte_io.take
  step*
  subst_vars
  refine ⟨by omega, ?_⟩
  rw [Array.from_slice_val _ _ (by simp_all), ‹s2.val = _›]; congr 1; omega

@[step] theorem put_spec (out : Slice U8) (o : Usize) (x : Slice U8) : byte_io.put out o x ⦃ r =>
    o.val + x.val.length ≤ out.val.length ∧ r.val = out.val.take o.val ++ x.val ++ out.val.drop (o.val + x.val.length) ⦄ok := by
  unfold byte_io.put
  step as ⟨e, he⟩
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  split
  · rename_i c
    have h : o.val + x.val.length ≤ out.val.length := by scalar_tac
    simp only [bind_tc_ok, uncurry_apply_pair]
    ob o_copy _ _ _ => _ ⟨-, rfl⟩
    oend
    refine ⟨h, ?_⟩
    simp only [Slice.from_val, List.setSlice!]
    rw [Nat.min_eq_left (by omega), List.take_length]
  · simp

theorem fromLEBytes_toNat : ∀ l : List (BitVec 8), (BitVec.fromLEBytes l).toNat = number (l.map UInt8.ofBitVec)
  | [] => rfl
  | b :: l => by
    have := (BitVec.fromLEBytes l).isLt; have := b.isLt
    have p : 2 ^ (8 * (b :: l).length) = 256 * 2 ^ (8 * l.length) := Quick.Run.pow8_succ _
    show _ = b.toNat + 256 * number (l.map UInt8.ofBitVec)
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, p, ← fromLEBytes_toNat l,
      Nat.mod_eq_of_lt (a := b.toNat) (by omega), Nat.mod_eq_of_lt (a := BitVec.toNat _) (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
    omega

@[step] theorem take_word_spec (x : Slice U8) (o : Usize) :
    byte_io.take_word x o ⦃ r => o.val + 8 ≤ x.val.length ∧ r.val = number (((bytes x.val).drop o.val).take 8) ⦄ok := by
  unfold byte_io.take_word
  ob take_spec _ _ _ => a ⟨h, e⟩
  oend
  refine ⟨h, ?_⟩
  rw [← bytes_drop, ← bytes_take, ← show a.val = (x.val.drop o.val).take 8 from e]
  exact (fromLEBytes_toNat _).trans (by rw [List.map_map]; rfl)

@[step] theorem word_bytes_spec (w : U64) : byte_io.word_bytes w ⦃ r => bytes r.val = littleEndian 8 w.val ⦄ok := by
  unfold byte_io.word_bytes
  oend
  have e : number (bytes (core.num.U64.to_le_bytes w).val) = w.val := by
    have := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (w := 64) rfl w.bv)
    rw [fromLEBytes_toNat] at this
    simp only [core.num.U64.to_le_bytes, Array.from_val, bytes, List.map_map]; exact this
  have := Quick.Run.le_ofLE (bytes (core.num.U64.to_le_bytes w).val)
  rw [show (bytes _).length = 8 by simp] at this
  rw [← e]; exact this.symm

end FV.ByteIo
