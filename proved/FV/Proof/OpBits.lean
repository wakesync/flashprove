-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_bits.rs computes FV.Op.Bits.eval. -/
import FV.Gen.Funs
import FV.Op.Bits
import FV.Proof.Value
import FV.Proof.FieldPicks
import FV.Proof.FieldSmall
open Aeneas Aeneas.Std Result Tie fv FV.Field
namespace FV.OpBits
variable {data : Slice U8} {table : Slice field.F} {a b : Val}

theorem prime_eq {l : List field.F} {n g} (length : l.length = n) (entry : ∀ i < n, zs l i = g i) : Val.prime (l.map z) = .table .F n g := by
  subst length
  exact congrArg Val.prime (List.ext_getElem (by simp) fun i h _ => by rw [List.length_map] at h; simp [← entry i h, zs, h])
theorem binary_eq {l : List ext.E} {n g} (length : l.length = n) (entry : ∀ i < n, Ext.es l i = g i) : Val.binary (l.map (·.val)) = .table .E n g := by
  subst length
  exact congrArg Val.binary (List.ext_getElem (by simp) fun i h _ => by rw [List.length_map] at h; simp [← entry i h, Ext.es, h])
/-- Sums added to a fresh table. -/
theorem added_eq {old new : List field.F} {n f g} (h : Added old new (spread 0 1 n f)) (zeros : old = List.replicate n 0#u128) (same : ∀ i, f i = g i) :
    Val.prime (new.map z) = .table .F n g := by
  subst zeros
  refine prime_eq (by simp [h.length]) fun i hi => ?_
  simpa [zs, hi, z, same] using (h.wrote (by simp)).entry i hi

theorem weigh_spec (ha : ByteIo.bytes data.val = a.bytes) (hb : table.val.map z = b.fs) (first stride rows len) :
    op_bits.weigh data table first stride rows len ⦃ v => v.abs = Op.Bits.weigh a b first.val stride.val rows.val len.val ⦄ok := by
  unfold op_bits.weigh
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨hz, -⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, field_loop.view]
  ob FieldPicks.add_subsets_spec _ _ _ _ _ _ _ => out added
  oend
  refine added_eq added hz fun i => Finset.sum_congr rfl fun k _ => ?_
  simp [bitAt, Val.bit, field_digits.Rows.byte, field_loop.View.z, Value.byte_eq ha, Value.zs_eq hb, Nat.mul_add_div]

theorem picks_spec (ha : ByteIo.bytes data.val = a.bytes) (hb : table.val.map z = b.fs) (first stride rows len size start) :
    op_bits.picks data table first stride rows len size start
      ⦃ v => v.abs = Op.Bits.picks a b first.val stride.val rows.val len.val size.val start.val ⦄ok := by
  unfold op_bits.picks
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨hz, -⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  ob FieldPicks.add_picks_spec _ _ _ _ _ _ _ _ _ => out added
  oend
  exact added_eq added hz fun i => by simp only [field_digits.Rows.byte, Value.byte_eq ha, Value.zs_eq hb]

theorem prime_bits_spec (ha : ByteIo.bytes data.val = a.bytes) (first n) :
    op_bits.prime_bits data first n ⦃ v => v.abs = Op.Bits.spread .F a first.val n.val ⦄ok := by
  unfold op_bits.prime_bits
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨-, length⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine ospec_bind (update_spec (g := fun i => (a.bit (first.val + i) : ℕ)) fun i _ _ _ => ?_) fun out wrote => ?_
  · closure; ob o_add _ _ => k hk; ob FieldSmall.bit_spec _ _ => y hy; oend
    simp [z, hy, hk, bitAt, Val.bit, Value.byte_eq ha]
  oend
  exact prime_eq (wrote.length.trans length) fun i hi => by have := wrote.entry i hi; rwa [show (0#usize).val + i = i from Nat.zero_add i] at this

theorem binary_bits_spec (ha : ByteIo.bytes data.val = a.bytes) (first n) :
    op_bits.binary_bits data first n ⦃ v => v.abs = Op.Bits.spread .E a first.val n.val ⦄ok := by
  unfold op_bits.binary_bits
  ob Ext.zero_spec => _ -
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨-, length⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine ospec_bind (Ext.update_spec (g := fun i => (a.bit (first.val + i) : ℕ)) fun i _ _ _ => ?_) fun out wrote => ?_
  · closure; ob o_add _ _ => k hk; ob FieldSmall.bit_spec _ _ => y hy
    exact ospec_mono (Ext.count_spec _) fun r h => by rw [h, hy, hk, Value.byte_eq ha]; rfl
  oend
  exact binary_eq (wrote.length.trans length) fun i hi => by have := wrote.entry i hi; rwa [show (0#usize).val + i = i from Nat.zero_add i] at this

theorem word_spec (w : Slice Usize) (k : Usize) : w.index_usize k ⦃ r => (w.val.map (·.val)).getD k.val 0 = r.val ⦄ok :=
  ospec_mono (o_sidx _ _) fun r h => by simp [h]

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_bits.run code x w ⦃ v => v.abs = Op.Bits.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_bits.run
  ob Value.get_spec _ _ => a ha; ob Value.bytes_spec _ => data hd; rw [ha] at hd
  split_ifs with c c c
  · ob Value.get_spec _ _ => b hb; ob Value.fs_spec _ => table ht; rw [hb] at ht
    ob word_spec _ _ => _ h0; ob word_spec _ _ => _ h1; ob word_spec _ _ => _ h2; ob word_spec _ _ => _ h3
    exact ospec_mono (weigh_spec hd ht _ _ _ _) fun v h => by rw [h, ← h0, ← h1, ← h2, ← h3, c]; rfl
  · ob Value.get_spec _ _ => b hb; ob Value.fs_spec _ => table ht; rw [hb] at ht
    ob word_spec _ _ => _ h0; ob word_spec _ _ => _ h1; ob word_spec _ _ => _ h2
    ob word_spec _ _ => _ h3; ob word_spec _ _ => _ h4; ob word_spec _ _ => _ h5
    exact ospec_mono (picks_spec hd ht _ _ _ _ _ _) fun v h => by rw [h, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, c]; rfl
  · ob word_spec _ _ => _ h0; ob word_spec _ _ => _ h1
    exact ospec_mono (prime_bits_spec hd _ _) fun v h => by rw [h, ← h0, ← h1, c]; rfl
  · obtain ⟨k, c⟩ : ∃ k, code.val = k + 3 := ⟨code.val - 3, by scalar_tac⟩
    ob word_spec _ _ => _ h0; ob word_spec _ _ => _ h1
    exact ospec_mono (binary_bits_spec hd _ _) fun v h => by rw [h, ← h0, ← h1, c]; rfl
end FV.OpBits
