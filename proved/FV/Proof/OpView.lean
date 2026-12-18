-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_view.rs computes FV.Op.View.eval. -/
import FV.Gen.Funs
import FV.Proof.TreeKit
import FV.Op.View
import FV.Proof.Value
import FV.Proof.FieldBytes
import FV.Proof.ExtColumns
import FV.Proof.ExactDigits
open Aeneas Aeneas.Std Result Tie fv
open FV.ByteIo (bytes)
open FV.Op.View (entry bytesOf)
open KL.Bin (word)
namespace FV.OpView

theorem all_prime {old new n g} (h : Field.Wrote old new 0 n g) (size : old.length = n) : new.map Field.z = (List.range n).map g :=
  List.ext_getElem (by simp [h.length, size]) fun j lt _ => by
    rw [List.length_map] at lt
    simpa [Field.zs, lt] using h.entry j (by rwa [← size, ← h.length])
theorem all_binary {old new n g} (h : Ext.Wrote old new 0 n g) (size : old.length = n) : new.map (·.val) = (List.range n).map g :=
  List.ext_getElem (by simp [h.length, size]) fun j lt _ => by
    rw [List.length_map] at lt
    simpa [Ext.es, lt] using h.entry j (by rwa [← size, ← h.length])

variable (s : Slice U8) (n : Usize)

/-- Makes the vector of zeros, and calls the routine that fills it. -/
local macro "filled " spec:term " => " wrote:ident size:ident : tactic => `(tactic| (
  refine ospec_bind (oo (alloc.vec.from_elem_spec _ _ _ rfl)) fun zeros h => ?_
  have $size : zeros.slice.val.length = _ := h.2
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine ospec_bind $spec fun table $wrote => ?_
  oend))

theorem entries_spec (width : Usize) : op_view.entries s n width ⦃ r =>
    r.val.map Field.z = (List.range n.val).map fun j => (entry (bytes s.val) width.val j : Z) ⦄ok := by
  unfold op_view.entries
  ob o_assert _ => _ known
  filled FieldBytes.entries_spec _ _ _ _ _ => wrote size
  refine all_prime (wrote.congr fun j _ => ?_) size
  rw [FieldBytes.toZ_entry, Quick.Run.L_toByteArray]
  obtain rfl | rfl : width = 8#usize ∨ width = 16#usize := by simpa only [Bool.or_eq_true, decide_eq_true_eq] using known
  all_goals simp [entry, FieldBytes.numberAt]

theorem words_spec : op_view.words s n ⦃ r => r.val.map (·.val) = (List.range n.val).map fun j => word (entry (bytes s.val) 8 j) ⦄ok := by
  unfold op_view.words
  ob Ext.zero_spec => _ _
  filled Ext.words_spec _ _ _ _ => wrote size
  exact all_binary wrote size

theorem elements_spec : op_view.elements s n ⦃ r => r.val.map (·.val) =
    (List.range n.val).map fun j => word (entry (bytes s.val) 8 (2 * j)) + KL.Bin.y * word (entry (bytes s.val) 8 (2 * j + 1)) ⦄ok := by
  unfold op_view.elements
  ob Ext.zero_spec => _ _
  filled Ext.elements_spec _ _ _ _ => wrote size
  refine all_binary (wrote.congr fun j _ => ?_) size
  rw [Ext.eltAt, Ext.mk_words, show 16 * j + 8 = 8 * (2 * j + 1) by omega, show 16 * j = 8 * (2 * j) by omega]; rfl

theorem columns_spec : op_view.columns s n ⦃ r => r.val.map (·.val) = (List.range n.val).map (Ext.column s.val) ⦄ok := by
  unfold op_view.columns
  ob Ext.zero_spec => _ _
  filled Ext.columns_spec _ _ _ _ => wrote size
  exact all_binary wrote size

theorem written_spec (table : Slice ext.E) : op_view.written table n ⦃ r =>
    bytes r.val = (List.range n.val).flatMap fun j => bytesOf (Ext.es table.val j) ⦄ok := by
  unfold op_view.written
  ob o_mul _ _ => m (hm : _ = 16 * _)
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨-, size⟩
  refine for_inv (fun i (r : alloc.vec.Vec U8) => r.val.length = 16 * n.val ∧
    bytes (r.val.take (16 * i)) = (List.range i).flatMap fun j => bytesOf (Ext.es table.val j)) ⟨size.trans hm, rfl⟩ fun i r _ le ⟨len, inv⟩ => ?_
  unfold op_view.written_loop.body
  for_next lt
  swap
  · oend; rwa [show i.val = n.val by simp at le lt; omega, List.take_of_length_le len.le] at inv
  rename_i i' next
  ob o_sidx _ _ => a ha
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  ob o_mul _ _ => o (ho : _ = 16 * _)
  ob Ext.low_spec _ => low hlow
  ob ByteIo.word_bytes_spec _ => first hfirst
  ob ByteIo.put_spec _ _ _ => r₁ ⟨-, (h₁ : _ = r.val.take _ ++ _ ++ r.val.drop _)⟩
  ob o_add _ _ => o' (ho' : _ = _ + 8)
  ob Ext.high_spec _ => high hhigh
  ob ByteIo.word_bytes_spec _ => second hsecond
  ob ByteIo.put_spec _ _ _ => r₂ ⟨-, h₂⟩
  oend
  have step {old new part : List U8} {o} (h : new = old.take o ++ part ++ old.drop (o + part.length)) (size : part.length = 8) (room : o + 8 ≤ old.length) :
      new.length = old.length ∧ new.take (o + 8) = old.take o ++ part := by
    subst h; exact ⟨by simp; omega, List.take_left' (by simp; omega)⟩
  have lt : i.val < n.val := lt
  obtain ⟨len₁, take₁⟩ := step h₁ (by simp) (by omega)
  obtain ⟨len₂, take₂⟩ := step h₂ (by simp) (by omega)
  refine ⟨lt, next, rfl, (by omega : r₂.val.length = _), ?_⟩
  change bytes (r₂.val.take _) = _
  rw [show 16 * (i.val + 1) = o'.val + 8 by omega, take₂, ho', take₁, ho, ByteIo.bytes_append, ByteIo.bytes_append, inv]
  simp [List.range_succ, hfirst, hsecond, hlow, hhigh, bytesOf, Ext.es, ha]

theorem converted_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_view.converted code x w ⦃ v => v.abs = Op.View.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_view.converted
  ob Value.get_spec _ _ => source (hs : _ = x.vals.getD 0 _)
  ob o_sidx _ _ => n (hn : w.val[0]? = _)
  ob o_assert _ => _ known
  have count : (w.val.map (·.val)).getD 0 0 = n.val := by simp [hn]
  simp only [Op.View.eval, ← hs, count]
  split_ifs with c₀ c₁ c₂ c₃ c₇ c₅
  · subst c₀
    ob Value.bytes_spec _ => s same
    ob o_sidx _ _ => width (hw : w.val[1]? = _)
    ob entries_spec _ _ _ => r h
    oend; simp [value.Val.abs.eq_2, h, same, hw, Val.table]
  · subst c₁; ob Value.bytes_spec _ => s same; ob words_spec _ _ => r h; oend; rw [← same]; exact congrArg Val.binary h
  · subst c₂; ob Value.bytes_spec _ => s same; ob elements_spec _ _ => r h; oend; rw [← same]; exact congrArg Val.binary h
  · subst c₃; ob Value.bytes_spec _ => s same; ob columns_spec _ _ => r h; oend; rw [← same]; exact congrArg Val.binary h
  · subst c₇
    ob Value.bytes_spec _ => s same; ob o_sidx _ _ => first (h₁ : w.val[1]? = _)
    unfold op_view.part; simp only [bind_assoc]
    ob o_add _ _ => last hlast; ob o_srange' _ _ => y ⟨-, -, hy⟩; ob TreeKit.o_extend _ _ => r h
    oend; rw [← same]; simp [value.Val.abs, h, hy, hlast, h₁]
  · subst c₅
    ob Value.fs_spec _ => s same
    ob o_sidx _ _ => width (h₁ : w.val[1]? = _); ob o_sidx _ _ => digits (h₂ : w.val[2]? = _)
    ob o_sidx _ _ => signed (h₃ : w.val[3]? = _); ob o_sidx _ _ => odd (h₄ : w.val[4]? = _)
    ob ExactDigits.digits_spec _ _ _ _ _ _ => r (h : _ = _)
    have flag (a : Usize) : (a != 0#usize) = (a.val != 0) := by rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; scalar_tac
    oend; simp [value.Val.abs.eq_2, h, Value.zs_eq same, h₁, h₂, h₃, h₄, flag, Op.View.digits, Val.table]
  · obtain rfl : code = 4#usize := by simpa only [Bool.or_eq_true, decide_eq_true_eq, c₀, c₁, c₂, c₃, c₇, c₅, false_or] using known
    ob Value.es_spec _ => s same; ob written_spec _ _ => r h; oend; rw [← Value.es_eq same]; exact congrArg Val.ofBytes h

theorem literal_spec (w : Slice Usize) : op_view.literal w ⦃ r => bytes r.val = (w.val.map (·.val)).map .ofNat ⦄ok := by
  unfold op_view.literal
  refine for_inv (fun i (r : alloc.vec.Vec U8) => bytes r.val = ((w.val.take i).map (·.val)).map .ofNat) rfl fun i r _ le inv => ?_
  unfold op_view.literal_loop.body
  for_next lt
  swap
  · oend; rwa [List.take_of_length_le (by simp at le lt; omega)] at inv
  rename_i i' next
  ob o_sidx _ _ => a ha
  simp only [lift, bind_tc_ok]
  ob o_push _ _ => r' h
  oend
  refine ⟨lt, next, rfl, ?_⟩
  have : ByteIo.u8 (UScalar.cast .U8 a) = .ofNat a.val := UInt8.toNat_inj.1 (by rw [ByteIo.toNat_u8, UScalar.cast_val_eq]; simp)
  rw [h, ByteIo.bytes_append, inv, List.take_add_one, ha]; simp [bytes, this]

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_view.run code x w ⦃ v => v.abs = Op.View.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_view.run
  split_ifs with c
  · subst c; ob literal_spec _ => r h; oend; exact congrArg Val.ofBytes h
  · exact converted_spec _ _ _
end FV.OpView
