-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- value.rs: a Rust register as an FV.Val. -/
import FV.Gen.Funs
import FV.Val
import FV.Proof.FieldLoop
import FV.Proof.ExtLoop
import FV.Proof.ByteIo
import FV.Proof.Residue
import FV.Proof.Third
open Aeneas Aeneas.Std Result Tie fv

def fv.value.Transcript.abs (t : value.Transcript) : FV.Transcript := ⟨FV.ByteIo.bytes t.state.val, t.from.val, t.pos.val, FV.ByteIo.bytes t.got.val⟩
def fv.value.Val.abs : value.Val → FV.Val
  | .Freed => .none
  | .Prime v => .prime (v.val.map FV.Field.z)
  | .Binary v => .binary (v.val.map (·.val))
  | .Bytes v => .ofBytes (FV.ByteIo.bytes v.val)
  | .Numbers v => .numbers (v.val.map (·.val))
  | .Transcript t => .transcript t.abs
  | .Late m v => .residues (m.q.val / 2) ((v.val.map (FV.Residue.res m.q.val)).map ZMod.val)
  | .Third v => .third (v.val.map FV.Third.g)
  | .Logs v => .logs (v.val.map FV.Third.l)
def fv.value.Args.vals (x : value.Args) : List FV.Val := x.which.val.map fun r => ((x.registers.val ++ x.shared.val).getD r.val .Freed).abs

namespace FV.Value
variable (v : value.Val)

@[step] theorem get_spec (x : value.Args) (k : Usize) : value.Args.get x k ⦃ v => v.abs = x.vals.getD k.val .none ⦄ok := by
  unfold value.Args.get
  step* <;> simp_all [value.Args.vals, List.getElem?_append_left, List.getElem?_append_right]
@[step] theorem fs_spec : value.Val.fs v ⦃ s => s.val.map Field.z = v.abs.fs ⦄ok := by
  cases v <;> simp [value.Val.fs, value.Val.abs, alloc.vec.Vec.deref]
@[step] theorem es_spec : value.Val.es v ⦃ s => s.val.map (·.val) = v.abs.es ⦄ok := by
  cases v <;> simp [value.Val.es, value.Val.abs, alloc.vec.Vec.deref]
theorem gs_spec : value.Val.gs v ⦃ s => s.val.map Third.g = v.abs.gs ⦄ok := by
  cases v <;> simp [value.Val.gs, value.Val.abs, Val.gs, alloc.vec.Vec.deref]
theorem ls_spec : value.Val.ls v ⦃ s => s.val.map Third.l = v.abs.ls ⦄ok := by
  cases v <;> simp [value.Val.ls, value.Val.abs, Val.ls, alloc.vec.Vec.deref]
@[step] theorem bytes_spec : value.Val.bytes v ⦃ s => ByteIo.bytes s.val = v.abs.bytes ⦄ok := by
  cases v <;> simp [value.Val.bytes, value.Val.abs, value.Transcript.abs, alloc.vec.Vec.deref]
@[step] theorem nats_spec : value.Val.nats v ⦃ s => s.val.map (·.val) = v.abs.nats ⦄ok := by
  cases v <;> simp [value.Val.nats, value.Val.abs, alloc.vec.Vec.deref]
@[step] theorem transcript_spec : value.Val.transcript v ⦃ t => v.abs = .transcript t.abs ⦄ok := by
  cases v <;> simp [value.Val.transcript, value.Val.abs]

theorem abs_late {m h} (V : Residue.Valid m (2 * h + 1)) (l) : (value.Val.Late m l).abs = .residues h ((l.val.map (Residue.res (2 * h + 1))).map ZMod.val) := by
  rw [value.Val.abs, V.q, show (2 * h + 1) / 2 = h by omega]
@[step] theorem modulus_spec : value.Val.modulus v ⦃ m => Residue.Valid m (2 * v.abs.half + 1) ⦄ok := by
  cases v <;> simp only [value.Val.modulus, ospec_fail]
  rename_i m _
  ob Residue.check_spec _ => _ V; oend
  have := V.odd; have := V.short
  rwa [show m.q.val = 2 * (m.q.val / 2 % 2 ^ 125) + 1 by omega] at V
theorem rs_spec {m h} (V : Residue.Valid m (2 * h + 1)) (v : value.Val) :
    value.Val.rs v m.q ⦃ s => s.val.map (Residue.res (2 * h + 1)) = v.abs.rs.map Nat.cast ⦄ok := by
  cases v <;> simp only [value.Val.rs, ospec_fail]
  ob o_assert _ => _ same; oend
  rw [value.Val.abs, same, V.q]; simp only [Val.rs, o_deref, List.map_map, Function.comp_def, ZMod.natCast_zmod_val]

/-! The entries of which the bulk routines speak are the value's. -/
theorem zs_eq {l} {a : Val} (h : l.map Field.z = a.fs) : Field.zs l = a.f := funext fun i => by
  simp only [Field.zs, Val.f, ← h, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp [Field.z]
theorem es_eq {l : List ext.E} {a : Val} (h : l.map (·.val) = a.es) : Ext.es l = a.e := funext fun i => by
  simp only [Ext.es, Val.e, ← h, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
theorem byte_eq {l} {a : Val} (h : ByteIo.bytes l = a.bytes) : Field.nats l = a.byte := funext fun i => by
  simp only [Field.nats, Val.byte, ← h, ByteIo.bytes, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
theorem nat_eq {l : List Usize} {a : Val} (h : l.map (·.val) = a.nats) : Field.nats l = a.nat := funext fun i => by
  simp only [Field.nats, Val.nat, ← h, List.getD_eq_getElem?_getD, List.getElem?_map]
end FV.Value
