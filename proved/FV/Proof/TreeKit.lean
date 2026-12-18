-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the proofs about trees share: bytes as arrays, and texts made of runs of one length. -/
import FV.Proof.HashMany
import FV.Proof.Distinct
import FV.Proof.TreeMath
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Hash FV.HashMany
open Quick.Run (L L_toByteArray L_length L_inj)
namespace FV.TreeKit

/-- Rust's bytes as Lean's array. -/
def arr (l : List U8) : ByteArray := (bytes l).toByteArray
@[simp] theorem L_arr (l) : L (arr l) = bytes l := L_toByteArray _
@[simp] theorem size_arr (l) : (arr l).size = l.length := by rw [← L_length, L_arr, bytes_length]
theorem arr_eq {l a} (h : bytes l = L a) : arr l = a := L_inj (by rw [L_arr, h])

theorem map_arr {α} {nodes : List (Std.Array U8 32#usize)} {l : List α} {f : α → ByteArray}
    (h : nodes.map (bytes ·.val) = l.map fun x => L (f x)) : nodes.map (arr ·.val) = l.map f :=
  (List.map_inj_right (f := L) fun _ _ => L_inj).1 (by simpa only [List.map_map, Function.comp_def, L_arr] using h)

theorem o_extend (v : alloc.vec.Vec U8) (s : Slice U8) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w => w.val = v.val ++ s.val ⦄ok := by
  obtain ⟨t, e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  unfold alloc.vec.Vec.extend_from_slice
  split; swap; simp
  split <;> rename_i m <;> rw [e, Result.match.ok] at m <;> cases m
  simp [h]

theorem o_same {N} (x y : Std.Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y ⦃ b => b = true → x.val = y.val ⦄ok := by
  unfold core.array.equality.PartialEqArray.eq
  split; swap; simp
  have len : x.val.length = y.val.length := by simp
  generalize x.val = l, y.val = m at len
  induction l generalizing m with
  | nil => exact fun _ _ _ => (List.length_eq_zero_iff.1 len.symm).symm
  | cons a l ih =>
    obtain - | ⟨b, m⟩ := m; cases len
    rw [List.zip_cons_cons, List.allM]
    by_cases e : a = b
    · have := ih m (by simpa using len)
      simpa [e, liftFun2, core.cmp.impls.PartialEqU8.ne] using this
    · have : a.val ≠ b.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [e, this, liftFun2, core.cmp.impls.PartialEqU8.ne, pure]

variable {α : Type} {f : α → List UInt8} {n : ℕ}

section
variable {l : List α} (even : ∀ a ∈ l, (f a).length = n)
include even

theorem runs_length : (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap, List.map_congr_left even, List.map_const', List.sum_replicate_nat]

/-- The list is cut before entry j. -/
theorem run_get {j x} (found : l[j]? = some x) : ((l.flatMap f).drop (j * n)).take n = f x := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 found
  have front := runs_length (l := l.take j) fun a m => even a (List.mem_of_mem_take m)
  rw [List.length_take_of_le lt.le] at front
  conv_lhs => rw [← l.take_append_drop j, List.flatMap_append, List.drop_left' front, List.drop_eq_getElem_cons lt, List.flatMap_cons]
  exact List.take_left' (even _ (List.getElem_mem _))
end

theorem runs_of {x : Slice U8} {size : Usize} {l : List α} (e : bytes x.val = l.flatMap f) (h : ∀ i ∈ l, (f i).length = size.val)
    (pos : 0 < size.val) : hash_many.runs x size ⦃ r => r.val.map (bytes ·.val) = l.map fun i => H (f i) ⦄ok := by
  refine ospec_mono (runs_spec x size) fun r hr => hr.trans ?_
  rw [← bytes_length, e, runs_length h, Nat.mul_div_cancel _ pos]
  refine List.ext_getElem (by simp) fun j _ lt => ?_
  rw [List.length_map] at lt
  simp only [List.getElem_map, List.getElem_range, run_get h (List.getElem?_eq_getElem lt)]

theorem ranked_get {keys seen ranks : List ℕ} (h : Distinct.Ranked keys seen ranks) {i k r : ℕ}
    (hk : keys[i]? = some k) (hr : ranks[i]? = some r) : seen[r]? = some k := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hr
  exact h.get a b

end FV.TreeKit
