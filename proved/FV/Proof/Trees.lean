-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- trees.rs against KL.File.opening. -/
import FV.Gen.Funs
import FV.Proof.TreePaths
import FV.Proof.TreeLeaves
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Distinct FV.TreeKit FV.TreePaths FV.TreeLeaves
open KL.File (cut)
open KL.Hash (blake)
open FlashProve.Compiler (TreeShape)
namespace FV.Trees

export Distinct (nums)
export TreeKit (arr)

@[simps] def toShape (s : trees.Shape) : TreeShape := ⟨s.leaves.val, s.leaf_length.val, toRule s.rule, s.fours⟩

/-- Where the content of leaf q begins, in an opening that begins at pos. -/
def start (shape : TreeShape) (pos q : ℕ) : ℕ := pos + (shape.rule.saltLength + shape.leafLength) * q + shape.rule.saltLength
/-- The contents of an opening's n leaves. -/
def contents (a : ByteArray) (shape : TreeShape) (pos n : ℕ) : List ByteArray := (List.range n).map fun q => cut a (start shape pos q) shape.leafLength

@[step] theorem in_fours_spec (shape) : trees.in_fours shape ⦃ b => (b = true ↔ (toShape shape).InFours) ⦄ok := by
  unfold trees.in_fours TreeShape.InFours
  split; swap; simp [*]
  ob o_rem _ _ => r ⟨-, hr⟩
  replace hr : r.val = shape.leaves.val % 4 := hr
  split <;> rename_i c <;> rw [UScalar.eq_equiv, hr] at c <;> simp_all [Nat.dvd_iff_mod_eq_zero]

/-- If the Rust returns, Lean's opening succeeds on the same bytes and ends at the same position. -/
@[step] theorem opening_spec (proof : Slice U8) (pos : Usize) (shape) (root : Std.Array U8 32#usize) (places : alloc.vec.Vec Usize) :
    trees.opening proof pos shape root places ⦃ pos' =>
    KL.File.opening (blake true) (arr proof.val) (toShape shape) (arr root.val) (nums places.val) pos.val =
      some (contents (arr proof.val) (toShape shape) pos.val places.val.length, pos'.val) ⦄ok := by
  unfold trees.opening
  ob leaves_spec _ _ _ _ _ => ⟨nodes, mid⟩ ⟨hmid, fits, hn⟩
  simp only [o_deref] at hmid hn
  have len : places.val.length = nodes.val.length := by simpa using (congrArg List.length hn).symm
  ob in_fours_spec _ => b hb
  refine ospec_mono (P := fun pos' : Usize => (if (toShape shape).InFours
    then KL.File.fours (blake true) (arr proof.val) (known places.val nodes.val) >>= KL.File.paths (blake true) (arr proof.val) (shape.leaves.val / 4) (arr root.val)
    else KL.File.paths (blake true) (arr proof.val) shape.leaves.val (arr root.val) (known places.val nodes.val)) mid.val = some ((), pos'.val)) ?_ fun pos' h => ?_
  · simp only [← hb]
    split
    · ob fours_spec _ _ _ _ _ (by simpa only [o_deref] using len) => ⟨above, hashed, o⟩ h
      ob o_div _ _ => n ⟨-, hn⟩
      refine ospec_mono (paths_spec _ _ _ _ _ _) fun pos' e => ?_
      simp only [WP.uncurry'_pair, o_deref] at h
      rw [hn] at e
      simp only [Bind.bind, StateT.bind, h]; exact e
    · exact paths_spec _ _ _ _ _ _
  have read := TreeMath.leaves_eq (blake true) (arr proof.val) (toShape shape) pos.val (nums places.val) 0 (by simpa [hmid] using fits)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.length_map] at read
  have seq {α β} {x : KL.File.Cur α} {k : α → KL.File.Cur β} {o r o'} (e : x o = some (r, o')) : (x >>= k) o = k r o' := by
    simp only [Bind.bind, StateT.bind, e]; rfl
  rw [KL.File.opening, seq read]
  refine (seq (r := ()) (o' := pos'.val) ?_).trans ?_
  · have zip {f : ℕ × ℕ → ByteArray} (l : List ℕ) : l.zip (l.zipIdx.map f) = l.zipIdx.map fun q => (q.1, f q) := by
      rw [← List.zip_map', List.zipIdx_map_fst]
    rw [← h, known, hn, hmid, zip, List.map_map]; rfl
  · refine congrArg (fun l => some (l, _)) (List.ext_getElem (by simp [contents]) fun q _ _ => ?_)
    simp [contents, start]

/-- The same for places that may repeat: each is opened where it last comes, and starts has the beginning of each one's content. -/
@[step] theorem query_spec (proof : Slice U8) (pos : Usize) (shape) (root : Std.Array U8 32#usize) (all : Slice Usize) :
    trees.query proof pos shape root all ⦃ starts pos' => let places := (KL.File.lasts (nums all.val)).2
    ∃ found, KL.File.opening (blake true) (arr proof.val) (toShape shape) (arr root.val) places pos.val = some (found, pos'.val) ∧
      (nums all.val).map (fun p => (KL.File.tab (places.zip found))[p]?.getD .empty) =
        (nums starts.val).map (cut (arr proof.val) · shape.leaf_length.val) ⦄ok := by
  unfold trees.query
  ob lasts_spec _ => ⟨places, ranks⟩ ⟨hp, ranked⟩
  ob opening_spec _ _ _ _ _ => pos' opened
  ob salt_length_spec _ => salt hsalt
  ob o_add _ _ => size hsize
  refine ospec_bind (P := fun r : alloc.vec.Vec Usize => nums r.val = (nums ranks.val).map (start (toShape shape) pos.val)) ?_ fun starts hs => ?_
  · refine for_inv (fun i s => nums s.val = ((nums ranks.val).map (start (toShape shape) pos.val)).take i) (by simp) fun i s _ _ h => ?_
    unfold trees.query_loop.body
    for_next lt
    · rename_i j hj
      ob o_vidx _ _ => r hr
      ob o_mul _ _ => a ha
      ob o_add _ _ => b hb
      ob o_add _ _ => c hc
      ob o_push _ _ => t ht
      oend
      refine ⟨lt, hj, rfl, ?_⟩
      rw [take_snoc (x := c.val) (by simp [hr, start, hc, hb, ha, hsize, hsalt]), ← h, ht]; simp
    · oend; exact h.trans (List.take_of_length_le (by simpa using lt))
  oend
  simp only [WP.uncurry'_pair, (KL.File.lasts_eq _).1, ← hp]
  refine ⟨_, opened, ?_⟩
  rw [hs, List.map_map (l := nums ranks.val), ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine ranked.imp fun p r h => ?_
  have lt : r < places.val.length := by simpa using (List.getElem?_eq_some_iff.1 h).1
  rw [KL.File.tab_get, TreeMath.lookup_apart (d := cut (arr proof.val) (start (toShape shape) pos.val r) shape.leaf_length.val)]; rfl
  · rw [List.map_fst_zip (by simp [contents]), hp]; exact List.nodup_dedup _
  · exact List.mem_of_getElem? (i := r) (List.getElem?_zip_eq_some.2 ⟨h, by simp [contents, lt]⟩)

end FV.Trees
