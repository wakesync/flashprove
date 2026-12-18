-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- tree_leaves.rs against KL.File.leaf. -/
import FV.Gen.Funs
import FV.Proof.TreeKit
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Hash FV.HashMany FV.Distinct FV.TreeKit
open Quick.Run (L)
open KL.File (cut L_cut)
open KL.Hash (blake)
open FlashProve.Compiler (LeafRule littleEndian leafMark tagged)
namespace FV.TreeLeaves

def toRule : tree_leaves.Rule → LeafRule
  | .Salted tree padded => .salted tree.val padded
  | .Whole => .whole
  | .Parts count => .parts count.val

/-! ## A leaf's digest, on lists -/

def ending (on : Bool) (n u : ℕ) : List UInt8 := if on then if n % 2 = 0 then [u.toUInt8] else [0, (u + 128).toUInt8] else []
def mark (tree place : ℕ) : List UInt8 := littleEndian 4 place ++ littleEndian 2 (leafMark tree place)
def padding (padded : Bool) (n : ℕ) : ℕ := if padded then (64 - n % 64) % 64 else 0
def partHash (x : List UInt8) : List UInt8 := H (x ++ ending (x.length != 128) x.length 16)

def leafL (place : ℕ) (salt content : List UInt8) : LeafRule → List UInt8
  | .salted tree padded => let x := content ++ .replicate (padding padded content.length) 0 ++ salt ++ mark tree place
    H (x ++ ending true x.length 1)
  | .whole => H content
  | .parts count => let n := content.length / count
    let x := (List.range count).flatMap fun i => partHash ((content.drop (n * i)).take n)
    H (x ++ ending (count != 8) x.length 18)

theorem tagged_eq (u x) : tagged u x = x ++ ending true x.length u := by rw [tagged, ending, if_pos rfl]; split <;> rfl
theorem unless_eq (a b : ℕ) (u x) : (if a = b then x else tagged u x) = x ++ ending (a != b) x.length u := by
  by_cases h : a = b
  · simp [h, ending]
  · rw [if_neg h, tagged_eq, bne_iff_ne.2 h]

theorem L_leaf (rule place salt content) : L (KL.File.leaf (blake true) rule place salt content) = leafL place (L salt) (L content) rule := by
  have h (x) : (FlashProve.Compiler.hash x).evaluate _ = H x := (KL.File.hashL_eq (KL.Hash.blake_eq true) x).symm
  rw [KL.File.L_leaf (KL.Hash.blake_eq true)]
  cases rule with
  | whole => exact h _
  | salted tree padded =>
    simp only [LeafRule.hash, h, leafL, ← tagged_eq, mark, padding]
    cases padded <;> simp
  | parts count => simp only [LeafRule.hash, FlashProve.Compiler.evaluate_bind, FlashProve.Compiler.evaluate_mapM, h, unless_eq]; rfl

/-- n bytes from o on. -/
abbrev part (x : List UInt8) (o n : ℕ) : List UInt8 := (x.drop o).take n
theorem part_length {x o n} (h : o + n ≤ x.length) : (part x o n).length = n := by simp; omega
theorem part_part {x o m p n} (h : p + n ≤ m) : part (part x o m) p n = part x (o + p) n := by
  simp only [part, List.drop_take, List.take_take, List.drop_drop]; congr 1; omega
theorem run_le {q n : ℕ} (size) (h : q < n) : size * q + size ≤ size * n := Nat.mul_le_mul_left size h

/-! ## The Rust -/

@[step] theorem salt_length_spec (rule) : tree_leaves.salt_length rule ⦃ n => n.val = (toRule rule).saltLength ⦄ok := by
  cases rule <;> exact (ospec_ok _).2 rfl

theorem ending_spec (on n tag) : tree_leaves.ending on n tag ⦃ r => bytes r.val = ending on n.val tag.val ⦄ok := by
  have byte (x : U8) : u8 x = x.val.toUInt8 := UInt8.ofNat_toNat.symm
  unfold tree_leaves.ending ending
  split; swap; oend; rfl
  ob o_rem _ _ => r ⟨-, hr⟩
  replace hr : r.val = n.val % 2 := hr
  split <;> rename_i c
  · refine ospec_mono (o_push _ _) fun v hv => ?_
    rw [if_pos (by rw [← hr, c]; rfl), hv, ← byte]; rfl
  · ob o_push _ _ => w hw
    ob o_add _ _ => t ht
    refine ospec_mono (o_push _ _) fun v hv => ?_
    rw [if_neg fun h : _ = 0 => c (UScalar.eq_of_val_eq (hr.trans h)), hv, hw, ← show t.val = tag.val + 128 from ht, ← byte]; rfl

theorem mark_spec (place tree) : tree_leaves.mark place tree ⦃ r => bytes r.val = mark tree.val place.val ⦄ok := by
  unfold tree_leaves.mark
  simp only [lift, bind_tc_ok]
  ob o_shr _ _ => a ⟨-, ha⟩
  ob o_shr _ _ => b ⟨-, hb⟩
  ob o_shr _ _ => c ⟨-, hc⟩
  ob o_shr _ _ => d ⟨-, hd⟩
  oend
  have : tree.val < 256 := tree.bv.isLt
  simp [mark, littleEndian, leafMark, List.range_succ, Std.Array.make, ← UInt8.toNat_inj, UScalar.cast_val_eq, ha, hb, hc, hd, Nat.shiftRight_eq_div_pow]
  omega

theorem padding_spec (padded n) : tree_leaves.padding_length padded n ⦃ r => r.val = padding padded n.val ⦄ok := by
  unfold tree_leaves.padding_length padding
  split; swap; oend; rfl
  ob o_rem _ _ => a ⟨-, ha⟩
  ob o_sub _ _ => b ⟨-, hb⟩
  exact ospec_mono (o_rem _ _) fun c hc => by rw [hc.2, hb, ha]; rfl

/-- A loop that appends f i in turn i. -/
theorem appends {body} {n : Usize} {text : alloc.vec.Vec U8} (f : ℕ → List UInt8)
    (h : ∀ (i : Usize) (s : alloc.vec.Vec U8), body ((⟨i, n⟩ : core.ops.range.Range Usize), s) ⦃ r => match r with
      | ControlFlow.cont (t, s') => i.val < n.val ∧ t.start.val = i.val + 1 ∧ t.end = n ∧ bytes s'.val = bytes s.val ++ f i.val
      | .done s' => n.val ≤ i.val ∧ s' = s ⦄ok) :
    loop body (⟨0#usize, n⟩, text) ⦃ r => bytes r.val = bytes text.val ++ (List.range n.val).flatMap f ⦄ok := by
  refine for_inv (fun i s => bytes s.val = bytes text.val ++ (List.range i).flatMap f) (by simp) fun i s _ le inv => ospec_mono (h i s) ?_
  rintro (⟨t, s'⟩ | s') h
  · exact ⟨h.1, h.2.1, h.2.2.1, by simp [h.2.2.2, inv, List.range_succ]⟩
  · have := h.1
    rwa [show i.val = n.val by simp at le; omega, ← h.2] at inv

theorem salted_spec (columns : Slice U8) (length : Usize) (tree padded) (places : Slice Usize)
    (size : columns.val.length = (32 + length.val) * places.val.length) : tree_leaves.salted columns length tree padded places ⦃ r =>
    r.val.map (bytes ·.val) = (List.range places.val.length).map fun q => leafL ((nums places.val).getD q 0)
      (part (bytes columns.val) ((32 + length.val) * q) 32) (part (bytes columns.val) ((32 + length.val) * q + 32) length.val)
      (.salted tree.val padded) ⦄ok := by
  unfold tree_leaves.salted
  ob padding_spec _ _ => pad hpad
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨hz, -⟩
  ob o_add _ _ => bare hbare
  ob o_add _ _ => total htotal
  ob ending_spec _ _ _ => tail htail
  ob o_add _ _ => stride hstride
  ob o_add _ _ => extra hextra
  ob o_any _ => _ -
  replace hstride : stride.val = 32 + length.val := hstride
  replace hbare : bare.val = pad.val + 38 := by simpa [hz] using hbare
  rw [← hstride] at size ⊢
  let f q := .replicate pad.val 0 ++ part (bytes columns.val) (stride.val * q) 32 ++ mark tree.val ((nums places.val).getD q 0) ++ bytes tail.val
  refine ospec_bind (appends f fun q s => ?_) fun tails ht => ?_
  · unfold tree_leaves.salted_loop.body
    for_next lt
    swap; oend; exact ⟨lt, rfl⟩
    rename_i j hj
    simp only [lift, bind_tc_ok]
    ob TreeKit.o_extend _ _ => s1 h1
    ob o_mul _ _ => o ho
    ob take_spec _ _ _ => salt ⟨-, hsalt⟩
    ob TreeKit.o_extend _ _ => s2 h2
    ob o_sidx _ _ => p hp
    ob mark_spec _ _ => m hm
    ob TreeKit.o_extend _ _ => s3 h3
    ob TreeKit.o_extend _ _ => s4 h4
    oend
    have : (UScalar.cast .U64 p).val = p.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (p.bv.isLt.trans_le (Nat.pow_le_pow_right (by omega) System.Platform.numBits_le))
    rw [this] at hm
    exact ⟨lt, hj, rfl, by simp [f, h4, h3, h2, h1, hz, hsalt, ho, hm, hp]⟩
  ob o_srange' _ _ => heads ⟨-, -, hh⟩
  rw [List.take_of_length_le (by simp)] at hh
  refine ospec_mono (many_spec _ _ _ _ _ _) fun r hr => hr.trans (List.map_congr_left fun q m => congrArg H ?_)
  have fit {q} (m : q ∈ List.range places.val.length) : stride.val * q + 32 + length.val ≤ (bytes columns.val).length := by
    have := run_le stride.val (List.mem_range.1 m); rw [bytes_length]; omega
  have marked (t p) : (mark t p).length = 6 := rfl
  have len q (m : q ∈ List.range places.val.length) : (f q).length = extra.val := by
    simp only [f, List.length_append, marked, part_length (Nat.le_of_add_right_le (fit m))]; simp [hextra, hbare]
  rw [o_deref, ht, o_wcap, bytes_nil, List.nil_append, Slice.len_val, run_get len (List.getElem?_range (List.mem_range.1 m))]
  simp only [List.length_append, marked, part_length (fit m), part_length (Nat.le_of_add_right_le (fit m)), ← hpad]
  simp [f, htail, htotal, hbare, hh, Nat.add_assoc, Nat.mul_comm q, Nat.add_comm 32]

theorem bne_val (a b : Usize) : (a != b) = (a.val != b.val) := by rw [Bool.eq_iff_iff]; simp

theorem part_digests_spec (columns : Slice U8) (length count n : Usize) (size : columns.val.length = length.val * n.val) :
    tree_leaves.part_digests columns length count n ⦃ r => count.val ≠ 0 ∧ ∀ q < n.val, ∀ i < count.val,
    (r.val.map (bytes ·.val))[count.val * q + i]? = some (partHash
      (part (part (bytes columns.val) (length.val * q) length.val) (length.val / count.val * i) (length.val / count.val))) ⦄ok := by
  unfold tree_leaves.part_digests
  ob o_div _ _ => m ⟨c0, hm⟩
  ob ending_spec _ _ _ => tail htail
  ob o_add _ _ => run hrun
  ob o_mul _ _ => all hall
  ob o_any _ => _ -
  rw [bne_val] at htail
  let f i := part (bytes columns.val) (length.val * (i / count.val) + m.val * (i % count.val)) m.val ++ bytes tail.val
  refine ospec_bind (appends f fun i s => ?_) fun text ht => ?_
  · unfold tree_leaves.part_digests_loop.body
    for_next lt
    swap; oend; exact ⟨lt, rfl⟩
    rename_i j hj
    ob o_div _ _ => q ⟨-, hq⟩
    ob o_mul _ _ => a ha
    ob o_rem _ _ => c ⟨-, hc⟩
    ob o_mul _ _ => b hb
    ob o_add _ _ => o ho
    ob o_add _ _ => e he
    ob o_srange' _ _ => x ⟨-, -, hx⟩
    ob TreeKit.o_extend _ _ => s1 h1
    ob TreeKit.o_extend _ _ => s2 h2
    oend
    exact ⟨lt, hj, rfl, by simp [f, h2, h1, hx, he, ho, hb, hc, ha, hq]⟩
  have inner {i} (lt : i < count.val) : m.val * i + m.val ≤ length.val := (run_le _ lt).trans (hm ▸ Nat.div_mul_le_self ..)
  have len {q i} (lt : q < n.val) (lt' : i < count.val) : (part (bytes columns.val) (length.val * q + m.val * i) m.val).length = m.val :=
    part_length (by have := run_le length.val lt; have := inner lt'; rw [bytes_length]; omega)
  replace hrun : run.val = m.val + (bytes tail.val).length := by simpa using hrun
  refine ospec_mono (runs_of (l := List.range all.val) (f := f) (by simpa using ht) (fun i h => ?_) ?_) fun r hr => ⟨c0, fun q lt i lt' => ?_⟩
  · rw [hrun, List.length_append, len (Nat.div_lt_of_lt_mul (hall ▸ List.mem_range.1 h)) (Nat.mod_lt _ (by omega))]
  · by_cases z : m.val = 0
    · simp [hrun, htail, z, ending]
    · omega
  · rw [hr, List.getElem?_map, List.getElem?_range (by have := run_le count.val lt; omega), ← hm, part_part (inner lt'), partHash, len lt lt']
    simp only [Option.map_some, f, Nat.mul_add_div (Nat.pos_of_ne_zero c0), Nat.mul_add_mod, Nat.div_eq_of_lt lt', Nat.mod_eq_of_lt lt', htail]; rfl

theorem append_digests_spec (text) (digests : Slice (Std.Array U8 32#usize)) (first count : Usize) :
    tree_leaves.append_digests text digests first count ⦃ r => bytes r.val = bytes text.val ++
      (List.range count.val).flatMap fun i => (digests.val.map (bytes ·.val))[first.val + i]?.getD [] ⦄ok := by
  refine appends _ fun i s => ?_
  unfold tree_leaves.append_digests_loop.body
  for_next lt
  swap; oend; exact ⟨lt, rfl⟩
  rename_i j hj
  simp only [lift, bind_tc_ok]
  ob o_add _ _ => k hk
  ob o_sidx _ _ => d hd
  ob TreeKit.o_extend _ _ => s1 h1
  oend
  exact ⟨lt, hj, rfl, by simp [h1, ← hk, hd]⟩

theorem parts_spec (columns : Slice U8) (length count n : Usize) (size : columns.val.length = length.val * n.val) :
    tree_leaves.parts columns length count n ⦃ r => r.val.map (bytes ·.val) = (List.range n.val).map fun q =>
      leafL 0 [] (part (bytes columns.val) (length.val * q) length.val) (.parts count.val) ⦄ok := by
  unfold tree_leaves.parts
  ob part_digests_spec _ _ _ _ size => digests ⟨c0, hd⟩
  ob o_mul _ _ => bare hbare
  ob ending_spec _ _ _ => tail htail
  ob o_add _ _ => run hrun
  ob o_any _ => _ -
  rw [bne_val] at htail
  replace hbare : bare.val = count.val * 32 := hbare.trans (Nat.mul_comm ..)
  let x q := (List.range count.val).flatMap fun i => partHash
    (part (part (bytes columns.val) (length.val * q) length.val) (length.val / count.val * i) (length.val / count.val))
  have len q : (x q).length = bare.val := (runs_length fun _ _ => H_length _).trans (by rw [List.length_range, hbare])
  refine ospec_bind (appends (fun q => x q ++ bytes tail.val) fun q s => ?_) fun text ht => ?_
  · unfold tree_leaves.parts_loop.body
    for_next lt
    swap; oend; exact ⟨lt, rfl⟩
    rename_i j hj
    ob o_mul _ _ => a ha
    ob append_digests_spec _ _ _ _ => s1 h1
    ob TreeKit.o_extend _ _ => s2 h2
    oend
    refine ⟨lt, hj, rfl, ?_⟩
    rw [h2, bytes_append, h1, o_deref, o_deref, List.append_assoc, ha]
    congr 2
    exact List.flatMap_congr fun i m => by rw [hd _ lt _ (List.mem_range.1 m)]; rfl
  refine ospec_mono (runs_of (l := List.range n.val) (f := fun q => x q ++ bytes tail.val) (by simpa using ht) (fun q _ => ?_) (by omega))
    fun r hr => hr.trans (List.map_congr_left fun q m => ?_)
  · rw [List.length_append, len, hrun]; simp
  · simp only [leafL, part_length (x := bytes columns.val) ((run_le length.val (List.mem_range.1 m)).trans_eq (by rw [bytes_length, size]))]
    rw [htail, ← len q]; rfl

/-- The digests of the leaves that stand in the proof from pos on. -/
@[step] theorem leaves_spec (proof : Slice U8) (pos length : Usize) (rule) (places : Slice Usize) :
    tree_leaves.leaves proof pos length rule places ⦃ nodes pos' => let salt := (toRule rule).saltLength; let size := salt + length.val
    pos'.val = pos.val + size * places.val.length ∧ pos'.val ≤ proof.val.length ∧
    nodes.val.map (arr ·.val) = (nums places.val).zipIdx.map fun q => KL.File.leaf (blake true) (toRule rule) q.1
      (cut (arr proof.val) (pos.val + size * q.2) salt) (cut (arr proof.val) (pos.val + size * q.2 + salt) length.val) ⦄ok := by
  unfold tree_leaves.leaves
  ob salt_length_spec _ => salt hsalt
  ob o_add _ _ => size hsize
  ob o_mul _ _ => all hall
  ob o_add _ _ => pos' hpos
  ob o_srange' _ _ => columns ⟨-, fits, hc⟩
  dsimp only at fits hc
  replace hall : all.val = size.val * places.val.length := by simpa using hall
  rw [show pos'.val - pos.val = all.val by omega] at hc
  have len : columns.val.length = ((toRule rule).saltLength + length.val) * places.val.length := by
    rw [← hsalt, ← hsize, ← hall, hc]; simp; omega
  suffices h : ospec _ fun r : alloc.vec.Vec (Std.Array U8 32#usize) × Usize => r.2 = pos' ∧ r.1.val.map (bytes ·.val) = (List.range places.val.length).map fun q =>
      leafL ((nums places.val).getD q 0) (part (bytes columns.val) (size.val * q) salt.val) (part (bytes columns.val) (size.val * q + salt.val) length.val) (toRule rule) by
    refine ospec_mono h ?_
    rintro ⟨nodes, _⟩ ⟨rfl, hn⟩
    simp only [WP.uncurry'_pair, ← hsalt, ← hsize]
    refine ⟨by rw [← hall]; exact hpos, fits, map_arr (hn.trans (List.ext_getElem (by simp) fun q lt _ => ?_))⟩
    replace lt : q < places.val.length := by simpa using lt
    have := run_le size.val lt
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, L_leaf, L_cut, L_arr, hc, bytes_take, bytes_drop]
    rw [part_part (by omega), part_part (by omega)]; simp [lt, Nat.add_assoc]
  rw [hsize, hsalt]
  cases rule with
  | Salted tree padded => ob salted_spec _ _ _ _ _ len => r hr; oend; exact ⟨rfl, hr⟩
  | Whole =>
    ob many_spec _ _ _ _ _ _ => r hr
    oend
    exact ⟨rfl, by simp [hr, toRule, leafL, LeafRule.saltLength, Nat.mul_comm length.val]⟩
  | Parts count =>
    simp only [toRule, LeafRule.saltLength, Nat.zero_add] at len ⊢
    ob parts_spec _ _ _ _ (by simpa using len) => r hr
    oend
    exact ⟨rfl, hr⟩

end FV.TreeLeaves
