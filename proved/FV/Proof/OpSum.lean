-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_sum.rs computes FV.Op.Sum.eval. -/
import FV.Gen.Funs
import FV.Proof.NestSums
import FV.Proof.Polys
open Aeneas Aeneas.Std Result Tie fv
namespace FV.OpSum
open Nests
open Op.Sum (through readAt readLoop readNest readNests added)
open Field (nats)
variable {T S P C : Type} {I : scalar.Scalar T S P C} {m : C} {R : Base} (L : Lawful I m R)

theorem nats_eq (w : List Usize) (i) : (w.map (·.val)).getD i 0 = nats w i := by simp [nats]

theorem constants_spec (w : Slice Usize) : op_sum.constants I m w ⦃ r =>
    r.val.map L.val = (List.range (w.val.length / 2)).map fun i => R.ofWord (nats w.val (2 * i) + 2 ^ 64 * nats w.val (2 * i + 1)) ⦄ok := by
  unfold op_sum.constants op_sum.constants_loop
  ob (o_div _ _) => n ⟨-, hn⟩
  refine for_inv (fun k s => s.val.map L.val = (List.range k).map fun i => R.ofWord (nats w.val (2 * i) + 2 ^ 64 * nats w.val (2 * i + 1))) rfl ?_
  rintro i s - le hs
  unfold op_sum.constants_loop.body; for_next hi
  · simp only [lift, bind_tc_ok]
    ob (o_mul _ _) => _ e₁; ob (word_spec _ _) => a ha; ob (o_add _ _) => _ e₂; ob (word_spec _ _) => b hb
    ob (Field.join_spec _ _) => _ e₃; ob (L.of _) => t ht; ob (o_push _ _) => r hr; oend
    have wide (a : Usize) : (UScalar.cast .U64 a).val = a.val := (UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt (Field.ltSize a))
    rw [e₃, wide, wide, ha, hb, e₂, e₁] at ht
    exact ⟨hi, ‹_›, rfl, by rw [hr, List.range_succ, List.map_append, List.map_append, hs, List.map_singleton, ht]; rfl⟩
  · oend; rwa [show w.val.length / 2 = i.val by scalar_tac]

variable (W : Usize) (x : nest_sums.Factors T)

theorem deep_spec (out first w k loops inner) : op_sum.deep W I m out x first w k loops inner ⦃ r =>
    L.Added out.val r.val fun i => through (L.term W x i) ((List.range loops.val).map (readLoop (nats w.val) W.val k.val)) (first.abs W) ⦄ok := by
  unfold op_sum.deep
  ob (o_sub _ _) => _ e₁; ob (o_sub _ _) => outer e₂
  refine ospec_bind (P := fun list => inner ≠ 0#usize → ∀ f : Op.Sum.At → R.K,
    listSum W f list.val = through f ((List.range' (outer.val + 2) inner.val).map (readLoop (nats w.val) W.val k.val)) 0) ?_ fun list listed => ?_
  · split
    · oend; exact absurd ‹_›
    · ob (o_add _ _) => _ e; exact ospec_mono (listed_spec W R.K _ _ _ _ _) fun _ h _ f => by rw [h, e, origin_abs]; rfl
  ob (o_assert _) => _ empty; ob (check_summed_spec _) => _ summed; ob (listed_spec W R.K _ _ _ _ _) => firsts hf
  ob (read_loop_spec _ _ _ _) => row hrow; ob (o_add _ _) => _ e₃; ob (read_loop_spec _ _ _ _) => col hcol
  refine ospec_mono (blocks_spec L x summed _ _ _ _) fun r h => h.congr fun i => ?_
  replace empty : inner = 0#usize ↔ list.val = [] := by rw [empty]; simp [UScalar.eq_equiv]
  have last : L.terms W x (list.deref.val ≠ []) list.deref.val i = through (L.term W x i) ((List.range' (outer.val + 2) inner.val).map (readLoop (nats w.val) W.val k.val)) := by
    funext p; simp only [Lawful.terms, o_deref]
    split_ifs with c
    · rw [listed (mt empty.1 c), Op.Sum.through_shift, add_zero]
    · rw [empty.2 (not_not.1 c)]; rfl
  have order : List.range loops.val = List.range' 0 outer.val ++ ([outer.val, outer.val + 1] ++ List.range' (outer.val + 2) inner.val) := by
    rw [show loops.val = outer.val + (inner.val + 2) by scalar_tac, List.range_eq_range', ← List.range'_append_1, zero_add]; rfl
  rw [last, o_deref, hf, hrow, hcol, e₃, order, List.map_append, Op.Sum.through_append]; rfl

theorem nest_of_spec (out head w start) : op_sum.nest_of W I m out x head w start ⦃ next r =>
    next.val = start.val + W.val + (W.val + 1) * (head.val / 4 % 64) ∧ L.Added out.val r.val fun i =>
      through (L.term W x i) ((List.range (head.val / 4 % 64)).map (readLoop (nats w.val) W.val (start.val + W.val))) (readAt (nats w.val) W.val start.val) ⦄ok := by
  unfold op_sum.nest_of
  ob (read_at_spec _ _ _) => first hfirst; ob (o_add _ _) => k hk; ob (o_div _ _) => _ ⟨-, e⟩; ob (o_rem _ _) => loops ⟨-, hl⟩
  replace hl : loops.val = head.val / 4 % 64 := by rw [hl, e]; rfl
  rw [← hl, ← hk, ← hfirst]; clear hl e hk hfirst
  refine ospec_bind (P := fun r => L.Added out.val r.val fun i => through (L.term W x i) ((List.range loops.val).map (readLoop (nats w.val) W.val k.val)) (first.abs W)) ?_ fun r hr => ?_
  swap
  · ob (o_add _ _) => _ e₁; ob (o_mul _ _) => _ e₂; ob (o_add _ _) => _ e₃; oend
    exact ⟨by rw [e₃, e₂, e₁]; rfl, hr⟩
  split <;> rename_i none
  · subst none; exact one_spec L W x out first
  split <;> rename_i few
  swap
  · ob (o_div _ _) => _ -; exact deep_spec L W x _ _ _ _ _ _
  refine ospec_bind (P := fun row => row.abs W = if loops.val = 1 then (1, 0) else readLoop (nats w.val) W.val k.val 0) ?_ fun row hrow => ?_
  · split <;> rename_i c
    · oend; simp [c, nest_loops.Loop.abs, origin_abs]
    · rw [if_neg (by scalar_tac)]; exact read_loop_spec _ _ _ _
  ob (o_sub _ _) => _ ⟨-, e⟩; ob (read_loop_spec _ _ _ _) => col hcol
  refine ospec_mono (block_spec L x (by simp) _ _ _ _) fun r h => h.congr fun i => ?_
  obtain c | c : loops.val = 1 ∨ loops.val = 2 := by clear * - none few; scalar_tac
  all_goals simp [hrow, hcol, e, c, through, Lawful.terms, List.range_succ]

theorem nest_spec (out) (x : value.Args) (w k j) : op_sum.nest I m out x w k j ⦃ next r => let q := readNest (nats w.val) k.val
    next.1.val = q.2 ∧ next.2.val = j.val + (q.1.width - 1) ∧ L.Added out.val r.val (q.1.val R (x.vals.drop j.val)) ⦄ok := by
  have table (v) : I.entries m v ⦃ s => L.tab s.val = v.abs.tab R ⦄ok := L.entries v
  unfold op_sum.nest
  ob (word_spec _ _) => head hh; ob (Value.get_spec _ _) => v hv; ob (table _) => a ha; ob (o_rem _ _) => kind ⟨-, hk⟩; ob (o_assert _) => _ known
  replace hk : head.val % 4 = kind.val := hk.symm
  split <;> rename_i one
  · ob (o_add _ _) => _ e₁; ob (Value.get_spec _ _) => u hu; ob (table _) => b hb; ob (o_add _ _) => _ e₂
    ob (nest_of_spec L _ _ _ _ _ _) => ⟨n, r⟩ ⟨hn, hr⟩; ob (o_add _ _) => _ e₃; oend
    refine ⟨?_, ?_, hr.congr fun i => ?_⟩ <;> simp [readNest, ← hh, hk, one, hn, e₂, e₃, Op.Sum.Nest.val]
    congr 1; funext p; simp [Lawful.term, Op.Sum.term, ha, hb, hv, hu, e₁]
  split <;> rename_i zero
  · ob (o_add _ _) => _ e₂; ob (nest_of_spec L _ _ _ _ _ _) => ⟨n, r⟩ ⟨hn, hr⟩; ob (o_add _ _) => _ e₃; oend
    refine ⟨?_, ?_, hr.congr fun i => ?_⟩ <;> simp [readNest, ← hh, hk, zero, hn, e₂, e₃, Op.Sum.Nest.val]
    congr 1; funext p; simp [Lawful.term, Op.Sum.term, ha, hv]
  · have two : kind = 2#usize := by simpa [one, zero] using known
    simp only [lift, bind_tc_ok]
    ob (o_add _ _) => _ e₁; ob (Value.get_spec _ _) => u hu; ob (table _) => b hb
    ob (o_add _ _) => _ e₄; ob (Value.get_spec _ _) => t ht; ob (Value.bytes_spec _) => g hg
    ob (o_add _ _) => _ e₅; ob (word_spec _ _) => _ hstep; ob (o_add _ _) => _ e₆; ob (word_spec _ _) => _ hmask
    ob (o_add _ _) => _ e₂; ob (nest_of_spec L _ _ _ _ _ _) => ⟨n, r⟩ ⟨hn, hr⟩; ob (o_add _ _) => _ e₃; oend
    refine ⟨?_, ?_, hr.congr fun i => ?_⟩ <;> simp [readNest, ← hh, hk, two, hn, e₂, e₃, Op.Sum.Nest.val]
    congr 1; funext p; simp [Lawful.term, Op.Sum.term, ha, hb, hv, hu, ht, Value.byte_eq hg, UScalar.cast_val_eq, hstep, hmask, e₁, e₄, e₅, e₆]

theorem add_nests_spec (out) (x : value.Args) (w count) : op_sum.add_nests I m out x w count ⦃ r =>
    L.Added out.val r.val (added R (readNests (nats w.val) count.val 2) x.vals) ⦄ok := by
  unfold op_sum.add_nests op_sum.add_nests_loop
  refine for_inv (fun i s => L.Added out.val s.1.val fun k => added R (readNests (nats w.val) count.val 2) x.vals k -
    added R (readNests (nats w.val) (count.val - i) s.2.1.val) (x.vals.drop s.2.2.val) k) (L.nothing _ fun _ => sub_self _) ?_
  rintro i ⟨s, k, j⟩ - - hs
  unfold op_sum.add_nests_loop.body; for_next hi
  · ob (nest_spec L s x w k j) => ⟨next, r⟩ ⟨hk, hj, hr⟩; oend
    refine ⟨hi, ‹_›, rfl, hs.trans hr fun n => ?_⟩
    rw [show count.val - i.val = count.val - (i.val + 1) + 1 by omega]
    simp only [readNests, added, hk, hj, List.drop_drop]; ring
  · oend; exact hs.congr fun n => by simp [Nat.sub_eq_zero_of_le hi, readNests, added]

theorem nests_spec (x : value.Args) (w : Slice Usize) : op_sum.nests I m x w ⦃ r =>
    r.val.map L.val = (List.range (nats w.val 0)).map (added R (Op.Sum.nestsOf (w.val.map (·.val))) x.vals) ⦄ok := by
  unfold op_sum.nests
  ob (L.of _) => zero hz; ob (word_spec _ _) => size hs; ob (oo (alloc.vec.from_elem_spec _ _ _ (L.clone _))) => out ⟨ho, -⟩
  replace hz : L.val zero = 0 := hz.trans (Base.ofWord_zero _)
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  ob (word_spec _ _) => count hc; ob (add_nests_spec L _ _ _ _) => r ⟨length, entry⟩; oend
  have same : Op.Sum.nestsOf (w.val.map (·.val)) = readNests (nats w.val) count.val 2 := by
    simp only [Op.Sum.nestsOf, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, hc]; rfl
  replace ho : out.slice.val = _ := ho
  show r.val.map L.val = _
  replace length : r.val.length = nats w.val 0 := by simpa [ho, hs] using length
  refine List.ext_getElem (by simpa using length) fun i h _ => ?_
  have hi : i < r.val.length := by simpa using h
  simpa [Lawful.tab, ho, hz, same, hi, hs, length ▸ hi] using entry i

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_sum.run code x w ⦃ v => v.abs = Op.Sum.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_sum.run
  ob (o_assert _) => _ known
  have sum (R) := show Op.Sum.sum R x.vals (w.val.map (·.val)) = .table R (nats w.val 0) _ by rw [Op.Sum.sum, nats_eq]
  have constants (R) : Op.Sum.constants R (w.val.map (·.val)) = .table R (w.val.length / 2) fun i => R.ofWord (nats w.val (2 * i) + 2 ^ 64 * nats w.val (2 * i + 1)) := by
    simp only [Op.Sum.constants, nats_eq, List.length_map]
  split_ifs with three two four five one
  · subst three; ob (nests_spec binary _ _) => v h; oend; exact (congrArg Val.binary h).trans (sum .E).symm
  · subst two; ob (nests_spec prime _ _) => v h; oend; exact (congrArg Val.prime h).trans (sum .F).symm
  · subst four; ob (Polys.polys_spec prime _ _) => v h; oend; exact congrArg Val.prime h
  · subst five; ob (Polys.polys_spec binary _ _) => v h; oend; exact congrArg Val.binary h
  · subst one; ob (constants_spec binary _) => v h; oend; exact (congrArg Val.binary h).trans (constants .E).symm
  · obtain rfl : code = 0#usize := by simpa [three, two, four, five, one] using known
    ob (constants_spec prime _) => v h; oend; exact (congrArg Val.prime h).trans (constants .F).symm
end FV.OpSum
