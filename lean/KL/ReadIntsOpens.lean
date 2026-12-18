-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadIntsOpens.lean: a class's weights, with the family ints on, open to a member of the spec. -/
import KL.SeatIntsRun
import KL.BudgetRead
import KL.CcViewInts
import KL.CardsSaysMenu
namespace KL.Eval.Transformer
open KL.Menu (Depth)
attribute [-instance] KL.Menu.Depth.plain Spec.Reach.short
attribute [local instance] Depth.reach
attribute [local irreducible] KL.Menu.Mask.live
variable {spec : Dsl.Spec} {P : Depth} {D : Llama.Dial} {B q w}
local notation "M" => Ends.Model.at (Menu.lined D Ends.oneSlot) B q
def _root_.KL.Dsl.Spec.openedInts (_ : Dsl.Spec) (P : Depth) (w : Spec.Tensors) : Network scheme := @readInts w P Dsl.Spec.dial
open KL.Menu in
theorem seen_of (h : spec.framed = .ok (.menu P (dialOf true))) (s : fulfilled (dialOf true)) {B q} (F : (Ends.Model.at (lined (dialOf true) Ends.oneSlot) B q).Format w) (has : Depth.ints) (up : w 0 "mask/ints/family" [0] = 1) :
    Chosen (nearby (dialOf true)) w (Menu.ints (dialOf true)) ∧ Seen (Ends.Model.at (lined (dialOf true) Ends.oneSlot) B q) w ((intsParts (dialOf true)).seen w) ∧ Spanned := by
  obtain ⟨c, -, tame⟩ := near_suited s; have y := framed_parted h; have k := of_decide_eq_true c; have p := (k.2.2.2.2.2.2.2.1 y).1
  have f := near_format s (format_is ▸ F.1.1); obtain ⟨G, C⟩ := chosen k.2.1 f.1; have m : Menu.ints (dialOf true) ∈ nearby (dialOf true) := mem_nearby.2 (.inl ⟨y, .inl ⟨has, rfl⟩⟩)
  obtain rfl : Menu.ints (dialOf true) = G := (C.others _ m).resolve_right fun z => one_ne_zero (up.symm.trans z)
  have span : Spanned := by obtain ⟨⟨-, a, -⟩, ⟨b, -⟩, -⟩ := framed_sizes h; rw [Spanned, a, b, Dsl.Spec.far, decide_eq_true_eq]
  refine ⟨C, ⟨⟨k.2.2.2.1, tame⟩, tidy_seen p (C.tidy _ m), f.2 _ m, deep_seen p C.deep, width_seen p, Says.Menu.some_layer C f.1, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun t lt => ⟨by have := (F.2 t lt).1.1 rfl; omega, fun x hx => ?_⟩, fun t lt x hx T => ?_, suits_of c, by simp [span.long]⟩, span⟩
  · have : -(Menu.most : ℤ) ≤ _ ∧ _ ≤ (2 ^ 22 + 127 * 257 : ℤ) := (F.2 _ lt).2.1 x hx
    rw [abs_le]; unfold Menu.most at *; omega
  have small := ints_tabled c y (C.tidy _ m) (f.2 _ m); obtain ⟨W, -, rfl, H⟩ := f.1
  have := turning_is (h := "") (l := [x]) ((positions_parts (fixed_of y) (H.of_all (.tail _ (List.mem_append_right _ (.head _))))).1 has) (by simp [Llama.cA]) (by simp; omega) fun t m => small t m x hx
  have pl k (h : Allow.DenseEq.spots.lookup k = none ∧ k ≠ "mask/dense*") : (intsParts (dialOf true)).seen W.weights 0 k = W.weights 0 k := Allow.DenseEq.plain _ _ 0 k h
  simp only [sharedOf, angles_eq]; rw [pl _ (by decide), pl _ (by decide), pl _ (by decide), pl _ (by decide), pl _ (by decide)]
  simp only [String.reduceAppend, List.cons_append, List.nil_append] at this
  rcases this with ⟨z, o⟩ | ⟨-, z, o⟩; exacts [by rw [if_pos z, o t lt], by rw [if_neg fun e => by simp only [Prod.mk_eq_zero] at e; rw [e.1, e.2] at z; norm_num at z, o t lt]]
open KL.Menu KL.Reach in
theorem ints_on {N} (on : (Says.Menu.held (dialOf true) N w).2 matches .ints _ | .chunks _) : Depth.ints ∧ w 0 "mask/ints/family" [0] = 1 := by
  by_cases f : Depth.far
  · rw [show Says.Menu.held (dialOf true) N w = Says.Menu.heldFar cells N w by rw [Says.Menu.held, if_pos f]; rfl, Says.Menu.heldFar] at on; split_ifs at on with k; exact k
  rw [Says.Menu.held_near (Bool.eq_false_iff.2 f), Says.Menu.heldNear] at on; split_ifs at on with k; exact k
/-- **The weights open to a member**, which runs as the program in them. -/
theorem opens_ints (h : spec.framed = .ok (.menu P D)) (s : Menu.fulfilled D) (F : (M).Format w) (on : (Says.Menu.held D M w).2 matches .ints _ | .chunks _) {rows} (few : rows ≤ spec.context) :
    Opens spec (.transformer (spec.openedInts P w)) (Says.Menu.meaning (Says.Menu.held D M w).1 (Says.Menu.held D M w).2) rows := by
  obtain rfl : D = dialOf true := by obtain ⟨_, _, _, e, -⟩ := Dsl.Spec.framed_ok h; injection e
  obtain ⟨has, up⟩ := ints_on on; obtain ⟨C, S, span⟩ := seen_of h s F has up; obtain ⟨⟨-, c, d⟩, -⟩ := framed_sizes h; have y := framed_parted h
  have fm : (Menu.body (Menu.families (dialOf true))).Format w := Menu.format_is ▸ F.1.1
  let N := readInts w (dialOf true); have len : N.layers.length = Menu.depth w := by simp [N, readInts, readAs, listed]
  obtain ⟨held, H, m, name, keys, is⟩ := Menu.Views.Ints.hosted s y fm has up span
  obtain ⟨⟨family, u, inst⟩, ends⟩ := framed (N := N) h F m name keys is (fun _ => rfl) (.tail _ (.tail _ (.tail _ (.head _)))) ⟨rfl, rfl, len.trans_le C.deep.1⟩
  refine ⟨⟨family, u, inst, (Require.meets_iff_of_budgets (Menu.framed_budgets h).1 u).1 (affords h s F.1 u has up), readInts_inBounds (Menu.near_suited s).1 y span (c ▸ Int.even_of (let ⟨_, _, _, _, k, _⟩ := Dsl.Spec.framed_ok h; (Dsl.Spec.hosted_ok k).1.2)) has ⟨Menu.near_format s fm, F.2⟩ C fun f => (Menu.further_of s f fm).1.1 has⟩, ?_, ends⟩
  show Same (N.run spec.depth) _ rows; rw [← d]; rw [← c] at few
  by_cases far : Depth.far
  · obtain ⟨x, e, k, same⟩ := Menu.reached.cells (Menu.fulfilled.far s far).1; cases e; let _ := Reach.dealOf Menu.farthest
    obtain ⟨-, ⟨fair, -⟩, -⟩ := of_decide_eq_true k
    have h' : (Menu.body (Reach.families cells)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (same ▸ fm)
    have long : Depth.context ≤ 2 ^ 17 := by obtain ⟨_, _, _, -, ok, -⟩ := Dsl.Spec.framed_ok h; have := (Dsl.Spec.hosted_ok ok).1.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    rw [show Says.Menu.held (dialOf true) _ w = Says.Menu.heldFar cells _ w by rw [Says.Menu.held, if_pos far]; rfl, Says.Menu.heldFar, if_pos ⟨has, by exact up⟩]
    have g : (Reach.Int.family cells).Format ((Reach.intsParts cells).seen w) := h'.2 _ ((Reach.mem_families _).2 (.inl ⟨has, rfl⟩))
    rw [Menu.ints_seen_far] at g ⊢; exact S.far far (span.1 far) fair g (few.trans long)
  have short : Depth.context ≤ 8192 := not_lt.1 fun k => far (span.2 k)
  rw [Says.Menu.held_near (Bool.eq_false_iff.2 far), Says.Menu.heldNear, if_pos ⟨has, by exact up⟩, Says.Menu.view, if_pos y]
  exact S.near short (few.trans (by have := span.long; rcases Spec.Reach.is with p | p <;> simp_all))
end KL.Eval.Transformer
