-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcLeverOk.lean: the rules of tokens and pin show their meanings. -/
import KL.CcLever
namespace KL.Menu.Levers
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
open Finset Spec Narrow Nemotron
variable {W : World} {w : Tensors} [Depth]
omit [Depth] in
theorem along_val {D k name v f e} (b : Spec.Based D W) (m : vector k name v f ∈ D) (he : Ok e) : (along (vector k name v f) v).val W e = if f (e v) then 1 else 0 := by
  rw [along, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one]; exact b.data _ m [e v] (.cons (he v) .nil)
theorem tokens_sound : tokens.Sound := fun k _ s gate W b h g v hv => by
  simp only [tokens] at h b ⊢; generalize (s.headD 0).toNat = n at *
  have he := (ok_zero.update (v := high) (i := v / 512) (by simp [Menu.tokens] at hv ⊢; omega)).update (v := low) (i := v % 512) (by simp; omega)
  have z := (h _ he).zero _ (.head _)
  simp only [Ex.val_mul, Ex.val_sub, g, one_mul, past, edge, rest, along_val b (.head _) he, along_val b (.tail _ (.head _)) he, along_val b (.tail _ (.tail _ (.head _))) he, Ex.val_leaf, vals_cons, vals_nil, val_two, Function.update_self,
    update_other (show high.name ≠ low.name by simp), low_top, Nat.div_add_mod, decide_eq_true_eq] at z
  refine eq_of_small (by convert z using 1; simp only [World.weights]; split_ifs <;> omega) (b.small ..) (by split_ifs <;> simp)
omit [Depth] in
theorem times_val {l a e} (h : ∀ c ∈ l, Ex.val W c e = 1) : (Narrow.times l a).val W e = a.val W e := by
  induction l with | nil => rfl | cons c l ih => rw [Narrow.times, List.foldr_cons, Ex.val_mul, h c (.head _), one_mul]; exact ih fun x m => h x (.tail _ m)
theorem Spot.pinned {S : Spot} {s k gate} (b : Based (S.data s k) W) (h : (S.rules s k gate).Hold W) (g : ∀ e, gate.val W e = 1) : S.Pinned s W.weights := by
  refine ⟨fun no q m => ?_, fun q m e he up small => ?_⟩
  · have := (h 0 ok_zero).zero _ (List.mem_append_left _ (by rw [if_neg no]; exact List.mem_map_of_mem m)); rwa [Ex.val_mul, g, one_mul, Ex.val_sub] at this
  have z := (h e he).zero _ (List.mem_append_right _ (List.mem_map_of_mem m))
  rw [times_val fun c u => (show c.val W e = c.val (ofWeights W.weights) e by obtain u | u := List.mem_append.1 u <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 u <;> rfl).trans (up c u), Ex.val_mul, g, one_mul, Ex.val_sub] at z
  unfold Spot.due; split <;> rename_i c
  · rw [if_pos c] at z; exact eq_of_small z (b.small ..) (small c)
  rw [if_neg c, Ex.val_leaf, Ex.val_leaf, vals_each] at z
  have d := b.data (_, _, _) (by rw [Spot.data, if_neg c]; exact List.mem_map_of_mem (List.mem_range.2 (List.mem_zipIdx' m).1)) (S.vars.map e) (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v _ => he v)))
  have x := b.small ⟨.weight, S.layer, q.1⟩ (vals e S.ixs); have y := b.small (Spot.name k q.2) (S.vars.map e)
  refine .trans (sub_eq_zero.1 (zero_of_small z ((abs_sub _ _).trans_lt (by unfold World.weights; omega)))) d
theorem pin_sound {K} : (pin K).Sound := fun k p s gate W b h g S a => by
  simp only [pin, Option.mem_def.1 a, Option.elim] at b h; exact S.pinned b h g
/-- **Each lever's rules show its meaning.** -/
theorem sound {D} : ∀ L ∈ levers D, L.Sound := List.forall_mem_cons.2 ⟨tokens_sound, List.forall_mem_singleton.2 pin_sound⟩
end KL.Menu.Levers
