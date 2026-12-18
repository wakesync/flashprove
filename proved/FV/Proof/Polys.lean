-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- polys.rs computes FV.Op.Polys.eval. -/
import FV.Gen.Funs
import FV.Op.Polys
import FV.Proof.Scalar
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Polys
open Nests Op.Polys
variable {T S P C : Type} {I : scalar.Scalar T S P C} {m : C} {R : Base} (L : Lawful I m R)

theorem cell_spec (x : value.Args) (out t) : polys.cell I m x out t ⦃ c => L.val c = cell R x.vals (out.val.map L.val) t.val ⦄ok := by
  unfold polys.cell cell
  ob o_rem _ _ => a ha; rw [show t.val % 16384 = a.val by scalar_tac]; split
  · ob o_div _ _ => i hi
    exact ospec_mono (o_sidx _ _) fun c hc => by rw [if_pos (by scalar_tac), show t.val / 16384 = i.val by scalar_tac]; simp [hc]
  · ob Value.get_spec _ _ => v hv; ob L.entries _ => s hs; ob o_div _ _ => i hi
    exact ospec_mono (o_sidx _ _) fun c hc => by rw [if_neg (by scalar_tac), show t.val / 16384 = i.val by scalar_tac, ← hv, ← hs]; simp [hc]

theorem step_spec {zero one} (hz : L.val zero = 0) (ho : L.val one = 1) (x : value.Args) (out sum product t) {before : Usize} (fresh : before.val < 2 → L.val product = 1) :
    polys.step I m x out zero one sum product t before ⦃ r => (t.val < 2 → L.val r.1.2 = 1) ∧
      (r.2.val.map L.val, L.val r.1.1, L.val r.1.2) = step (cell R x.vals) (out.val.map L.val, L.val sum, L.val product) t.val ⦄ok := by
  unfold polys.step
  by_cases two : t ≥ 2#usize <;> simp only [two, ↓reduceIte]; swap; split_ifs with none; rotate_left 2
  · ob o_sub _ _ => u hu
    ob cell_spec L _ _ _ => c this; rw [o_deref] at this
    rw [show t.val = u.val + 2 by scalar_tac]; split
    · oend; exact ⟨by omega, by simp only [Op.Polys.step, fresh ‹_›, this, one_mul]⟩
    · ob L.times_plus _ _ _ => p hp; oend
      exact ⟨by omega, by simp only [Op.Polys.step, hp, hz, this, add_zero]⟩
  · ob L.plus _ _ => s hs
    oend; subst none; simp [Op.Polys.step, hs, ho]
  · ob o_push _ _ => r hr
    oend; simp [show t.val = 1 by scalar_tac, Op.Polys.step, hr, hz, ho]

theorem polys_spec (x : value.Args) (w : Slice Usize) : polys.polys I m x w ⦃ r => let l := (after R x.vals (w.val.map (·.val))).1
    r.val.map L.val = (List.range l.length).map (l.getD · 0) ⦄ok := by
  refine ospec_mono (P := fun r => r.val.map L.val = (after R x.vals (w.val.map (·.val))).1) ?_ fun r h =>
    h.trans (List.ext_getElem (by simp) fun i hi _ => by simp [hi])
  unfold polys.polys polys.polys_loop
  ob L.of _ => zero hz
  ob L.of _ => one ho
  ob o_any _ => _ -
  replace hz : L.val zero = 0 := hz.trans (Base.ofWord_zero _)
  replace ho : L.val one = 1 := ho.trans (Base.ofWord_one _)
  refine for_inv (fun k s => (s.2.2.val < 2 → L.val s.2.1.2 = 1) ∧ (s.1.val.map L.val, L.val s.2.1.1, L.val s.2.1.2) = after R x.vals ((w.val.take k).map (·.val))) (by simp [after, hz, ho, alloc.vec.Vec.with_capacity]) ?_
  rintro k ⟨out, ⟨sum, product⟩, before⟩ - le ⟨fresh, same⟩
  unfold polys.polys_loop.body; for_next hk
  · ob o_sidx _ _ => t ht
    ob step_spec L hz ho _ _ _ _ _ fresh => ⟨⟨s, p⟩, r⟩ ⟨fresh, next⟩
    oend
    refine ⟨hk, ‹_›, rfl, fresh, next.trans ?_⟩
    rw [show (out.val.map L.val, L.val sum, L.val product) = _ from same, List.take_add_one, ht]
    simp only [after, Option.toList_some, List.map_append, List.foldl_append]; rfl
  · oend
    rw [List.take_of_length_le (by scalar_tac)] at same
    exact congrArg Prod.fst same
end FV.Polys
