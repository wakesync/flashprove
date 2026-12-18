-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- par.rs. -/
import FV.Gen.Funs
import FV.Ok
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Par
variable {T C α : Type} {f : C} {I : core.ops.function.Fn C Usize T} {n : Usize}

theorem map_spec (P : ℕ → T → Prop) (hf : ∀ i : Usize, i.val < n.val → I.call f i ⦃ P i.val ⦄ok) :
    par.map I n f ⦃ r => List.Forall₂ P (List.range n.val) r.val ⦄ok := by
  refine for_inv (fun k s => List.Forall₂ P (List.range k) s.val) .nil ?_
  rintro i s - le h
  unfold par.map_loop.body; for_next hi
  · ob hf i hi => y hy; ob o_push _ _ => r hr; oend
    exact ⟨hi, ‹_›, rfl, by rw [hr, List.range_succ]; exact List.rel_append h (.cons hy .nil)⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

/-- As CoinLists.listed_spec. -/
theorem map_eq (φ : T → α) (g : ℕ → α) (hf : ∀ i : Usize, i.val < n.val → I.call f i ⦃ r => φ r = g i.val ⦄ok) :
    par.map I n f ⦃ r => r.val.map φ = (List.range n.val).map g ⦄ok :=
  ospec_mono (map_spec (fun i r => φ r = g i) hf) fun _ h => by
    rw [eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact h.imp fun _ _ => .symm

/-- For parts that only test. -/
theorem map_all {l : Slice α} (P : α → Prop) (hf : ∀ i : Usize, I.call f i ⦃ _ => ∀ x ∈ l.val[i.val]?, P x ⦄ok) : par.map I l.len f ⦃ _ => ∀ x ∈ l.val, P x ⦄ok :=
  ospec_mono (map_eq (fun _ => True) (fun i => ∀ x ∈ l.val[i]?, P x) fun i _ => ospec_mono (hf i) fun _ h => (eq_true h).symm) fun _ h x hx => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, -, yes⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (List.mem_range.2 (by simpa using lt : i < l.len.val)))
    exact yes.mp trivial _ (List.getElem?_eq_getElem lt)
end FV.Par
