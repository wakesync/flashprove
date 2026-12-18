-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberWithinKit.lean: the blocks and fields of a text that admit a network's. -/
import KL.NarrowMember
namespace KL.Narrow
open Dsl (Value Model)
open Eval (Admits ItemsAdmit FieldsAdmit AdmitsLayers IsConstant)
variable {σ τ : String → Value}
theorem among_ok {low high step n : ℕ} : ∀ {s : Value}, among low high step s → Admits σ s (.int n) → low ≤ n ∧ n ≤ high ∧ step ∣ n
  | .int _, c, a => by rw [Admits] at a; obtain rfl := int_of_isAll a; simpa [among] using c
  | .upTo .., c, a => by
    rw [Admits] at a; obtain ⟨m, a, r⟩ := a; obtain rfl := Int.natCast_inj.1 (int_of_isAll a); have c := of_decide_eq_true c; exact ⟨c.1.trans r.1, r.2.1.trans c.2.1, c.2.2.trans r.2.2⟩
  | .size .., c, a => by
    rw [Admits] at a; obtain ⟨m, -, a, r⟩ := a; obtain rfl := Int.natCast_inj.1 (int_of_isAll a); have c := of_decide_eq_true c; exact ⟨c.1.trans r.1, r.2.1.trans c.2.1, c.2.2.trans r.2.2⟩
  | .once _ x, c, a => by rw [Admits] at a; exact among_ok (s := x) c a.2
  | .choice .., c, a => by rw [Admits] at a; have c := of_decide_eq_true c; exact a.elim (among_ok c.1) (among_ok c.2)
theorem of_alt {a t} (h : Admits σ a t) : ∀ {s : Value}, a ∈ s.alternatives → Admits σ s t
  | .choice .., m => by rw [Admits]; exact (List.mem_append.1 m).imp (of_alt h) (of_alt h)
  | .atom _, m | .node .., m | .list _, m | .byLayer _, m | .size .., m | .upTo .., m | .secret, m | .once .., m | .automaton .., m | .times .., m => List.mem_singleton.1 m ▸ h
theorem of_items {l ts} (h : List.Forall₂ (Admits σ) l ts) : Admits σ (.list l) (.list ts) := by
  rw [Admits]; refine ⟨_, rfl, ?_⟩; induction h with | nil => rw [ItemsAdmit] | cons a _ ih => rw [ItemsAdmit]; exact ⟨_, _, rfl, a, ih⟩
/-- The blocks that are taken; they may admit others in their places. -/
theorem blocks_admit {p s ts} (c : layered p s) (h : Admits σ s (.list ts)) : ∃ bs, (∀ b ∈ bs, b ∈ blocksOf s ∧ (∃ n l, b = .node n l) ∧ p b) ∧ List.Forall₂ (Admits σ) bs ts ∧
    (∃ l, .list l ∈ s.alternatives ∧ l.length = ts.length) ∧ ∀ τ us, List.Forall₂ (Admits τ) bs us → Admits τ s (.list us) := by
  obtain ⟨c, k⟩ := of_decide_eq_true c; replace h := alt_admits h; obtain ⟨a, m, h⟩ := h
  obtain ⟨l, rfl⟩ : ∃ l, a = .list l := by have := List.all_eq_true.1 c a m; cases a <;> first | exact ⟨_, rfl⟩ | contradiction
  rw [Admits] at h; obtain ⟨_, ⟨⟩, h⟩ := h; replace h := items_admit h
  obtain ⟨bs, x, y⟩ : ∃ bs, List.Forall₂ (fun b (z : Value) => b ∈ z.alternatives) bs l ∧ List.Forall₂ (Admits σ) bs ts := by
    clear m; induction h with | nil => exact ⟨[], .nil, .nil⟩ | cons a _ ih => obtain ⟨b, u, v⟩ := alt_admits a; obtain ⟨bs, x, y⟩ := ih; exact ⟨b :: bs, .cons u x, .cons v y⟩
  refine ⟨bs, fun b u => ?_, y, ⟨l, m, h.length_eq⟩, fun τ us z => of_alt (of_items ?_) m⟩
  · obtain ⟨z, v, w⟩ := forall₂_left x b u; have o : b ∈ blocksOf s := List.mem_flatMap.2 ⟨_, m, List.mem_flatMap.2 ⟨z, v, w⟩⟩
    have := of_decide_eq_true (List.all_eq_true.1 k b o); refine ⟨o, ?_, this.2⟩; have := this.1; cases b <;> first | exact ⟨_, _, rfl⟩ | contradiction
  clear m y h; induction x generalizing us with | nil => cases z; exact .nil | cons a _ ih => cases z with | cons u v => exact .cons (of_alt u a) (ih _ v)
theorem node_admits {n l n' ts} (h : Admits σ (.node n l) (.node n' ts)) : n = n' ∧ l.map (·.1) = ts.map (·.1) ∧ ∀ k, Admits σ ((Value.node n l).field k) ((Value.node n' ts).field k) := by
  rw [Admits] at h; obtain ⟨_, ⟨⟩, h⟩ := h; refine ⟨rfl, ?_⟩; replace h := fields_admit h; simp only [Value.field]
  induction h with
  | nil => exact ⟨rfl, fun _ => by simp [Admits]⟩
  | @cons a b _ _ x _ ih => obtain ⟨a, _⟩ := a; obtain ⟨_, _⟩ := b; obtain ⟨rfl, x⟩ := x; exact ⟨congrArg (a :: ·) ih.1, fun k => by simp only [List.lookup_cons]; split; exacts [x, ih.2 k]⟩
theorem of_fields {n l ts} (one : (ts.map (·.1)).Nodup) (e : l.map (·.1) = ts.map (·.1)) (h : ∀ k ∈ ts.map (·.1), Admits σ ((Value.node n l).field k) ((Value.node n ts).field k)) : Admits σ (.node n l) (.node n ts) := by
  rw [Admits]; refine ⟨_, rfl, ?_⟩; simp only [Value.field] at h
  induction l generalizing ts with
  | nil => cases ts; exacts [by rw [FieldsAdmit], nomatch e]
  | cons a l ih =>
    obtain _ | ⟨⟨k, t⟩, ts⟩ := ts; · cases e
    obtain ⟨j, s⟩ := a; obtain rfl : j = k := (List.cons.inj e).1; rw [FieldsAdmit]; have one := List.nodup_cons.1 one
    refine ⟨_, _, rfl, by simpa using h _ (.head _), ih one.2 (List.cons.inj e).2 fun x m => ?_⟩
    simpa only [List.lookup_cons, beq_false_of_ne fun z : x = j => one.1 (by subst z; exact m)] using h x (.tail _ m)
theorem vars_sub {l l'} (h : l ⊆ l') : vars l ⊆ vars l' := List.filterMap_subset _ h
mutual
theorem admits_congr : ∀ (s : Value) {t}, (∀ x ∈ vars s.parts, τ x = σ x) → Admits σ s t → Admits τ s t
  | .atom a, _, _, h => by cases a <;> simpa only [Admits] using h
  | .node _ l, _, e, h => by rw [Admits] at h ⊢; exact h.imp fun _ => .imp_right (fields_congr l e)
  | .list l, _, e, h => by rw [Admits] at h ⊢; exact h.imp fun _ => .imp_right (items_congr l e)
  | .choice a b, _, e, h => by
    rw [Admits] at h ⊢; exact h.imp (admits_congr a fun x m => e x (vars_sub (List.subset_append_left ..) m)) (admits_congr b fun x m => e x (vars_sub (List.subset_append_right ..) m))
  | .once _ a, _, e, h => by rw [Admits] at h ⊢; exact ⟨e _ (.head _) ▸ h.1, admits_congr a (fun x m => e x (.tail _ m)) h.2⟩
  | .size .., _, e, h => by rw [Admits] at h ⊢; rwa [e _ (.head _)]
  | .byLayer _, _, _, h | .upTo .., _, _, h | .secret, _, _, h | .automaton .., _, _, h | .times .., _, _, h => by simpa only [Admits] using h
theorem items_congr : ∀ (l : List Value) {ts}, (∀ x ∈ vars (Value.partsOfItems l), τ x = σ x) → ItemsAdmit σ l ts → ItemsAdmit τ l ts
  | [], _, _, h => by rwa [ItemsAdmit] at h ⊢
  | a :: l, _, e, h => by
    rw [ItemsAdmit] at h ⊢; obtain ⟨_, _, z, x, y⟩ := h
    exact ⟨_, _, z, admits_congr a (fun x m => e x (vars_sub (List.subset_append_left ..) m)) x, items_congr l (fun x m => e x (vars_sub (List.subset_append_right ..) m)) y⟩
theorem fields_congr : ∀ (l : List (String × Value)) {ts}, (∀ x ∈ vars (Value.partsOfFields l), τ x = σ x) → FieldsAdmit σ l ts → FieldsAdmit τ l ts
  | [], _, _, h => by rwa [FieldsAdmit] at h ⊢
  | (_, a) :: l, _, e, h => by
    rw [FieldsAdmit] at h ⊢; obtain ⟨_, _, z, x, y⟩ := h
    exact ⟨_, _, z, admits_congr a (fun x m => e x (vars_sub (List.subset_append_left ..) m)) x, fields_congr l (fun x m => e x (vars_sub (List.subset_append_right ..) m)) y⟩
end
/-- The stack that is taken. -/
theorem piles_ok {most p ts} {m : Model} (c : piles most p m) (h : AdmitsLayers σ m.layers ts) : (0 < ts.length ∧ ts.length ≤ most) ∧
    ∃ s ∈ m.layers.alternatives, Deep s ts.length ∧ ts.length ≤ s.most ∧ ∀ i (k : i < ts.length), layered p (layerAt s i) ∧ Admits σ (layerAt s i) ts[i] := by
  obtain ⟨s, a, deep, h⟩ := stacked h; obtain ⟨x, y, z⟩ := of_decide_eq_true (List.all_eq_true.1 c s a)
  have : 0 < ts.length ∧ ts.length ≤ s.most := by
    cases s <;> try contradiction
    exacts [⟨deep ▸ List.length_pos_iff.2 (of_decide_eq_true x), deep.ge⟩, ⟨(of_decide_eq_true x).trans_le deep.1, deep.2⟩]
  exact ⟨⟨this.1, this.2.trans y⟩, s, a, deep, this.2, fun i k => ⟨List.all_eq_true.1 z i (List.mem_range.2 (k.trans_le this.2)), h i k⟩⟩
end KL.Narrow
