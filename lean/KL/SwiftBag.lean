-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SwiftBag.lean: an index of a list's entries, so that a payment reads only what may leave. -/
import KL.SwiftKit
set_option linter.unusedSectionVars false
namespace KL
variable {α β : Type} [DecidableEq α] [Hashable α]
/-- What was learnt, last first, and how much. -/
structure Log (α : Type) where
  all : List α := []
  n : ℕ := 0
def Log.add (g : Log α) (l : List α) : Log α := ⟨l ++ g.all, l.length + g.n⟩
/-- How often each key stands in the list; the keys that came since the last payment, and how much had been learnt then. -/
structure Sack (α : Type) [DecidableEq α] [Hashable α] where
  count : Std.HashMap α ℕ := {}
  raw : List α := []
  seen : ℕ := 0
namespace Sack
variable (b : Sack α) (key : β → α)
def has (a : α) : ℕ := b.count.getD a 0
def put (l : List α) : Sack α := ⟨l.foldl (fun t a => t.alter a fun n => some (n.getD 0 + 1)) b.count, l ++ b.raw, b.seen⟩
def take (a : α) : Sack α := let ⟨count, raw, seen⟩ := b; let raw := if count.getD a 0 ≤ 1 then raw.erase a else raw
  ⟨count.alter a fun n => if n.getD 0 ≤ 1 then none else some (n.getD 0 - 1), raw, seen⟩
def drop (a : α) : ℕ → List β → List β → List β
  | 0, l, done => done.reverseAux l
  | _, [], done => done.reverse
  | n + 1, x :: l, done => if key x = a then drop a n l done else drop a (n + 1) l (x :: done)
/-- The list without the keys that are bad or paid. -/
def pay (g : Log α) (bad : α → Bool) (paid : List α) (l : List β) : List β × Sack α :=
  let ⟨count, raw, seen⟩ := b
  let out := ((raw ++ g.all.take (g.n - seen)).filter fun a => count.contains a && bad a) ++ paid.filter count.contains
  if out.length ≤ 16 then let q := out.foldl (fun q a => (drop key a (q.2.getD a 0) q.1 [], q.2.erase a)) (l, count); (q.1, ⟨q.2, [], g.n⟩)
  else let s : Std.HashSet α := out.foldl .insert {}; (l.filter fun x => !s.contains (key x), ⟨out.foldl .erase count, [], g.n⟩)
structure Is (g : Log α) (bad : α → Prop) (l : List α) : Prop where
  count : ∀ a, b.has a = l.count a
  seen : b.seen ≤ g.n
  raw : ∀ a ∈ l, bad a → a ∈ b.raw ∨ a ∈ g.all.take (g.n - b.seen)
variable {b key} {g : Log α} {bad bad' : α → Prop} {l : List α}
theorem has_put (l : List α) (a) : (b.put l).has a = l.count a + b.has a := by
  obtain ⟨t, _, _⟩ := b; simp only [put, has]
  induction l generalizing t with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, Std.HashMap.getD_alter, List.count_cons]; by_cases e : x = a <;> simp [e, Std.HashMap.getD_eq_getD_getElem?]; omega
theorem Is.put (h : b.Is g bad l) (l') : (b.put l').Is g bad (l' ++ l) :=
  ⟨fun a => by rw [has_put, h.count, List.count_append], h.seen, fun a m k => (List.mem_append.1 m).elim (.inl <| List.mem_append_left _ ·) fun m => (h.raw a m k).imp_left (List.mem_append_right _)⟩
theorem is_new (g : Log α) (bad l) : (Sack.put {} l).Is g bad l := by simpa using Is.put (b := {}) (l := []) ⟨by simp [has], Nat.zero_le _, nofun⟩ l
theorem Is.take {a l'} (h : b.Is g bad l) (e : l.Perm (a :: l')) : (b.take a).Is g bad l' := by
  refine ⟨fun x => ?_, h.seen, fun x m k => (h.raw x (e.symm.subset (.tail _ m)) k).imp_left fun r => ?_⟩; swap
  · have := h.count a; simp only [has, e.count_eq, List.count_cons_self] at this
    simp only [Sack.take]; split; swap; · exact r
    exact (List.mem_erase_of_ne fun q => by subst q; have := List.count_pos_iff.2 m; omega).2 r
  have := h.count x; have := h.count a
  simp only [has, Sack.take, e.count_eq, List.count_cons, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_alter] at *
  by_cases k : a = x
  · subst k; simp only [beq_self_eq_true, if_true] at *; split_ifs <;> simp <;> omega
  · simp_all
theorem Is.learn (h : b.Is g bad l) (new) (k : ∀ a, bad' a → a ∈ new ∨ bad a) : b.Is (g.add new) bad' l := by
  have := h.seen
  refine ⟨h.count, le_add_left h.seen, fun a m c => ?_⟩
  rw [Log.add, show new.length + g.n - b.seen = new.length + (g.n - b.seen) by omega, List.take_length_add_append, List.mem_append]
  exact (k a c).elim (.inr <| .inl ·) fun c => (h.raw a m c).imp_right .inr
theorem Is.less (h : b.Is g bad l) (k : ∀ a, bad' a → bad a) : b.Is g bad' l := ⟨h.count, h.seen, fun a m c => h.raw a m (k a c)⟩
theorem drop_eq (a : α) (l done : List β) : drop key a ((l.map key).count a) l done = done.reverse ++ l.filter (key · ≠ a) := by
  induction l generalizing done with
  | nil => simp [drop]
  | cons x l ih =>
    by_cases e : key x = a
    · simpa [drop, e] using ih done
    · rw [List.map_cons, List.count_cons_of_ne e]
      cases c : (l.map key).count a with
      | zero => simp [drop, e]; exact (List.filter_eq_self.2 fun y m => by have := List.count_eq_zero.1 c; simp at this ⊢; exact this y m).symm
      | succ n => rw [drop, if_neg e, ← c, ih]; simp [e]
theorem pay_ok {bad : α → Bool} {l : List β} (h : b.Is g (bad ·) (l.map key)) (paid) : let q := b.pay key g bad paid l
    q.1 = l.filter (fun x => !bad (key x) && decide (key x ∉ paid)) ∧ q.2.Is g (bad ·) (q.1.map key) := by
  obtain ⟨count, raw, seen⟩ := b
  intro q
  generalize ho : ((raw ++ g.all.take (g.n - seen)).filter fun a => count.contains a && bad a) ++ paid.filter count.contains = out
  have inn (x) (m : x ∈ l) : key x ∉ out ↔ (!bad (key x) && decide (key x ∉ paid)) := by
    have c : count.contains (key x) := by_contra fun c => by
      have := h.count (key x); rw [has, Std.HashMap.getD_eq_fallback_of_contains_eq_false (by simpa using c)] at this
      exact List.count_eq_zero.1 this.symm (List.mem_map_of_mem m)
    have := h.raw _ (List.mem_map_of_mem m)
    simp only [← ho, List.mem_append, List.mem_filter, c, Bool.true_and, and_true] at this ⊢
    revert this; cases bad (key x) <;> simp; tauto
  have er (out : List α) (t : Std.HashMap α ℕ) (a) : (out.foldl .erase t : Std.HashMap α ℕ).getD a 0 = if a ∈ out then 0 else t.getD a 0 := by
    induction out generalizing t with
    | nil => simp
    | cons y out ih => rw [List.foldl_cons, ih, Std.HashMap.getD_erase]; by_cases e : y = a <;> simp [e, eq_comm (a := a)]
  have few (out : List α) (l : List β) (t : Std.HashMap α ℕ) (k : ∀ a, t.getD a 0 = (l.map key).count a) :
      out.foldl (fun q a => (drop key a (q.2.getD a 0) q.1 [], q.2.erase a)) (l, t) = (l.filter (key · ∉ out), out.foldl .erase t) := by
    induction out generalizing l t with
    | nil => simp
    | cons y out ih =>
      rw [List.foldl_cons, k, drop_eq, ih]
      · simp [List.filter_filter, Bool.and_comm]
      · intro a; rw [Std.HashMap.getD_erase, k, List.reverse_nil, List.nil_append, show (fun x => decide (key x ≠ y)) = (fun a => decide (a ≠ y)) ∘ key from rfl, ← List.filter_map]
        by_cases e : y = a
        · subst e; simp [List.count_eq_zero, eq_comm (a := 0)]
        · simp [e, List.count_filter, Ne.symm e]
  have e : q = (l.filter (key · ∉ out), ⟨out.foldl .erase count, [], g.n⟩) := by
    simp only [q, pay, ho]; split_ifs
    · rw [few out l count h.count]
    · congr 2; funext x; rw [Bool.eq_iff_iff]; simp [← Bool.not_eq_true, Heap.inserts, -Std.HashSet.contains_iff_mem]
  rw [e]
  refine ⟨List.filter_congr fun x m => by rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact inn x m, fun a => ?_, le_rfl, fun a m k => ?_⟩
  · dsimp only; rw [has, er, show (fun x => decide (key x ∉ out)) = (fun a => decide (a ∉ out)) ∘ key from rfl, ← List.filter_map]
    split_ifs with c; exacts [by simp [List.count_eq_zero, c, eq_comm (a := 0)], (h.count a).trans (List.count_filter (by simpa)).symm]
  · obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    have := (inn x (List.mem_filter.1 m').1).1 (of_decide_eq_true (List.mem_filter.1 m').2); simp [k] at this
end Sack
end KL
