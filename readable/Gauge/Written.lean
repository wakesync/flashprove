-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What steps keep. -/
import Gauge.Expression
namespace Readable.Gauge
open KL
theorem forall_push {α} {p : α → Prop} {l : Array α} {a} (h : ∀ x ∈ l, p x) (g : p a) : ∀ x ∈ l.push a, p x := fun x m => (Array.mem_push.1 m).elim (h x) (· ▸ g)
theorem forall_modify {α} {p : α → Prop} {l : Array α} {i f} (h : ∀ x ∈ l, p x) (g : ∀ x, p x → p (f x)) : ∀ x ∈ l.modify i f, p x := fun x m => by
  obtain ⟨j, lt, rfl⟩ := Array.getElem_of_mem m; rw [Array.getElem_modify]; split; exacts [g _ (h _ (Array.getElem_mem _)), h _ (Array.getElem_mem _)]
theorem next_small {k : ℕ} {narrow : Bool} : let i := 2 ^ 25 + k % 2 ^ 31 + if narrow then 2 ^ 32 else 0; 2 ^ 25 ≤ i ∧ i < 2 ^ 34 := by dsimp only; split <;> omega
theorem dependent_append (l r d) : (dependent (l ++ r) d).2 = (dependent r (dependent l d).2).2 := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih => cases x <;> simp only [List.cons_append, dependent, ih]; split <;> simp only [ih]
variable [Setting] {ω : World} {s : Transcript} {e : State}
theorem has_small {i} (h : i < 2 ^ 34) (ne : i ≠ wordsNumber) : ω.Has 1 i :=
  (has_fixed ⟨by unfold Computed; omega, .inl (by omega)⟩).mono le_rfl (by unfold fixedGrade Masks; split_ifs <;> omega)
theorem has_next {k : ℕ} {narrow : Bool} : ω.Has 1 (2 ^ 25 + k % 2 ^ 31 + if narrow then 2 ^ 32 else 0) := has_small next_small.2 (by unfold wordsNumber; omega)
theorem Means.named (m : Means ω s e) {x} : Means ω { s with names := s.names.push x } e := { m with size := by simpa using m.size.trans (Nat.le_succ _) }
theorem Means.emit (m : Means ω s e) (x) (fits : ω.Fits x) (other : ∀ id vs body, x ≠ .define id vs body) : Means ω { s with steps := s.steps.push x } e :=
  { m with steps := forall_push m.steps fits, tight := ⟨fun i a b => by
      have := m.tight.1 i a b; rw [rests, Array.toList_push, dependent_append]; cases x <;> first | exact this | exact (other _ _ _ rfl).elim, fun pre id vs body post u => by
      rw [Array.toList_push] at u
      obtain rfl | ⟨post, y, rfl⟩ := post.eq_nil_or_concat'
      · cases (List.append_inj' u rfl).2; exact (other _ _ _ rfl).elim
      · exact m.tight.2 _ _ _ _ post (List.append_inj' (u.trans (List.append_assoc _ (_ :: _) _).symm) rfl).1⟩ }
theorem Means.say (m : Means ω s e) (x) (fits : ω.Fits x) (other : ∀ id vs body, x ≠ .define id vs body) {y} :
    Means ω { s with names := s.names.push y, steps := s.steps.push x } e := m.named.emit x fits other
end Readable.Gauge
