-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Door.lean: a check may be skipped where what it would show is true. Files have the shut door; the open one can't be run. -/
import Mathlib.Logic.Basic
namespace KL
structure Door where
  lets : (P : Prop) → Bool
  either : (∀ P, lets P = false) ∨ ∀ P, lets P ↔ P
namespace Door
def shut : Door := ⟨fun _ => false, .inl fun _ => rfl⟩
open Classical in
noncomputable def opened : Door := ⟨(decide ·), .inr fun _ => decide_eq_true_iff⟩
variable {d : Door} {P : Prop}
theorem ok (h : d.lets P) : P := d.either.elim (fun k => by simp [k] at h) fun k => (k P).1 h
theorem more {Q : Prop} (h : d.lets Q) (k : P) : d.lets P := d.either.elim (fun e => by simp [e] at h) fun e => (e P).2 k
theorem not_lets (h : ¬d.lets True) (P) : d.lets P = false := d.either.elim (· P) fun k => absurd ((k _).2 trivial) h
@[simp] theorem opened_lets : opened.lets P ↔ P := @decide_eq_true_iff _ (Classical.dec _)
@[simp] theorem shut_lets : shut.lets P = false := rfl
instance : DecidableEq Door := fun a b => decidable_of_iff (a.lets True = b.lets True) ⟨fun h => by
  obtain ⟨a, x⟩ := a; obtain ⟨b, y⟩ := b
  congr; funext P; dsimp only at h
  rcases x with x | x <;> rcases y with y | y
  · rw [x, y]
  · simp [x, (y True).2] at h
  · simp [y, (x True).2] at h
  · exact Bool.eq_iff_iff.2 ((x P).trans (y P).symm), fun h => h ▸ rfl⟩
/-- No faults if P is let pass; behind an open door nothing else counts. -/
@[macro_inline] def spares (d : Door) (P : Prop) (faults : List String) : List String := if d.lets True then (if d.lets P then [] else ["not shown"]) else faults
theorem spares_nil {l} : d.spares P l = [] ↔ d.lets True ∧ P ∨ ¬d.lets True ∧ l = [] := by
  unfold spares; rcases d.either with k | k <;> simp [k]
/-- The same for a test. -/
@[macro_inline] def or (d : Door) (P : Prop) (test : Bool) : Bool := if d.lets True then d.lets P else test
theorem or_iff {b} : d.or P b ↔ d.lets True ∧ P ∨ ¬d.lets True ∧ b := by
  unfold or; rcases d.either with k | k <;> simp [k]
theorem or_ok {b} (h : d.or P b) (k : b → P) : P := (or_iff.1 h).elim (·.2) (k ·.2)
end Door
end KL
