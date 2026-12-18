-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Unseen.lean: that names are apart, with one number for each. -/
import KL.Spec
namespace KL.Spec
/-- Evaluates x before k. -/
def first (x : ℕ) (k : ℕ → Bool) : Bool := match x with | 0 => k 0 | n + 1 => k n.succ
theorem first_eq (x k) : first x k = k x := by cases x <;> rfl
def unseen {α : Type} (f : α → ℕ) : List α → ℕ → Bool
  | [], _ => true
  | x :: l, seen => first (f x) fun h => !seen.testBit h && first (seen ||| 1 <<< h) (unseen f l)
theorem unseen_nodup {α : Type} {f : α → ℕ} : ∀ {l : List α} {seen}, unseen f l seen → l.Nodup ∧ ∀ x ∈ l, ¬seen.testBit (f x)
  | [], _, _ => ⟨.nil, nofun⟩
  | x :: l, seen, h => by
    rw [unseen, first_eq, first_eq] at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨c, d⟩ := unseen_nodup b
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, not_or] at d
    exact ⟨List.nodup_cons.2 ⟨fun m => (d x m).2 rfl, c⟩, List.forall_mem_cons.2 ⟨by simpa using a, fun y m => (d y m).1⟩⟩
def spelt (q : ℕ) (t : Kind × String) : ℕ := t.2.toList.foldl (· * 256 + ·.toNat) (t.1.ctorIdx + 1) % q
theorem tags_apart (q : ℕ) {l : List (Kind × String)} (h : unseen (spelt q) l 0) : l.Nodup := (unseen_nodup h).1
end KL.Spec
