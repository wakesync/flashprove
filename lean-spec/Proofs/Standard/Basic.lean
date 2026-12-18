-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Mathlib

/-! Library functions written out. -/
namespace Standard

theorem ofDigits_eq (b : ℕ) (l : List ℕ) : Nat.ofDigits b l = l.foldr (fun d r => d + b * r) 0 := by
  induction l <;> simp_all [Nat.ofDigits]

theorem argmax_eq_foldl {β : Type} [LinearOrder β] (f : ℕ → β) (n : ℕ) :
    ((List.range n).argmax f).getD 0 = (List.range n).foldl (fun best i => if f i > f best then i else best) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.argmax_concat, List.foldl_append, ← ih]
    cases h : (List.range n).argmax f with
    | none => obtain rfl : n = 0 := by simpa using h
              simp
    | some a => by_cases c : f a < f n <;> simp [c]

theorem argmax_eq_findIdx {β : Type} [LinearOrder β] (f : ℕ → β) (n : ℕ) :
    ((List.range n).argmax f).getD 0 = (List.range n).findIdx fun e => ∀ e' < n, f e' ≤ f e := by
  cases h : (List.range n).argmax f with
  | none => obtain rfl : n = 0 := by simpa using h
            simp
  | some a =>
    obtain ⟨m, le, first⟩ := List.argmax_eq_some_iff.1 h
    have m' : a < n := by simpa using m
    symm; rw [Option.getD_some, List.findIdx_eq (by simpa using m')]
    refine ⟨by simpa using fun e he => le e (by simpa), fun j hj => ?_⟩
    simp only [List.getElem_range, decide_eq_false_iff_not]
    intro all
    have := first j (by simp; omega) (all a m')
    have idx (x : ℕ) (hx : x < n) : (List.range n).idxOf x = x := by
      have := (List.nodup_range (n := n)).idxOf_getElem x (by simpa)
      rwa [List.getElem_range] at this
    have e1 := idx a m'; have e2 := idx j (by omega)
    grind

theorem toByteArray_eq : List.toByteArray = fun l => ⟨l.toArray⟩ :=
  funext fun _ => ByteArray.ext List.data_toByteArray

theorem leftpad_eq (s : String) (n : ℕ) (c : Char) : s.leftpad n c = "".pushn c (n - s.length) ++ s := by
  apply String.ext
  have (k : ℕ) : ("".pushn c k).toList = List.replicate k c := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ', ← ih]; simp [String.pushn, Nat.repeat]
  simp [String.leftpad, List.leftpad, this, String.length_toList]

theorem signedByte (s : Bool) (b : UInt8) :
    (if s then b.toInt8.toInt else b.toNat : ℤ) = if s ∧ 128 ≤ b.toNat then (b.toNat : ℤ) - 256 else b.toNat := by
  obtain ⟨⟨b⟩⟩ := b; revert s b; decide +kernel

theorem map_eq_map {α β γ : Type _} (a : Option α) (b : Option β) (f : α → γ) (g : β → γ) :
    a.map f = b.map g ↔ a.Rel (fun x y => f x = g y) b := by
  cases a <;> cases b <;> simp

end Standard
