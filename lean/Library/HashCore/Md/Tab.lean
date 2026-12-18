-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

/-
HashCore/Md/Tab.lean (namespace HashCore.Md): tables that cache a function. A read gives the function's value, whatever the
cache holds. Imports nothing.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace HashCore.Md

/-- A function with its values below n cached. -/
structure Tab (α : Type) where
  f : Nat → α
  arr : Array α
  eq : ∀ (i : Nat) (h : i < arr.size), arr[i] = f i

/-- The table's value at i. -/
def Tab.get {α : Type} (t : Tab α) (i : Nat) : α := if h : i < t.arr.size then t.arr[i] else t.f i

@[simp] theorem Tab.get_eq {α : Type} (t : Tab α) (i : Nat) : t.get i = t.f i := by
  unfold Tab.get
  split
  · exact t.eq i _
  · rfl

/-- f cached below n. -/
@[noinline] def Tab.memo {α : Type} (n : Nat) (f : Nat → α) : Tab α :=
  { f, arr := Array.ofFn (n := n) fun i => f i, eq := fun i h => by simp }

@[simp] theorem Tab.memo_f {α : Type} (n : Nat) (f : Nat → α) : (Tab.memo n f).f = f := rfl

end HashCore.Md
