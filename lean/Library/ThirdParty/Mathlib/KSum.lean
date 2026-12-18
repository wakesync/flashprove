/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
/-
Adapted from Mathlib (https://github.com/leanprover-community/mathlib4), file Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean, commit 0df444a3.
Licence: Apache-2.0, see ThirdParty/Mathlib/LICENSE.
Modified by Anthropic, December 2026 (sums and products over a range, without Mathlib).
-/
/-
ThirdParty/Mathlib/KSum.lean: sums over a range for the files of code, without Mathlib.
Adapted from Mathlib (Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean: the ∑ and ∏ notation).
-/
universe u
def KSum.sum {α : Type} [Add α] [Zero α] (n : Nat) (f : Nat → α) : α := ((List.range n).map f).foldr (· + ·) 0
def KSum.prod {α : Type} [Mul α] [One α] (n : Nat) (f : Nat → α) : α := ((List.range n).map f).foldr (· * ·) 1
namespace KSum
/-- ℕ and ℤ as Mathlib writes them, for the files of code only (scoped). -/
scoped notation "ℕ" => Nat
scoped syntax "∑ " ident " ∈ " &"range " term:max ", " term:67 : term
scoped syntax "∏ " ident " ∈ " &"range " term:max ", " term:67 : term
macro_rules
  | `(∑ $i:ident ∈ range $n, $b) => `(KSum.sum $n fun $i => $b)
  | `(∏ $i:ident ∈ range $n, $b) => `(KSum.prod $n fun $i => $b)
end KSum
