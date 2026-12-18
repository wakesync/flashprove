-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How late claims read arrays, advised arrays, and limbs (spec/PROTOCOL.md, sections 8 and 9). -/
import Protocol.Expression
namespace Readable
open KL List

/-- Late claims read an array as integers. Other readings (KL.ints) have numbers from 2 ^ 40 on: 1 the odd part, 2 limbs. -/
def Leaf.reading (x : Leaf) (kind : ℕ) : Leaf := ⟨2 ^ 40 + 8 * x.id + kind, x.shape⟩
def twoPower (e : Ix) : Ex := (Leaf.mk (2 ^ 40 + 5) []).power e []
def asIntegers (t : KL.Term) : KL.Term := t.reid fun i => if i < 2 ^ 40 ∨ i % 8 = 0 then 8 * i else i - 2 ^ 40
/-- In G (KL.viewG) an array has pairs of words, and in exponents (KL.viewL) integers.
Reading 1 has two words as one number, 3 the index, and 4 integers. -/
def viewOf (plain i : ℕ) : ℕ :=
  if i < 2 ^ 40 ∨ i % 8 = 0 then 8 * i + plain else if i % 8 = 3 then 7 else i - 2 ^ 40 - if i % 8 = 4 then 4 else 0
/-- What is read in the rationals, or modulo a drawn prime. -/
structure Exactly (α : Type) where get : α
deriving Inhabited
/-- *Advised* arrays are public, but only the prover computes them. -/
def isAdvised (i : ℕ) : Bool := 2 ^ 41 ≤ i ∧ i < 2 ^ 44 ∧ i % 8 = 0
def advisedIn (ts : List KL.Term) : List ℕ := ((ids ts).filter isAdvised).eraseDups
/-- The verifier's steps read only arrays that it holds. -/
def isHeld (i : ℕ) : Bool := i < 2 ^ 34 ∨ 2 ^ 44 ≤ i ∧ i < 2 ^ 61 ∧ i % 8 = 0
def unusedIn (ts : List KL.Term) : ℕ := most (ts.flatMap (·.bound.map (·.name + 1)))
/-- The sum of terms, at these values of their free variables. -/
def Ex.ofTerms (ts : List KL.Term) (vs : List Var) (is : List Ix) : Ex :=
  if is.length ≠ vs.length then 0 else fun j => (ts.map (·.inst (vs.zip is) j), j + unusedIn ts)
/-- The weight that a term puts on entry vs of the array of that number. -/
def untied (vs : List Var) (id : ℕ) (t : KL.Term) : Option KL.Term := match t.fs.partition (·.1 = .leaf id) with
  | ([f], fs) => if f.2.length = vs.length then some { t with fs := vs.zipWith (.tie 0, [var ·, ·]) f.2 ++ fs } else none
  | _ => none
def weightsAmong (ts : List KL.Term) (id : ℕ) (shape : List ℕ) : Arr :=
  let vs := shape.mapIdx fun i n => ⟨n - 1, unusedIn ts + i⟩; ⟨shape, Ex.ofTerms (ts.filterMap (untied vs id)) vs⟩
/-- The sum of 2 ^ (64 l) x limb l is 2 ^ 133 times the number with these 16 bits. -/
def limbsOf (word : ℕ) : List ℤ := let shift := word / 128 % 256 - 1
  (range 4).map fun l => if l = shift / 64 then (-1) ^ (word / 2 ^ 15) * (word % 2 ^ 15 - 128 * shift) * 2 ^ (shift % 64) else 0
end Readable
