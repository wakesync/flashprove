-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What carried numbers and a late claim mean. -/
import Floats.Sum
import Dyadic.ToP
import Dyadic.Queries
import Protocol.Floats.Late
noncomputable section
namespace Readable.Direct
open Finset
variable [Setting]
local notation "c" => cardCount
section
variable {R : Type} [CommRing R] [Halved R]
/-- The number on a card. -/
def numberOf (words : List ℕ → R) (card : ℕ) : R := ∑ k ∈ range 8, words [card, k] * 2 ^ (72 * k) * oneHalf ^ 133
/-- The sum of a b x over all axes but the card. -/
def cardSum (axes : Axes) (x : List ℕ → R) (a b : LeafV × Axes) (card : ℕ) : R :=
  sumOn axes.tail (fun η => (a.1 (a.2.map η)).valMinAbs * (b.1 (b.2.map η)).valMinAbs * x (axes.map η))
      (Function.update 0 axes.head! card)
/-- z has the bits of tables and the limbs of these weights (commitment, part, bits). -/
def Limbs (weights : Set (ℕ × ℕ × ℕ)) (θ z : Tabs R) : Prop := (∀ i l, l.length = 5 → θ i l = z i l) ∧ ∀ w ∈ weights, ∀ n,
  θ w.1 [w.2.1, n] = if w.2.2 = 0 then oneHalf ^ 133 * ∑ l ∈ range 4, 2 ^ (64 * l) * z w.1 [w.2.1, n, l] else z w.1 [w.2.1, n]
end
def weightsOf (named : List Dy.Atom.V) : Set (ℕ × ℕ × ℕ) := {w | ∃ a ∈ named, ∃ r l, a.kind =
    .weight w.1 w.2.1 r l ∧ a.bits = w.2.2}
open Classical in
/-- Tables and weights as an honest prover reads them. -/
def exactly (named : List Dy.Atom.V) (θ : Tabs F) : Tabs Dya := fun i l => if l.length = 2 ∧ (i, l[0]!, 0) ∈ weightsOf named
  then oneHalf ^ 133 * ∑ k ∈ range 4, 2 ^ (64 * k) * Dya.lift (θ i (l ++ [k])) else Dya.lift (θ i l)
abbrev Integers := Number → List ℕ → ℤ
def numbersOf (μ : Meanings) : Integers := fun y l => (y.at μ l).valMinAbs
def Masking (t : Table.V) : Prop := t.A = 1 ∧ t.J2 = 1 ∧ Table.rows.V t = 44
end Direct
open Direct
variable [Setting]
structure Carried.V where (x : Dy.Atom.V) (a b : LeafV × Axes) (number : Number)
structure LateClaim.V extends toLateSum : LateSum.V where (named : List Dy.Atom.V) (carried : List Carried.V) (next : Number) (left : List LeafV)
instance : Sem Carried Carried.V := ⟨fun ω u v => Sem.den ω (u.x, u.a, u.b, u.number) (v.x, v.a, v.b, v.number), Sem.mono⟩
instance : Sem LateClaim LateClaim.V :=
  ⟨fun ω u v => Sem.den ω (u.toLateSum, u.named, u.carried, u.next, u.left) (v.toLateSum, v.named, v.carried, v.next, v.left), Sem.mono⟩
section
variable {ω : World} {y : Carried} {y' : Carried.V} {x : LateClaim} {x' : LateClaim.V}
@[den] theorem Carried.mk.den {a b c d a' b' c' d'} : Sem.den ω a a' → Sem.den ω b b' → Sem.den ω c c' → Sem.den ω d d' →
    Sem.den ω (Carried.mk a b c d) ⟨a', b', c', d'⟩ := fun a b c d => ⟨a, b, c, d⟩
@[den] theorem Carried.x.den : Sem.den ω y y' → Sem.den ω y.x y'.x := (·.1)
@[den] theorem Carried.a.den : Sem.den ω y y' → Sem.den ω y.a y'.a := (·.2.1)
@[den] theorem Carried.b.den : Sem.den ω y y' → Sem.den ω y.b y'.b := (·.2.2.1)
@[den] theorem Carried.number.den : Sem.den ω y y' → Sem.den ω y.number y'.number := (·.2.2.2)
@[den] theorem LateClaim.mk.den {a b c d e a' b' c' d' e'} : Sem.den ω a a' → Sem.den ω b b' → Sem.den ω c c' → Sem.den ω d d' → Sem.den ω e e' →
    Sem.den ω (LateClaim.mk a b c d e) ⟨a', b', c', d', e'⟩ := fun a b c d e => ⟨a, b, c, d, e⟩
@[den] theorem LateClaim.toLateSum.den : Sem.den ω x x' → Sem.den ω x.toLateSum x'.toLateSum := (·.1)
@[den] theorem LateClaim.named.den : Sem.den ω x x' → Sem.den ω x.named x'.named := (·.2.1)
@[den] theorem LateClaim.carried.den : Sem.den ω x x' → Sem.den ω x.carried x'.carried := (·.2.2.1)
@[den] theorem LateClaim.next.den : Sem.den ω x x' → Sem.den ω x.next x'.next := (·.2.2.2.1)
@[den] theorem LateClaim.left.den : Sem.den ω x x' → Sem.den ω x.left x'.left := (·.2.2.2.2)
end
structure Carried.V.Fine (y : Carried.V) : Prop where
  (good : y.x.Good) (carried : y.x.carried) (card : y.x.axes ≠ [] ∧ y.x.axes.head!.size = cardCount) (cards : 1 < cardCount)
  (size : volume y.x.axes < 2 ^ 60)
  (a : y.a.2.Sublist y.x.axes ∧ y.a.1.Under (2 ^ 126)) (b : y.b.2.Sublist y.x.axes ∧ y.b.1.Under (2 ^ 126))
def Carried.V.sum (y : Carried.V) (Θ : Tabs Dya) : ℕ → Dya := cardSum y.x.axes (y.x.val Θ) y.a y.b
def Carried.V.Right (y : Carried.V) (Θ : Tabs Dya) (words : Integers) : Prop := ∀ card < cardCount, numberOf (fun l =>
    (words y.number l : Dya)) card = y.sum Θ card
structure Direct.LateInputs (masks : Table.V) (rules : List Dy.Tensor.V) (named : List Dy.Atom.V) (returned :
    List Carried.V) (queries : Array Queries.V) : Prop where
  (masks : Masking masks) (rules : ∀ a ∈ rules, a.Good) (good : ∀ a ∈ named, a.Good) (returned : ∀ y ∈ returned, y.Fine)
  (ok : ∀ q ∈ queries, q.Ok)
  links : ∀ a ∈ named, a.kind matches .link .. → ∃ d t source, d.stage < queries.size ∧ Dy.Links queries[d.stage]! a d t source
/-- What lateSteps makes of x₀. -/
structure LateClaim.V.From (x x₀ : LateClaim.V) : Prop where
  (fine : x.toLateSum.Fine) (same : x.q = x₀.q ∧ x.sheet = x₀.sheet ∧ x.returned = x₀.returned ∧ x.held = x₀.held)
  named : x.named = x₀.named
  carried : ∀ y ∈ x.carried, y.Fine ∧ y.x ∈ x₀.named
  weights : ∀ y ∈ x.weights, (y.1.commitment, y.1.part, y.1.bits) ∈ weightsOf x₀.named
  numbers : x.numbers.map (·.2) = x.returned ++ x.carried.map (·.number)
  next : x.next = x₀.next.later x.carried.length ∧ x.carried.map (·.number) = (List.range x.carried.length).map (x₀.next.later ·)
/-- The same, with more new numbers. -/
structure LateClaim.V.Made (x x₀ : LateClaim.V) (more : ℕ) : Prop where
  (fine : x.toLateSum.Fine) (same : x.q = x₀.q ∧ x.sheet = x₀.sheet ∧ x.returned = x₀.returned ∧ x.held = x₀.held)
  named : x.named = x₀.named
  carried : ∀ y ∈ x.carried, y.Fine ∧ y.x ∈ x₀.named
  weights : ∀ y ∈ x.weights, (y.1.commitment, y.1.part, y.1.bits) ∈ weightsOf x₀.named
  numbers : x.numbers.map (·.2) = x.returned ++ (List.range (x.carried.length + more)).map (x₀.next.later ·)
  next : x.next = x₀.next.later (x.carried.length + more) ∧ x.carried.map (·.number) = (List.range x.carried.length).map (x₀.next.later ·)
theorem LateClaim.V.From.made {x x₀ : LateClaim.V} (h : x.From x₀) : x.Made x₀ 0 := { h with numbers := h.next.2 ▸ h.numbers }
/-- What a lead adds to a claim. -/
structure Direct.Rest where
  (left : List LeafV) (unseen : Tabs Direct.F → Values) (next : Number) (cells : List (LeafV × LeafV × ℕ))
def LateClaim.V.rest (x : LateClaim.V) : Rest := { x with }
/-- The last numbers. -/
def Direct.Rest.last (x : Rest) (more : ℕ) : List Number := (List.range more).map ({ x.next with place := x.next.place - more }.later ·)
end Readable
