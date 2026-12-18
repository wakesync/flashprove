-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the closing of a late claim and its advice mean. -/
import Direct.Floor
import Direct.Oracles
import Protocol.Floats.Closing
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
instance : Plain Readable.Held := {}
instance : Plain Number := {}
instance : Plain Readable.Weighed := {}
instance : Plain Spots := {}
/-- Values by the tables and the secrets. -/
abbrev Load (α := F) := Tabs F → Meanings → α
twin_structure Run Section Page LateSum Readable.Rider
abbrev Ride := Rider.V
abbrev Cells := List ((ℕ → F) × (ℕ → F))
twin Run.place Run.number Leaf.numbered Section.chunks Section.w Section.residue Section.lay Page.firsts Page.offset
twin Number.words LateSum.claims LateSum.entries LateSum.most LateSum.width
variable [Setting]
local notation "c" => cardCount
/-- Entry j as a residue. -/
def LeafV.res (a : LeafV) (j : ℕ) : ℕ := (Leaf.numbered.V a j).val
def LeafV.Under (a : LeafV) (q : ℕ) : Prop := ∀ l, (a l).val < q
/-- The modulus is in its range. -/
def LeafV.Modulus (q : LeafV) : Prop := q [0] = oddPart (q [0]) ∧ 2 ^ 125 ≤ oddPart (q [0]) ∧ oddPart (q [0]) ≤ 15 * 2 ^ 122
omit [Setting] in
/-- Digit d of so many. -/
def digitAt (digits : ℕ) (signed : Bool) (x d : ℕ) : ℤ :=
  (x + if signed then byteOffset else 0) / 2 ^ (128 / digits * d) % 2 ^ (128 / digits) - if signed ∧ d < 15 then 128 else 0
omit [Setting] in
/-- The polynomial of x at X. -/
def spellAt {R : Type} [CommRing R] (digits : ℕ) (signed : Bool) (X : R) (x : ℕ) : R :=
  ∑ d ∈ range digits, X ^ (16 / digits * d) * digitAt digits signed x d
end Direct
open Direct Finset KL
variable [Setting]
local notation "c" => cardCount
local notation "𝔽" => Direct.F
def Number.at (y : Number) (μ : Meanings) : Values := (Number.words.V y c).at μ
def Number.Ranged (y : Number) (μ : Meanings) : Prop := ∀ card < c, ∀ k < 8, ∃ n : ℤ, -2 ^ 72 ≤ n ∧ n < 2 ^ 72 ∧ y.at μ [card, k] = n
namespace LateSum.V
variable (x : LateSum.V) {R : Type} [CommRing R]
abbrev modulus : ℕ := oddPart (x.q [0])
/-- The terms, with residues read in words or bytes, and weights on limbs. -/
def terms (word byte limb : ℕ → R) (z : Tabs R) (words : Number → List ℕ → R) : R :=
  ((LateSum.claims.V x).map fun (t, a, b) => overAll [c, t.J1, t.J2, Table.rows.V t] fun i => ∑ p ∈ range t.A, ∑ lane ∈ range 32,
    word (a.res (digits.V (i.zip [c, t.J1, t.J2, Table.rows.V t]))) * word (b.res (32 * p + lane)) * t.slab.entry z i[0]! i[1]! p i[2]! i[3]! lane).sum +
  (x.weights.map fun (w, a, b) => ∑ i ∈ range (c * (a.shape.prod / c)), ∑ j ∈ range b.shape.prod, let n := b.shape.prod * i + j
    if w.bits = 0 then byte (a.res i) * byte (b.res j) * ∑ l ∈ range 4, limb l * z w.commitment [w.part, n, l]
    else word (a.res i) * word (b.res j) * z w.commitment [w.part, n]).sum +
  (x.numbers.map fun (a, y) => ∑ card ∈ range c, ∑ k ∈ range 8, word (a.res (8 * card + k)) * words y [card, k]).sum
/-- The terms on cells, whose integers z has on (lot, row, place, 0). -/
def onCells (byte : ℕ → R) (z : Tabs R) : R := (x.cells.zipIdx.map fun y => ∑ i ∈ range y.1.1.shape.prod,
  ∑ j ∈ range y.1.2.1.shape.prod, byte (y.1.1.res i) * byte (y.1.2.1.res j) * z 0 [y.2, i, j, 0]).sum
/-- The tables, and the cells beside them. -/
def read (θ : Tabs 𝔽) : Tabs 𝔽 := fun i l => if l.length = 4 then x.unseen θ l else θ i l
def total (z : Tabs ℤ) (words : Number → List ℕ → ℤ) : ℤ := x.terms (↑) (↑) (fun l => 2 ^ (64 * l)) z words + x.onCells (↑) z
/-- **The late claim.** -/
def Congruent (z : Tabs ℤ) (words : Number → List ℕ → ℤ) : Prop := x.total z words ≡ x.phi.res 0 [ZMOD x.modulus]
/-- The sum less phi, spelled at X. -/
def spelt (X : R) (z : Tabs R) (words : Number → List ℕ → R) : R :=
  x.terms (spellAt 4 false X) (spellAt 16 true X) (fun l => X ^ (8 * l)) z words + x.onCells (spellAt 16 false X) z -
    spellAt 4 false X (x.phi.res 0)
def poly (z : Tabs ℤ) (words : Number → List ℕ → ℤ) : Polynomial ℤ := x.spelt .X (.C <| z · ·) (.C <| words · ·)
structure Fine : Prop where
  (q : x.q.Modulus) (phi : x.phi.Under x.modulus ∧ x.phi.shape = [])
  cells : ∀ y ∈ x.cells, y.1.Under x.modulus ∧ y.2.1.Under x.modulus ∧ y.2.1.toArrV = x.cells.head!.2.1.toArrV ∧ y.2.2 ≤ 2 ^ 126
  tables : ∀ y ∈ LateSum.claims.V x, y.2.1.Under x.modulus ∧ y.2.2.Under x.modulus ∧
    y.2.1.shape = [c, y.1.J1, y.1.J2, Table.rows.V y.1] ∧ 32 * y.1.A ≤ y.2.2.shape.prod
  weights : ∀ y ∈ x.weights, y.2.1.Under x.modulus ∧ y.2.2.Under x.modulus
  numbers : ∀ y ∈ x.numbers, y.1.Under x.modulus
/-- Short integers that are what the terms read. -/
structure Lifts (θ : Tabs 𝔽) (μ : Meanings) (z : Tabs ℤ) (words : Number → List ℕ → ℤ) : Prop where
  tables : ∀ y ∈ LateSum.claims.V x, let t := y.1; ∀ card < c, ∀ j1 < t.J1, ∀ p < t.A, ∀ j2 < t.J2, ∀ row < Table.rows.V t, ∀ lane < 32,
    let n := t.slab.entry z card j1 p j2 row lane; t.slab.entry θ card j1 p j2 row lane = n ∧ |n| ≤ 1
  weights : ∀ y ∈ x.weights, let w := y.1; ∀ n < c * (y.2.1.shape.prod / c) * y.2.2.shape.prod, if w.bits = 0
    then ∀ l < 4, θ w.commitment [w.part, n, l] = z w.commitment [w.part, n, l] ∧ |z w.commitment [w.part, n, l]| ≤ 2 ^ 71
    else θ w.commitment [w.part, n] = z w.commitment [w.part, n] ∧ (w.bits ≤ 16 → |z w.commitment [w.part, n]| ≤ 128 * 257)
  numbers : ∀ y ∈ x.numbers, ∀ card < c, ∀ k < 8, y.2.at μ [card, k] = words y.2 [card, k] ∧ |words y.2 [card, k]| ≤ 2 ^ 72
  cells : ∀ y ∈ x.cells.zipIdx, ∀ i < y.1.1.shape.prod, ∀ j < y.1.2.1.shape.prod,
    x.unseen θ [y.2, i, j, 0] = z 0 [y.2, i, j, 0] ∧ |z 0 [y.2, i, j, 0]| ≤ y.1.2.2
/-- U, by place, and the term that the closing leaves on it. -/
def folded (cells : Cells) (θ : Tabs 𝔽) (l : List ℕ) : 𝔽 :=
  (x.cells.zipIdx.map fun y => ∑ i ∈ range y.1.1.shape.prod, cells[y.2]!.1 i * x.unseen θ [y.2, i, l[0]!, 0]).sum
def pending (cells : Cells) (θ : Tabs 𝔽) : 𝔽 :=
  ((x.cells.take 1).map fun y => ∑ j ∈ range y.2.1.shape.prod, cells.head!.2 j * x.folded cells θ [j]).sum
theorem pending_plain (h : x.cells = []) (cells θ) : x.pending cells θ = 0 := by simp [pending, h]
/-- What the closing shows. -/
def Closed (θ : Tabs 𝔽) (μ : Meanings) : Prop :=
  (∀ y ∈ x.returned, y.Ranged μ) ∧ ∀ z words, x.Lifts θ μ z words → x.Congruent z words
end LateSum.V

namespace Section.V
variable (s : Section.V)
def res (card j : ℕ) : ℕ := if j < s.size then (Section.residue.V s c card j).val else 0
def spell (x : ℕ) : 𝔽 := ∑ d ∈ range s.digits, Section.w.V s d * digitAt s.digits s.signed x d
def shape : List ℕ := [c, Section.chunks.V s * chunk]
def offset : ℕ := if s.signed then byteOffset.toNat else 0
/-- Runs of residues that don't overlap. -/
structure Laid (q : ℕ) : Prop where
  kind : s.digits = 4 ∧ s.signed = false ∨ s.digits = 16
  runs : ∀ r ∈ s.runs, r.x.Under q ∧ r.first + r.rows * pitch r.rows r.n ≤ s.size
  apart : s.runs.Pairwise fun r u => r.first + r.rows * pitch r.rows r.n ≤ u.first
def spelt : Values := fun l => if InBox l s.shape then s.spell (s.res l[0]! l[1]!) else 0
def Advised : Prop := s.spelled.toArrV = ⟨s.shape, s.spelt⟩
end Section.V
namespace Page.V
variable (x : Page.V)
abbrev modulus : ℕ := oddPart (x.q [0])
structure Made : Prop where
  (q : x.q.Modulus) (sections : ∀ s ∈ x.sections, s.Laid x.modulus ∧ s.Advised ∧ 0 < s.size)
  table : ∃ id, x.table = ⟨id, "late advice", (x.sections.map Section.chunks.V).sum, 1024, 2, 1, 128, [], 0, 4, true, false, none, [], false⟩
/-- The residue at an entry of the table, and its offset. -/
def res (card j1 p lane : ℕ) : ℕ × ℕ := ((Page.firsts.V x).map fun (s, first) =>
  if first ≤ j1 ∧ j1 < first + Section.chunks.V s then (s.res card (chunk * (j1 - first) + 32 * p + lane), s.offset) else 0).sum
def Entries (P : (card j1 p lane : ℕ) → Prop) : Prop := ∀ card < c, ∀ j1 < x.table.J1, ∀ p < 1024, ∀ lane < 32, P card j1 p lane
/-- The true table, on (card, j1, place, plane, lane). -/
def bits : Values := clip (x.table.slab.shape c) fun l => let y := x.res l[0]! l[1]! l[2]! l[4]!; let k := l[3]!
  if (if k < 128 then (y.1 + y.2).testBit k else
    (if y.1 < 2 ^ 125 then y.1 else y.1 + 2 ^ 126 - x.modulus).testBit (k - 128)) then 1 else 0
/-- The first form is true. -/
def Right (T : Values) : Prop := x.Entries fun card j1 p lane => ∀ k < 126, T [card, j1, p, k, lane] = x.bits [card, j1, p, k, lane]
def weigh (u : ℕ → ℕ → 𝔽) (v w : ℕ → 𝔽) (e : (card j1 p lane : ℕ) → 𝔽) : 𝔽 :=
  ∑ card ∈ range c, ∑ j1 ∈ range x.table.J1, ∑ p ∈ range 1024, ∑ lane ∈ range 32, u card j1 * v p * w lane * e card j1 p lane
/-- The table's sum at the test's point, less S there. -/
def gap (T : Values) : 𝔽 := x.weigh (x.weights[0]! [·, ·]) (x.weights[1]! [·]) (x.weights[2]! [·]) (fun card j1 p lane =>
  ∑ k ∈ range 126, x.powers [k / 16] * 2 ^ (k % 16) * T [card, j1, p, k, lane]) - ∑ k ∈ range 29, x.powers [k] * x.sent [k]
/-- The first form, less the second and the offset. -/
def both (T : Values) (card j1 p lane : ℕ) : 𝔽 := ∑ k ∈ range 126, 2 ^ k * T [card, j1, p, k, lane] -
  ∑ k ∈ range 125, 2 ^ k * T [card, j1, p, 128 + k, lane] - (x.q [0] - 2 ^ 125) * T [card, j1, p, 253, lane] - Page.offset.V x j1
/-- The luck of the test. -/
def Tested (T : Values) : Prop := x.gap T = 0 → x.Entries (x.both T · · · · = 0) → x.Right T
end Page.V
end Readable
