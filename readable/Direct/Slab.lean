-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a stage's tables, matrix and folds mean, on plain values. -/
import Protocol.Expression
import KL.Half
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL
variable {F : Type} [CommRing F]

/-- By number, what a table means now, on (card, j1, a, long row, lane). Row r at j2 is the long row rows x j2 + r, so that
a copy and its pieces are one array. -/
abbrev Tabs (F : Type) := ℕ → List ℕ → F
/-- The sizes of a table, and the number of its first place in its stage. -/
structure Slab where
  (id J1 A J2 rows first : ℕ)
namespace Slab
variable (t : Slab)
def blocks : ℕ := ceilDiv t.A 512
def span : ℕ := t.J1 * t.J2 * t.blocks * 512
def number (j1 j2 a : ℕ) : ℕ := t.first + (j1 * t.J2 + j2) * t.blocks * 512 + a
def shape (cards : ℕ) : List ℕ := [cards - 1, t.J1 - 1, t.A - 1, t.J2 * t.rows - 1, 31]
def entry (θ : Tabs F) (card j1 a j2 row lane : ℕ) : F := θ t.id [card, j1, a, t.rows * j2 + row, lane]
/-- Row values under the weights w(a, lane). -/
def read (cards : ℕ) (w : ℕ → ℕ → F) (θ : Tabs F) : List ℕ → F := clip [cards - 1, t.J1 - 1, t.J2 - 1, t.rows - 1] fun l =>
  ∑ a ∈ range t.A, ∑ lane ∈ range 32, w a lane * t.entry θ (l.getD 0 0) (l.getD 1 0) a (l.getD 2 0) (l.getD 3 0) lane
end Slab

/-- A word for each side and number. -/
abbrev Row (F : Type) := (side x : ℕ) → F
/-- A stage's tables as one matrix, by the card of a side, the row and the lane. -/
abbrev Wide (F : Type) := (card row lane : ℕ) → Row F
/-- A side has 2 ^ w cards. -/
structure Layout where
  (sides w numbers rows : ℕ) (tables : List Slab)
namespace Layout
variable (L : Layout)
def half : ℕ := 2 ^ L.w
def cards : ℕ := L.sides * L.half
def Has (t : Slab) (j1 j2 a : ℕ) : Prop := t ∈ L.tables ∧ j1 < t.J1 ∧ j2 < t.J2 ∧ a < t.A
structure Ok : Prop where
  sides : L.sides = 1 ∨ L.sides = 2
  cards : L.cards ∣ 64
  numbers : L.cards * 1024 ∣ L.numbers
  rows : 0 < L.rows
  each : ∀ t ∈ L.tables, 512 ∣ t.first ∧ t.first + t.span ≤ (L.tables.map (·.span)).sum ∧ t.rows ≤ L.rows ∧ 0 < t.J1 ∧ 0 < t.A ∧ 0 < t.J2 ∧ 0 < t.rows
  room : (L.tables.map (·.span)).sum ≤ L.numbers
  apart : L.tables.Pairwise fun s t => s.id ≠ t.id ∧ (s.first + s.span ≤ t.first ∨ t.first + t.span ≤ s.first)
def Placed (x : ℕ) : Prop := ∃ t j1 j2 a, L.Has t j1 j2 a ∧ x = t.number j1 j2 a
/-- The tables side by side; 0 where there is no place or row. -/
def laid (θ : Tabs F) : Wide F := fun card row lane side x => (L.tables.map fun t => ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2,
  ∑ a ∈ range t.A, if x = t.number j1 j2 a ∧ row < t.rows then t.entry θ (L.half * side + card) j1 a j2 row lane else 0).sum
/-- An entry of a table, by the card among all. -/
def part (X : Wide F) (t : Slab) (card j1 a j2 row lane : ℕ) : F := X (card % L.half) row lane (card / L.half) (t.number j1 j2 a)
/-- The valuation in which the stage's tables mean X. -/
def switch (X : Wide F) (θ : Tabs F) : Tabs F := fun id => match L.tables.find? (·.id = id) with
  | some t => clip (t.shape L.cards) fun l =>
      L.part X t (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0 / t.rows) (l.getD 3 0 % t.rows) (l.getD 4 0)
  | none => θ id
def All (P : (card row lane : ℕ) → Prop) : Prop := ∀ card < L.half, ∀ row < L.rows, ∀ lane < 32, P card row lane
/-- P holds at all numbers but e. -/
def But (e : ℕ) (P : (side x : ℕ) → Prop) : Prop :=
  ∃ B : Finset (ℕ × ℕ), #B ≤ e ∧ ∀ side < L.sides, ∀ x < L.numbers, (side, x) ∉ B → P side x
def Close (e : ℕ) (X R : Wide F) : Prop := L.But e fun side x => L.All fun card row lane => X card row lane side x = R card row lane side x
def onRows {α : Type} [AddCommMonoid α] [Module F α] (lambda : ℕ → F) (X : ℕ → ℕ → ℕ → α) (card lane : ℕ) : α :=
  ∑ row ∈ range L.rows, lambda row • X card row lane
def fold {α : Type} [AddCommMonoid α] [Module F α] (lambda onCard onLane : ℕ → F) (X : ℕ → ℕ → ℕ → α) : α :=
  ∑ card ∈ range L.half, ∑ lane ∈ range 32, (onCard card * onLane lane) • L.onRows lambda X card lane
/-- The sum over a table's places on all sides. -/
def places (t : Slab) (g : (side j1 j2 a : ℕ) → F) : F :=
  ∑ side ∈ range L.sides, ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2, ∑ a ∈ range t.A, g side j1 j2 a
def adds (t : Slab) (g : Row F) : F := L.places t fun side j1 j2 a => g side (t.number j1 j2 a)
/-- The Gram matrix, the totals and the row values, on all rows of the stage. -/
def gram (X : Wide F) (t : Slab) (i j : ℕ) : F := ∑ card ∈ range L.half, ∑ lane ∈ range 32, L.adds t (X card i lane * X card j lane)
def totals (X : Wide F) (t : Slab) (i : ℕ) : F := ∑ card ∈ range L.half, ∑ lane ∈ range 32, L.adds t (X card i lane)
def values (X : Wide F) (t : Slab) (w : ℕ → ℕ → F) (card j1 j2 row : ℕ) : F :=
  ∑ a ∈ range t.A, ∑ lane ∈ range 32, w a lane * L.part X t card j1 a j2 row lane
/-- P holds of all entries of all tables. -/
def Entries (X : Wide F) (P : F → Prop) : Prop := ∀ t j1 j2 a, L.Has t j1 j2 a → ∀ card < L.cards, ∀ row < t.rows, ∀ lane < 32,
  P (L.part X t card j1 a j2 row lane)
/-- What step 5 leaves of a table: weights on G and T, and on (card, j1, j2) and (a, lane) for its row values. -/
structure Left (F : Type) where
  (t : Slab) (onSquares onTotals : F) (onChunk : (card j1 j2 : ℕ) → F) (w : (a lane : ℕ) → F)
def squares (all : List (Left F)) (g : Row F) : F := (all.map fun y => y.onSquares * L.adds y.t g).sum
def linear (all : List (Left F)) (card lane : ℕ) (g : Row F) : F := (all.map fun y => y.onTotals * L.adds y.t g +
  L.places y.t fun side j1 j2 a => y.onChunk (L.half * side + card) j1 j2 * y.w a lane * g side (y.t.number j1 j2 a)).sum
/-- a Q b and a l. -/
def Q (all : List (Left F)) (X : Wide F) (a b : ℕ → F) : F :=
  ∑ card ∈ range L.half, ∑ lane ∈ range 32, L.squares all (L.onRows a X card lane * L.onRows b X card lane)
def l (all : List (Left F)) (X : Wide F) (a : ℕ → F) : F :=
  ∑ card ∈ range L.half, ∑ lane ∈ range 32, L.linear all card lane (L.onRows a X card lane)
/-- u on (card, side, block, i) as a row. -/
def row (u : List ℕ → F) : Row F := fun side x => u [x % 512 / (512 / L.cards), side, x / 512, x % (512 / L.cards)]
end Layout

/-- A number for each syndrome. -/
abbrev Sums (F : Type) := (o : ℕ) → F
/-- The parity-check matrix with its signs, and the offsets. Of every 16 among the m syndromes the first are committed. -/
structure Checks (F : Type) where
  (m committed : ℕ) (K : (side x : ℕ) → Sums F) (d : Sums F)
namespace Checks
variable (C : Checks F) (L : Layout)
def Under (v : ℕ) (P : ℕ → Prop) : Prop := ∀ o < C.m, o % 16 < v → P o
/-- u A + weight x d. -/
def of (u : Row F) (weight : F) : Sums F := ∑ side ∈ range L.sides, ∑ x ∈ range L.numbers, u side x • C.K side x + weight • C.d
def Far (v d : ℕ) : Prop := ∀ u : Row F, L.But d (u · · = 0) → (C.Under v (C.of L u 0 · = 0)) → L.But 0 (u · · = 0)
def Fits (X : Wide F) (Y : (card row lane : ℕ) → Sums F) : Prop :=
  L.All fun card row lane => C.Under C.committed fun o => C.of L (X card row lane) 1 o = Y card row lane o
def Near (e : ℕ) (R : Wide F) (Y : ℕ → ℕ → ℕ → Sums F) : Prop := ∃ X, C.Fits L X Y ∧ L.Close e X R
/-- **The decoded matrix**, or the reference if there is none. -/
def decoded (e : ℕ) (R : Wide F) (Y : ℕ → ℕ → ℕ → Sums F) : Wide F := if h : C.Near L e R Y then h.choose else R
end Checks
def Small (R : ℤ) (x : F) : Prop := ∃ n : ℤ, -R ≤ n ∧ n ≤ R ∧ x = n
def Bit (x : F) : Prop := x = 0 ∨ x = 1
end Readable.Direct
