-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What tensors in tiles and claims on them mean, given the rows u on (column, row) and the words. -/
import Direct.Twins.Sheet
noncomputable section
namespace Readable
open Direct Finset
variable [Setting]
local notation "c" => Setting.parameters.cards
namespace Area
variable (x : Area)
def hot (s t : ℕ) : F := wordOf s!"{x.name}/tensor" (x.tiles * s + t)
def digit (b e t : ℕ) : F := wordOf s!"{x.name}/number" (x.tiles * (2 * b + e) + t)
/-- 1 if tile t has the number y of tensor n, which has so many bits. -/
def holds (bits n y t : ℕ) : F := x.hot ((x.tensors.map (·.2)).idxOf n) t * ∏ b ∈ range (bits - x.tile), x.digit b (y / 2 ^ b % 2) t
/-- Place p of that tensor, among the places R on (row, place). -/
def entry (R : ℕ → ℕ → F) (bits n p : ℕ) : F := let high := x.places / 2 ^ x.tile
  if x.tile = 0 then let i := (x.starts.1.lookup n).get! + p; R (x.first + i / x.places) (i % x.places)
  else ∑ t ∈ range x.tiles, x.holds bits n (p / 2 ^ x.tile) t * R (x.first + t / high) (2 ^ x.tile * (t % high) + p % 2 ^ x.tile)
/-- Labels are 1 past their tensor's bits. -/
def Padded : Prop := 0 < x.tile → ∀ q ∈ x.tensors.zipIdx, ∀ t < x.tiles, ∀ b < x.bits - x.tile, q.1.1 - x.tile ≤ b → ∀ e < 2,
  x.hot q.2 t * x.digit b e t = x.hot q.2 t
omit [Setting] in
structure Fits (rows : ℕ) : Prop where
  (room : x.first + x.rows ≤ rows) (places : x.places = 2 ^ log2 x.places) (tile : 2 ^ x.tile ∣ x.places)
  (bits : ∀ q ∈ x.tensors, x.tile ≤ q.1) (starts : x.tile = 0 → x.starts.2 ≤ x.rows * x.places)
end Area
abbrev Tiles := ℕ × ℕ × ℕ × List Area
namespace Tiles
variable (k : Tiles) (u : Values)
/-- Word e of a place in a row of a card's runs, each of 2 ^ 28 / c words. -/
def cell (card row place e : ℕ) : F := u [2 ^ 28 / c * card + 512 * place + e, k.2.1 + c * (row % k.2.2.1) + row / k.2.2.1]
/-- Place p of tensor n. -/
def read (R : ℕ → ℕ → F) (n p : ℕ) : F := (k.2.2.2.map fun x => ((x.tensors.filter (·.2 = n)).map (x.entry R ·.1 n p)).sum).sum
def tile (n card p e : ℕ) : F := k.read (k.cell u card · · e) n p
def Fits : Prop := (∀ x ∈ k.2.2.2, x.Fits (c * k.2.2.1) ∧ c * (512 * x.places) = 2 ^ 28) ∧ (k.2.2.2.flatMap (·.tensors.map (·.2))).Nodup
end Tiles
namespace Summand.V
variable (S : Summand.V)
/-- The index on all axes from the k-th on. -/
def number (k : ℕ) (l : List ℕ) : ℕ := digits.V ((l.zip (S.dims.map (·.size))).drop k)
def byPlace (M : ℕ → ℕ → ℕ → F) : Values := fun l => M l[0]! l[1]! (S.number 2 l)
def byNumber (M : ℕ → ℕ → F) : Values := fun l => M l[0]! (S.number 1 l)
/-- One secret on the card, if at all, and on axes of these sizes. -/
def Dense (byCard : Bool) (sizes : List ℕ) : Prop := S.byCard = byCard ∧ S.lanes = none ∧ S.unknown = [(List.range S.dims.length, 1)] ∧
  ∃ first, S.dims = [⟨c, first⟩].take byCard.toNat ++ stacked sizes
def Cubic (byCard : Bool) (bits : ℕ) : Prop := ∃ l : List ℕ, l.sum = bits ∧ S.Dense byCard (l.map (2 ^ ·))
def Rowed (rows places : ℕ) : Prop := S.Dense true [rows, places] ∨ ∃ high low, places = high * 2 ^ low ∧ S.Dense true [rows, high, 2 ^ low]
/-- The indices of the first known operand. -/
def front (l : List ℕ) : List ℕ := S.known.head!.1.map (l[·]!)
end Summand.V
namespace TileClaim.V
variable (x : TileClaim.V) (u : Values)
/-- What follows the sum-check over columns, with operands by the word. -/
def later : List (Summand.V × (ℕ → Values)) := (x.places.map fun q => (q.2, fun e => q.2.byNumber (Tiles.tile x.place u q.1 · · e))) ++
  x.rows.map fun q => (q.2, fun e => q.2.byPlace fun card row place => Tiles.cell x.place u card (q.1 + row) place e)
def meets (card high : ℕ) (l : List ℕ) : F :=
  if (x.byCard → l.head! = card) ∧ digits.V (x.above.map fun q => (l[q.1]!, q.2.2)) = high then 1 else 0
/-- The operand over columns. -/
def operand : Values := fun is => let a := x.columns.number x.byCard.toNat is
  ((x.later u).map fun q => q.1.value fun _ l => x.meets is.head! (a / 512) (q.1.front l) * q.2 (a % 512) l).sum
def worth : F := x.columns.value fun _ => x.operand u
structure Fits : Prop where
  above : ∃ l : List ℕ, x.columns.Cubic x.byCard (l.sum + 9) ∧ x.above.map (·.2) = (stacked (l.map (2 ^ ·)) 9).map fun d => (d.first, d.size)
  places : ∀ q ∈ x.places, ∃ y ∈ x.place.2.2.2, ∃ bits, (bits, q.1) ∈ y.tensors ∧ q.2.Cubic true bits
  rows : ∀ q ∈ x.rows, ∃ y ∈ x.place.2.2.2, ∃ n, q.1 + n ≤ c * x.place.2.2.1 ∧ q.2.Rowed n y.places
  front : ∀ q ∈ x.places ++ x.rows, q.2.known ≠ [] ∧ ∀ l, InBox l (q.2.dims.map (·.size)) →
    (x.byCard → (q.2.front l).head! < c) ∧ ∀ a ∈ x.above, (q.2.front l)[a.1]! < a.2.2
end TileClaim.V
end Readable
