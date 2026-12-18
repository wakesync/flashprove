-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What matrices, signs and deferred terms mean, on plain values. -/
import Protocol.Index
import KL.KindPlanes
noncomputable section
namespace Readable
open KL
variable {R : Type} [CommRing R]
namespace Matrix
variable (A : Matrix)
/-- One side, as the fixed string deals it. -/
def side (string : Raw) (s : ℕ) : Run.Side := A.kind.draw (Run.bytesOf (string (matrices.idxOf A))) s
/-- **The matrix**: side s, place x, syndrome o. -/
def entry (string : Raw) (s x o : ℕ) : ℤ := let z := A.side string s; Run.entryK A.places z.A z.B z.C x o
/-- The syndrome e of block b in half h of dealing j. -/
def syndrome (j h b e : ℕ) : ℕ := (A.sums.take j).sum + 16 * (A.sums[j]! / 32 * h + b) + e
/-- The product of weights on (half, dealing, block, syndrome in it) with a vector on syndromes. -/
def dot (W : List ℕ → R) (y : ℕ → R) : R :=
  ∑ j ∈ .range 3, ∑ h ∈ .range 2, ∑ b ∈ .range (A.sums[j]! / 32), ∑ e ∈ .range 16, W [h, j, b, e] * y (A.syndrome j h b e)
/-- What closeIndex and pickMatrix require of sizes. -/
def Fits (cards : ℕ) : Prop := A.kind.shape.ok ∧ A.dealings.length = 3 ∧ cards ∣ block ∧ cards * period ∣ A.places ∧
  block ∣ 2 ^ A.dealings[0]!.1 ∧ (∀ q ∈ A.dealings, 2 ^ q.1 * cards ∣ A.places) ∧ ∀ n ∈ A.sums, 32 ∣ n
instance (cards) : Decidable (A.Fits cards) := by unfold Fits; infer_instance
theorem listed_fit : ∀ A ∈ matrices, A.Fits 8 := by decide +kernel
end Matrix
/-- The place that a card has in a column. -/
def placeAt (cards card column : ℕ) : ℕ := let run := block / cards; block * (column / run) + run * card + column % run
/-- The sign of a place, from the committed signs on (card, i). -/
def signAt (cards : ℕ) (σ : List ℕ → R) (x : ℕ) : R := let run := block / cards
  σ [x % block / run, (run * (x / block) + x % run) % period]
/-- **The matrix of a stage**, with signs on its rows. -/
def Matrix.signed (A : Matrix) (string : Raw) (cards : ℕ) (σ : List ℕ → R) (s x o : ℕ) : R := signAt cards σ x * A.entry string s x o
def SquareToOne (cards : ℕ) (σ : List ℕ → R) : Prop := ∀ card < cards, ∀ i < period, σ [card, i] ^ 2 = 1
/-- **The value of a deferred term.** -/
def Matrix.term (A : Matrix) (string : Raw) (cards : ℕ) (σ : List ℕ → R) (sides : ℕ) (a W : List ℕ → R) : R :=
  ∑ s ∈ .range sides, ∑ card ∈ .range cards, ∑ column ∈ .range (A.places / cards),
    a [s, card, column] * A.dot W (A.signed string cards σ s (placeAt cards card column))
/-- The syndrome that has the number q among the committed ones of side s; v of a block are committed. -/
def Matrix.committedAt (A : Matrix) (v sides s q : ℕ) : ℕ :=
  let j := ((List.range 3).filter fun j => (A.sums.take (j + 1)).sum / 16 * v / sides ≤ q).length
  let i := A.sums[j]! / 16 * v / sides * s + (q - (A.sums.take j).sum / 16 * v / sides)
  (A.sums.take j).sum + 16 * (i / v) + i % v

/-! ## The planes -/
def _root_.KL.Run.Deal.sign (D : Run.Deal) (x : ℕ) : ℤ := 1 - 2 * (D.sl x % 2 : ℕ)
def _root_.KL.Run.Deal.cube (D : Run.Deal) (x : ℕ) : ℕ := D.sl x / 2 / 2 ^ D.k
/-- What place x adds to the first sum q of its cube. -/
def _root_.KL.Run.Deal.share (D : Run.Deal) (x q : ℕ) : ℤ := if Run.inHalf D.k (D.sl x / 2 % 2 ^ D.k) q then D.sign x else 0
def _root_.KL.Run.Deal.letterOf (D : Run.Deal) (f l : ℕ) : ℤ := (D.letter.get! (16 * f + l)).toNat - D.half
def _root_.KL.Run.Deal.blockOf (D : Run.Deal) (f : ℕ) : ℕ := (D.block.getD f 0).toNat
/-- The rows from first on have a source's values, and one-hots of its cell's digits and of its part. -/
structure Gather.Spells (g : Gather) (first : ℕ) (plane : ℕ → R) (value : ℕ → ℤ) (cell part : ℕ) : Prop where
  values : ∀ v < g.values, plane (first + v) = value v
  digits : ∀ i < g.bits.length, ∀ v < 2 ^ g.bits[i]!, plane (first + (g.runs.take (i + 1)).sum + v) =
    if cell / 2 ^ (g.bits.take i).sum % 2 ^ g.bits[i]! = v then 1 else 0
  part : ∀ v < g.parts, plane (first + g.runs.dropLast.sum + v) = if part = v then 1 else 0
/-- **What the four tensors of a side hold**, on (card, row, column): T 0 by place, and T (1 + j) by first sum of dealing j. -/
structure Matrix.PlanesOf (A : Matrix) (string : Raw) (cards s : ℕ) (T : ℕ → List ℕ → R) : Prop where
  signs : ∀ card < cards, ∀ column < A.places / cards,
    T 0 [card, 1, column] = ((A.side string s).deal 0).sign (placeAt cards card column)
  cubes : ∀ j ∈ [1, 2], ∀ card < cards, ∀ column < A.places / cards,
    let D := (A.side string s).deal j; let x := placeAt cards card column
    (A.gathers cards)[j]!.1.Spells (A.rows cards)[j]! (T 0 [card, ·, column]) (D.share x) (D.cube x / cards) (D.cube x % cards)
  mixes : ∀ j < 3, ∀ card < cards, ∀ c < (A.gathers cards)[j]!.1.cells, ∀ q < 16,
    let D := (A.side string s).deal j; let f := (D.k + 1) * (cards * c + card) + q; let mix := (A.gathers cards)[j]!.2
    q ≤ D.k → mix.Spells 0 (T (1 + j) [card, ·, 16 * c + q]) (D.letterOf f) (D.blockOf f % mix.cells) (D.blockOf f / mix.cells)
  blank : ∀ j < 3, ∀ card < cards, ∀ c < (A.gathers cards)[j]!.1.cells, ∀ q < 16, ((A.side string s).deal j).k < q →
    ∀ row < (A.gathers cards)[j]!.2.planes, T (1 + j) [card, row, 16 * c + q] = 0
end Readable
