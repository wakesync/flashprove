-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryTiles.lean: the pieces of attention by chunks, their tiles and the public maps. -/
import KL.Every
import KL.TenRules
namespace KL.Every
open Finset Spec Ints
open Nemotron (tok each Axis.key Axis.keyspan)
/-- A map from rows to columns. -/
structure Map where
  (name : Nm) (rows columns : ℕ) (target : ℕ → ℕ)
def Map.datum (q : Map) : Nm × List ℕ × (List ℕ → ℤ) := (q.name, [q.rows - 1, q.columns - 1], fun l => if l.getD 1 0 = q.target (l.headD 0) then 1 else 0)

/-- The batch, whose slots hold a whole request, and the spans of a chunk. The pieces leave out the first chunks, or have the first alone. -/
structure Site where
  B : Batch
  spans : ℕ
  skip : ℕ := 0
  first : Bool := false
/-- A range of chunks on their own keys, or of pairs of a chunk and an earlier one in its run of so many chunks. -/
structure Piece where
  own : Bool
  (first count run : ℕ)
deriving DecidableEq, Inhabited
def cutAt (own : Bool) (run : ℕ) (ends : List ℕ) (start := 0) : List Piece := (start :: ends).zipWith (fun a b => ⟨own, a, b - a, run⟩) ends
def Piece.lead : Piece := ⟨true, 0, 1, 1⟩
def Piece.code (q : Piece) : ℕ := Nat.pair (2 * q.run + q.own.toNat) (Nat.pair q.first q.count)
@[simps] def Piece.entry (q : Piece) : Var := ⟨q.count - 1, 81⟩
/-- Pairs (s, k) with k ≤ s, by rows. -/
def corner (j : ℕ) : ℕ × ℕ := let s := ((8 * j + 1).sqrt - 1) / 2; (s, j - s * (s + 1) / 2)
def pairs (run : ℕ) : ℕ := run * (run - 1) / 2
def pairAt (run j : ℕ) : ℕ × ℕ := let c := corner (j % pairs run); let a := run * (j / pairs run); (a + (c.1 + 1), a + c.2)
/-- The chunks of an entry's queries and keys. -/
def Piece.chunks (q : Piece) (u : ℕ) : ℕ × ℕ := let j := q.first + u; if q.own then (j, j) else pairAt q.run j
namespace Site
variable (Z : Site) (q : Piece) (own : Bool)
def chunks : ℕ := Z.B.spans / Z.spans
/-- The chunks that are left out, as one. -/
def lead : Site := { B := Z.B, spans := Z.spans * Z.skip, first := true }
def stop : ℕ := if Z.first then 1 else Z.chunks
/-- A chunk lies on so many of the eight cards, if the request lies on all. Else the maps go by spans. -/
def parts : ℕ := if Z.B.cards = 1 then max 1 (8 / Z.chunks) else Z.spans
def ok : Prop := (0 < Z.B.cards ∧ Z.B.cards ≤ 8) ∧ 0 < Z.B.slots ∧ Z.B.packed = false ∧ 0 < Z.spans ∧ Z.spans ≤ 256 ∧ Z.spans ∣ Z.B.spans ∧ 48 < Z.B.spans ∧ Z.chunks ≤ 256 ∧ Z.parts ∣ Z.spans ∧ Z.B.spans ≤ 2 ^ 14
instance : Decidable Z.ok := by unfold ok; infer_instance
@[simps] def tile : Var := ⟨(if own then Z.spans * (Z.spans + 1) / 2 else Z.spans * Z.spans) - 1, 19⟩
@[simps] def row : Var := ⟨Z.spans - 1, 91⟩
@[simps] def column : Var := ⟨Z.spans - 1, 92⟩
def cards : ℕ := if Z.B.cards = 1 ∧ 8 ∣ Z.chunks * Z.parts then 8 else 1
@[simps] def home : Var := ⟨Z.cards - 1, 84⟩
@[simps] def high : Var := ⟨Z.chunks * Z.parts / Z.cards - 1, 85⟩
@[simps] def part : Var := ⟨Z.parts - 1, 86⟩
@[simps] def inPart : Var := ⟨Z.spans / Z.parts - 1, 87⟩
/-- The spans of a tile's queries and keys, in their chunks. -/
def spot (j : ℕ) : ℕ × ℕ := if own then corner j else (j % Z.spans, j / Z.spans)
def mapAt (layer : ℕ) (key : String) (source target : List Var) : Ex := .leaf ⟨.data, layer, key⟩ [.on source, .on target]
def both : Ex := if own then mapAt Z.first.toNat "near/row" [Z.tile own] [Z.row] * mapAt Z.first.toNat "near/both" [Z.tile own] [Z.column] else .tie (var (Z.tile own)) (radix [Z.column, Z.row])
def inRow : Ex := if own then mapAt Z.first.toNat "near/row" [Z.tile own] [Z.row] else .sum Z.column (Z.both own)
def later : Ex := .leaf ⟨.data, Z.first.toNat, "near/diagonal"⟩ (each [Z.tile true]) * datum "upper" [pos, Axis.key]
/-- From an entry and a part of its chunk to that part of the request. -/
def toParts (key : String) (c : ℕ → ℕ) : Map := ⟨⟨.data, 2 * q.code + Z.first.toNat, key⟩, q.count * Z.parts, Z.chunks * Z.parts, fun j => Z.parts * c (j / Z.parts) + j % Z.parts⟩
/-- The span of the request at an entry and a span of its chunk c. -/
def placed (key : String) (c : ℕ → ℕ) (inner outer : Var) : Ex := if Z.first ∧ q.count = 1 then .tie (var outer) (KL.shift (Z.spans * c 0) inner) else ((if q.count * Z.parts = 1 then .tie (radix [Z.home, Z.high]) (num (c 0)) else mapAt (2 * q.code + Z.first.toNat) key [q.entry, Z.part] [Z.home, Z.high]) *
  (.tie (var inner) (radix [Z.part, Z.inPart]) * .tie (var outer) (radix [Z.home, Z.high, Z.inPart]))).sums [Z.part, Z.home, Z.high, Z.inPart]
def rows : Ex := Z.placed q "far/row" (q.chunks · |>.1) Z.row Z.B.span
def columns : Ex := Z.placed q "far/column" (q.chunks · |>.2) Z.column (Axis.keyspan Z.B)
/-- 2 ^ f on the rows of a run's first chunk and of those left out, else 1. -/
def coarser (run f : ℕ) : Ex := .leaf ⟨.data, run.pair f, "coarser"⟩ (each [Z.B.span, pos])
def maps (pieces : List Piece) : List Map := let n := (Z.tile true).top + 1
  ⟨⟨.data, Z.first.toNat, "near/row"⟩, n, Z.spans, fun j => (corner j).1⟩ :: ⟨⟨.data, Z.first.toNat, "near/both"⟩, n, Z.spans, fun j => (corner j).2⟩ :: pieces.flatMap fun q =>
    if q.count * Z.parts = 1 ∨ Z.first ∧ q.count = 1 then [] else [Z.toParts q "far/row" (q.chunks · |>.1), Z.toParts q "far/column" (q.chunks · |>.2)]
def small (pieces : List Piece) : Data := [(⟨.data, Z.first.toNat, "near/diagonal"⟩, tops [Z.tile true], fun l => if (corner (l.headD 0)).1 = (corner (l.headD 0)).2 then 1 else 0),
  (⟨.data, 0, "upper"⟩, [31, 31], fun l => if l.getD 0 0 < l.getD 1 0 then 1 else 0)] ++
  if Z.first then [] else (pieces.map (·.run)).dedup.flatMap fun run => (List.range 9).map fun f => (⟨.data, run.pair f, "coarser"⟩, tops [Z.B.span, pos], fun l => if l.headD 0 / Z.spans < Z.skip ∨ l.headD 0 / Z.spans % run = 0 then 2 ^ f else 1)
def data (pieces : List Piece) : Data := Z.small pieces ++ (Z.maps pieces).map (·.datum)
/-- The ends cut the entries from start to n into pieces that aren't empty. -/
def cuts (n : ℕ) (ends : List ℕ) (start := 0) : Bool := (start :: ends).IsChain (· < ·) ∧ (start :: ends).getLast? = some n
/-- The entries are the chunks from skip to stop, and their pairs within runs of K chunks, each once. -/
structure Cover (K : ℕ) (pieces : List Piece) : Prop where
  ok : Z.ok
  entry : ∀ q ∈ pieces, 0 < q.count ∧ (q.run = K ∧ (q.own ∨ 1 < K)) ∧ ∀ u < q.count, let c := q.chunks u; c.1 < Z.chunks ∧ (if q.own then c.2 = c.1 else c.2 < c.1) ∧ K * (c.1 / K) ≤ c.2
  onto : ∀ c < Z.chunks, ∀ j ≤ c, K * (c / K) ≤ j → Z.skip ≤ c ∧ c < Z.stop → ∃ q ∈ pieces.zipIdx, ∃ u < q.1.count, q.1.chunks u = (c, j)
  sum : ∀ c < Z.chunks, ∀ f : ℕ → ℤ, (pieces.map fun q => ∑ u ∈ range q.count, if (q.chunks u).1 = c then f (q.chunks u).2 else 0).sum = if Z.skip ≤ c ∧ c < Z.stop then ∑ j ∈ range (c % K + 1), f (K * (c / K) + j) else 0
  run : K ∣ Z.chunks
  inside : ∀ q ∈ pieces, ∀ u < q.count, Z.skip ≤ (q.chunks u).1 ∧ (q.chunks u).1 < Z.stop
/-- What the maps come to. -/
structure Reads (W : World) (q : Piece) : Prop where
  both : ∀ e, Ok e → (Z.both q.own).val W e = if Z.spot q.own (e (Z.tile q.own)) = (e Z.row, e Z.column) then 1 else 0
  inRow : ∀ e, Ok e → (Z.inRow q.own).val W e = if (Z.spot q.own (e (Z.tile q.own))).1 = e Z.row then 1 else 0
  later : ∀ e, Ok e → Z.later.val W e = if (corner (e (Z.tile true))).1 = (corner (e (Z.tile true))).2 ∧ e pos < e Axis.key then 1 else 0
  rows : ∀ e, Ok e → (Z.rows q).val W e = if e Z.B.span = Z.spans * (q.chunks (e q.entry)).1 + e Z.row then 1 else 0
  columns : ∀ e, Ok e → (Z.columns q).val W e = if e (Axis.keyspan Z.B) = Z.spans * (q.chunks (e q.entry)).2 + e Z.column then 1 else 0
  coarser : ∀ f ≤ 8, ∀ e, Ok e → Z.first = false → (Z.coarser q.run f).val W e = if e Z.B.span / Z.spans < Z.skip ∨ e Z.B.span / Z.spans % q.run = 0 then 2 ^ f else 1
end Site
end KL.Every
