-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The parity-check matrices of the stages (spec/MATRIX.md). -/
import Protocol.Transcript
namespace Readable
open List

/-- Two stacked matrices, one for each side. A dealing (k, n) adds the places of a cube of 2 ^ k up in k + 1 first sums,
and mixes each n first sums into a block of 16 syndromes, under coefficients that take 'range' values round 0. -/
structure Matrix where
  places : ℕ
  dealings : List (ℕ × ℕ)
  range : ℕ
  /-- A query looks at one in g neighbouring places. For 16, 32, 64 a stage allows 1213, 2467, 4973 errors. -/
  g : ℕ
  /-- Of each 16 syndromes, the prover commits this many. Samples test the rest, the held ones. -/
  committed : ℕ
deriving DecidableEq, Inhabited
/-- The closed list. -/
def matrices : List Matrix := [
  ⟨2097152, [(9, 228), (8, 416), (8, 416)], 143, 16, 11⟩, ⟨2646016, [(9, 288), (9, 288), (8, 536)], 227, 16, 11⟩,
  ⟨2646016, [(9, 132), (9, 132), (8, 240)], 249, 32, 10⟩, ⟨4194304, [(9, 228), (9, 228), (9, 228)], 143, 32, 11⟩,
  ⟨4448256, [(10, 124), (9, 212), (9, 212)], 256, 32, 10⟩, ⟨5292032, [(9, 132), (9, 132), (8, 240)], 125, 64, 10⟩,
  ⟨7479296, [(10, 196), (10, 196), (10, 196)], 167, 32, 10⟩, ⟨8388608, [(10, 220), (10, 220), (10, 220)], 149, 32, 10⟩,
  ⟨8888320, [(10, 232), (10, 232), (10, 232)], 141, 32, 10⟩, ⟨9420800, [(10, 268), (10, 268), (10, 268)], 123, 32, 11⟩,
  ⟨11870208, [(10, 324), (10, 324), (10, 324)], 101, 32, 11⟩, ⟨13320192, [(10, 156), (10, 156), (10, 156)], 211, 64, 9⟩,
  ⟨15843328, [(10, 188), (10, 188), (10, 188)], 175, 64, 9⟩, ⟨16777216, [(10, 220), (10, 220), (10, 220)], 149, 64, 10⟩,
  ⟨17776640, [(10, 232), (10, 232), (10, 232)], 141, 64, 10⟩, ⟨19955712, [(10, 280), (10, 280), (10, 280)], 117, 64, 11⟩,
  ⟨21143552, [(10, 284), (10, 284), (10, 284)], 231, 64, 10⟩, ⟨21151744, [(10, 268), (11, 148), (10, 268)], 111, 64, 10⟩,
  ⟨22396928, [(10, 328), (10, 328), (10, 328)], 199, 64, 11⟩, ⟨23732224, [(10, 344), (10, 344), (10, 344)], 191, 64, 11⟩,
  ⟨25149440, [(10, 292), (11, 168), (11, 168)], 97, 64, 10⟩, ⟨26632192, [(10, 344), (10, 344), (10, 344)], 191, 64, 10⟩,
  ⟨26640384, [(10, 324), (11, 180), (11, 180)], 91, 64, 10⟩, ⟨28229632, [(10, 344), (11, 188), (11, 188)], 87, 64, 10⟩,
  ⟨33554432, [(10, 460), (10, 460), (10, 460)], 143, 64, 11⟩, ⟨37666816, [(10, 488), (11, 272), (11, 272)], 241, 64, 10⟩,
  ⟨44793856, [(10, 624), (10, 624), (10, 624)], 211, 64, 11⟩, ⟨53264384, [(10, 688), (10, 688), (10, 688)], 95, 64, 11⟩,
  ⟨67108864, [(10, 884), (10, 884), (10, 884)], 149, 64, 11⟩]
/-- The author picks a listed matrix that has room for these places. -/
def pickMatrix (places : ℕ) : P Matrix := do
  let [line] ← choice "matrix" | throw "matrix"
  let some A := matrices[line]? | throw "matrix"
  require (places ≤ A.places) "the matrix is too small"; pure A
/-- The running totals 0, a, a + b, ..., one for each entry. -/
def starts (sizes : List ℕ) (first := 0) : List ℕ := (sizes.scanl (· + ·) first).dropLast
namespace Matrix
variable (A : Matrix)
def firstSums (k : ℕ) : ℕ := (k + 1) * (A.places / 2 ^ k)
/-- The syndromes of each dealing. -/
def sums : List ℕ := A.dealings.map fun (k, n) => 16 * ceilDiv (A.firstSums k) n
def syndromes : ℕ := A.sums.sum
/-- A dealing's blocks lie in two halves, which are the sides' if a stage has two. The most blocks in a half: -/
def blocks : ℕ := A.sums.foldl max 0 / 32
/-- No column's entries add up to more, in absolute value. -/
def bound : ℕ := (A.dealings.map fun (k, n) => n * 2 ^ k).foldl max 0 * (A.range / 2)
/-- The bits of a syndrome, which fit for any bits at the places. -/
def width : ℕ := (A.bound / 2 + 2).size + 1
end Matrix
end Readable
