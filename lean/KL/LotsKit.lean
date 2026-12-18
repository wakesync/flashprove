-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsKit.lean: masks by their places, tiles and pages with their labels, as terms. -/
import KL.BridgeEstates
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge

/-- What the format says of masks and switches: runs of ones, those that are never empty, and which first entry calls for which. -/
structure Laws where
  (runs : List (Nm × ℕ)) (ones : List Nm) (needs : List (Nm × Nm))
def Laws.Hold (A : Laws) (W : World) : Prop := (∀ q ∈ A.runs, ∃ k, ∀ i ≤ q.2, W q.1 [i] = if i < k then 1 else 0) ∧ (∀ n ∈ A.ones, W n [0] = 1) ∧ ∀ q ∈ A.needs, W q.1 [0] = 1 → W q.2 [0] = 1
/-- With the rules a = a b on single entries. -/
def Laws.more (A : Laws) (once : Rules) : Laws := { A with needs := A.needs ++ (absorbers once).filterMap fun q => if q.2.1.map Ix.top = [0] ∧ q.2.2.2.map Ix.top = [0] then some (q.1, q.2.2.1) else none }
/-- How many of the entries first, first + step, … are 1; without a mask, all. -/
structure Count where
  (mask : Option Nm) (first step top : ℕ)
deriving DecidableEq
def Count.of (x : Count) (W : World) : ℕ := (List.range (x.top + 1)).countP fun i => x.mask.all (W · [x.first + x.step * i] = 1)
/-- **What the layout has room for**: the products add up to at most so many tiles or pages. -/
structure Demand where
  (most : ℕ) (terms : List (List Count))
def Demand.Met (d : Demand) (W : World) : Prop := (d.terms.map fun t => (t.map (·.of W)).prod).sum ≤ d.most

/-! ## Masks -/
structure Mark where
  (c top : ℕ) (n : Nm) (next : List ℕ) (item : ℕ)
deriving DecidableEq
structure Marks where
  (row : ℕ) (all : Array Mark) (ones : List ℕ)
namespace Marks
variable (M : Marks)
def seek (x : ℕ) : ℕ → ℕ → ℕ | 0, i => i | n + 1, i => seek x n (if M.all[i + 2 ^ n]?.any (·.c ≤ x) then i + 2 ^ n else i)
def find (a : Aff) : Option Mark := M.all[M.seek a.c 16 0]?.filter fun g => g.c ≤ a.c ∧ a.most ≤ g.c + g.top
def word (a : Aff) : Factor := (.leaf wts, [a, num M.row])
def mark : Factor → Option (Aff × Mark) | (.leaf _, [a, b]) => if b = num M.row then (M.find a).map (a, ·) else none | _ => none
def leads (z : ℕ) : ℕ → ℕ → Bool | 0, c => c = z | n + 1, c => c = z ∨ (M.find (num c)).any fun g => g.c = c ∧ g.next.any (leads z n)
/-- If the factors are 1, so is f. -/
def implied (fs : List Factor) (f : Factor) : Bool := (M.mark f).any fun (b, F) => (b.most = F.c ∧ M.ones.any (M.leads F.c 4)) ∨ fs.any fun g => (M.mark g).any fun (a, G) =>
  G = F ∧ b.c ≤ a.c ∧ (∀ v ∈ b.vars, b.weight v ≤ a.weight v) ∨ b.most = F.c ∧ M.leads F.c 4 G.c
def absorb (done : List Factor) : List Factor → List Factor | [] => done | f :: l => absorb (if M.implied (done ++ l) f then done else f :: done) l
def rest (m : ℕ) (D : Defs) (ts : List Term) : List Term := (Eqn.opened guide m {} ⟨none, [], (thrice m D ⟨none, [], ts⟩).terms.map fun t => if ∀ i ∈ ids [t], i < far then { t with fs := M.absorb [] t.fs } else t⟩).terms
/-- Also value by value, on an axis that tiles don't divide. -/
def nil (m : ℕ) (D : Defs) (ts : List Term) : Bool := let r := M.rest m D ts
  r = [] ∨ ((r.flatMap fun t => (varsOf (t.fs.filter (·.1 = .tie 0))).filter fun v => v ∉ t.bound ∧ v.top < 64 ∧ v.top + 1 ≠ 2 ^ (v.top + 1).log2).take 1).any fun v =>
    ∀ i ≤ v.top, (Eqn.sub (update var v (num i)) ⟨none, [], r⟩).any (M.rest m {} ·.terms = [])
def Hold (w : List ℕ → ℤ) : Prop := (∀ g ∈ M.all.toList, (∃ k, ∀ i ≤ g.top, w [g.c + i, M.row] = if i < k then 1 else 0) ∧ ∀ c ∈ g.next, w [g.c, M.row] = 1 → w [c, M.row] = 1) ∧ ∀ c ∈ M.ones, w [c, M.row] = 1
end Marks
variable (M : Marks)

/-! ## Live numbers -/
/-- An axis of tiles, with the place and step of its mask. -/
structure Axis where
  (weight top : ℕ) (mask : Option (ℕ × ℕ))
structure Piece where
  (base : ℕ) (axes : List Axis)
def fresh (top j : ℕ) : Var := ⟨top, 2 ^ 55 + j⟩
namespace Piece
variable (s : Piece)
def named : List (Axis × Var) := s.axes.mapIdx fun j x => (x, fresh x.top (99 + j))
def vars : List Var := s.named.map (·.2)
def «at» : Aff := ⟨s.base, s.named.map fun q => (q.1.weight, q.2)⟩
def masks : List Factor := s.named.filterMap fun q => q.1.mask.map fun k => M.word ⟨k.1, [(k.2, q.2)]⟩
def fits (bits : ℕ) : Bool := s.at.most < 2 ^ bits ∧ (s.masks M).all (M.mark · ≠ none)
def counts : List Count := s.named.map fun q => (q.1.mask.bind fun k => (M.find ⟨k.1, [(k.2, q.2)]⟩).map fun g => ⟨g.n, k.1 - g.c, k.2, q.1.top⟩).getD ⟨none, 0, 0, q.1.top⟩
def live (y : Aff) : List Factor := (.tie 0, [y, s.at]) :: s.masks M
end Piece
def spelled (ds : List Aff) : Aff := ds.foldr (fun d a => d.add (a.scale 2)) (num 0)
def bitsOf (n : ℕ) : List Var := (List.range n).map fun k => fresh 1 (9 + k)
def zero (ts : List Term) : Said := (⟨none, [], ts⟩, 0, 0)

/-- Pages, each with the bits of its label. -/
structure Pages where
  (words count bits blank : ℕ) (pieces : List Piece)
namespace Pages
variable (G : Pages)
def lines : List Said := let y := var (fresh (2 ^ G.bits - 1) 0); let d := fresh (G.count - 1) 1; let j := fresh (G.count * G.bits - 1) 0; let xs := bitsOf G.bits; let b : Factor := (.tie 0, [y, num G.blank])
  [zero [one (M.word ⟨G.words, [(2, j)]⟩), one (M.word ⟨G.words + 1, [(2, j)]⟩), ⟨-1, [], []⟩],
   zero (⟨1, d :: xs, (.tie 0, [y, spelled (xs.map var)]) :: xs.mapIdx fun k x => M.word ⟨G.words + 2 * k, [(1, x), (2 * G.bits, d)]⟩⟩ :: one b (-G.count) :: G.pieces.flatMap fun s => [⟨-1, s.vars, s.live M y⟩, ⟨1, s.vars, b :: s.masks M⟩])]
def fits : Bool := (0 < G.count ∧ 0 < G.bits ∧ G.bits ≤ 64 ∧ G.blank < 2 ^ G.bits) ∧ G.pieces.all (·.fits M G.bits)
def demand : Demand := ⟨G.count, G.pieces.map (·.counts M)⟩
end Pages

/-- A tensor in tiles: the bits of a tile's number, the live numbers, and its rows beyond the committed word. -/
structure Tiled where
  (bits : ℕ) (piece : Piece) (base item : ℕ)
/-- Rows of tiles. The rows of a tree are dealt to eight cards. -/
structure Region where
  (tree each first rows span high hot number bits : ℕ) (shapes : List Tiled) (ranges : List (List ℕ × ℤ × ℤ))
namespace Region
variable (R : Region) (W : ℕ)
def tiles : ℕ := R.rows * R.high
def dealt (r : ℕ) : ℕ := R.tree + r / R.each + 8 * (r % R.each)
def hotAt (n tile : Aff) : Factor := M.word (((num R.hot).add (n.scale R.tiles)).add tile)
def numberAt (k d tile : Aff) : Factor := M.word (((num R.number).add (((k.scale 2).add d).scale R.tiles)).add tile)
def label (n : ℕ) (ds : List Aff) (tile : Aff) : List Factor := R.hotAt M (num n) tile :: ds.mapIdx fun k d => R.numberAt M (num k) d tile
def row : Var := fresh (R.rows - 1) 1
def along : Var := fresh (R.high - 1) 2
def tile : Aff := ⟨0, [(R.high, R.row), (1, R.along)]⟩
def deal : List Var := [fresh 7 3, fresh (R.each - 1) 4]
def entry (card inner : Aff) : List Factor := [(.tie 0, [shift R.first R.row, ⟨0, [(R.each, fresh 7 3), (1, fresh (R.each - 1) 4)]⟩]),
  (.leaf wts, [((card.scale W).add inner).add ⟨0, [(R.span, R.along)]⟩, ⟨R.tree, [(1, fresh 7 3), (8, fresh (R.each - 1) 4)]⟩])]
def lines : List Said := let t := fresh (R.tiles - 1) 1; let s j := fresh (R.shapes.length - 1) j; let k := var (fresh (R.bits - 1) 0); let d := fresh 1 2; let hot n := R.hotAt M (num n) (var t)
  zero [⟨1, [s 2, s 3], [R.hotAt M (var (s 2)) (var t), R.hotAt M (var (s 3)) (var t)]⟩, ⟨-1, [s 2], [R.hotAt M (var (s 2)) (var t)]⟩] ::
  zero (⟨1, [d], [R.numberAt M k (var d) (var t)]⟩ :: ⟨-2, [], []⟩ :: R.shapes.mapIdx fun n x => let b := fresh (x.bits - 1) 3; ⟨1, [b], [(.tie 0, [k, var b]), hot n]⟩) ::
  (R.shapes.mapIdx fun n x => let y := var (fresh (2 ^ x.bits - 1) 0); let xs := bitsOf x.bits
    zero [⟨1, t :: xs, (.tie 0, [y, spelled (xs.map var)]) :: R.label M n (xs.map var) (var t)⟩, ⟨-1, x.piece.vars, x.piece.live M y⟩] ::
    if x.bits < R.bits then [zero [⟨1, [], [hot n, R.numberAt M (shift x.bits (fresh (R.bits - x.bits - 1) 0)) (var d) (var t)]⟩, one (hot n) (-1)]] else []).flatten
def marked : List Said := R.ranges.map fun q => (⟨none, [], q.1.map fun n => ⟨1, R.deal, R.hotAt M (num n) R.tile :: R.entry W (var (fresh 7 5)) (var (fresh (R.span - 1) 6))⟩⟩, q.2)
def fits : Bool := (0 < R.rows ∧ 0 < R.high ∧ 0 < R.span ∧ R.span * R.high ≤ W ∧ R.first + R.rows ≤ 8 * R.each ∧ R.shapes ≠ [] ∧ R.bits ≤ 64) ∧ R.shapes.all fun x => 0 < x.bits ∧ x.bits ≤ R.bits ∧ x.piece.fits M x.bits
def demand : Demand := ⟨R.tiles, R.shapes.map (·.piece.counts M)⟩
end Region
end KL.Lots
