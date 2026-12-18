-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Filed
/- What a class's layout says of the committed rows u, in numbers: its lines, and what its tensors read. -/
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
def box {R} [AddCommMonoid R] : List ℕ → (List ℕ → R) → R
  | [], f => f []
  | n :: ns, f => ∑ i ∈ range n, box ns fun is => f (i :: is)
/-- Numbers base + the sum of weight x digit, for digits (weight, count) under masks (column, step, digit). -/
structure Live where
  (base : ℕ) (axes : List (ℕ × ℕ)) (masks : List (ℕ × ℕ × ℕ))
/-- Rows of tiles. A tensor has the bits of its tiles' numbers, the live ones, and perhaps a range. -/
structure Yard where
  (tree each first rows tile hot number bits : ℕ) (shapes : List (ℕ × Live × Option (ℤ × ℤ)))
structure Book where
  (words count bits blank : ℕ) (members : List Live)
inductive Rule
  | bits (c n : ℕ) | first (c n : ℕ) | after (c n : ℕ) | within (part whole : ℕ) | range (c n : ℕ) (lo hi : ℤ) | places (row c n : ℕ) (lo hi : ℤ)
deriving DecidableEq
structure Survey where
  (row : ℕ) (masks : List (ℕ × ℕ)) (yards : List Yard) (books : List Book) (rules : List Rule)
inductive Num | digit (j : ℕ) | num (c : ℕ) | add (a b : Num) | mul (c : ℕ) (a : Num) | div (a : Num) (c : ℕ) | mod (a : Num) (c : ℕ)
def Num.val (is : List ℕ) : Num → ℕ
  | digit j => is.getD j 0 | num c => c | add a b => a.val is + b.val is | mul c a => c * a.val is
  | div a c => a.val is / c | mod a c => a.val is % c
/-- An entry of the rows, or of a tensor in tiles. -/
inductive Where | «at» (column row : Num) | tiled (Y : Yard) (n bits : ℕ) (card place word : Num)
/-- A tensor on digits in groups: under masks, a sum of entries, each with a factor and perhaps only at one index. -/
structure Sight where
  (n : Nm) (groups : List (List ℕ)) (masks : List Num) (parts : List (ℕ × Option (Num × ℕ) × Where))
def Yard.high (Y : Yard) : ℕ := 2 ^ 16 / 2 ^ Y.tile
def Yard.tiles (Y : Yard) : ℕ := Y.rows * Y.high

/-! ## Meanings -/
noncomputable section
variable {p : ℕ} (row : ℕ) (u : List ℕ → ZMod p)
def Between (lo hi : ℤ) (x : ZMod p) : Prop := ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ x = n
def Live.sum (x : Live) (g : ℕ → ZMod p) : ZMod p := box (x.axes.map (·.2)) fun is =>
  (x.masks.map fun m => u [m.1 + m.2.1 * is.getD m.2.2 0, row]).prod * g (x.base + (x.axes.zipWith (·.1 * ·) is).sum)
namespace Yard
variable (Y : Yard)
def hotAt (n t : ℕ) : ZMod p := u [Y.hot + (Y.tiles * n + t), row]
def digit (b e t : ℕ) : ZMod p := u [Y.number + (Y.tiles * (2 * b + e) + t), row]
def holds (n bits y t : ℕ) : ZMod p := Y.hotAt row u n t * ∏ b ∈ range bits, Y.digit row u b (y / 2 ^ b % 2) t
def cell (t card low e : ℕ) : ZMod p := let r := Y.first + t / Y.high
  u [2 ^ 25 * card + 512 * (2 ^ Y.tile * (t % Y.high) + low) + e, Y.tree + 8 * (r % Y.each) + r / Y.each]
structure Holds : Prop where
  hot : ∀ t < Y.tiles, ∀ n < Y.shapes.length, IsIdempotentElem (Y.hotAt row u n t)
  any : ∀ t < Y.tiles, IsIdempotentElem (∑ n ∈ range Y.shapes.length, Y.hotAt row u n t)
  digit : ∀ t < Y.tiles, ∀ b < Y.bits, ∀ e < 2, IsIdempotentElem (Y.digit row u b e t)
  pair : ∀ t < Y.tiles, ∀ b < Y.bits,
    Y.digit row u b 0 t + Y.digit row u b 1 t + (Y.shapes.mapIdx fun n x => if b < x.1 then Y.hotAt row u n t else 0).sum = 2
  counted : ∀ n x, Y.shapes[n]? = some x → ∀ y < 2 ^ x.1, ∑ t ∈ range Y.tiles, Y.holds row u n x.1 y t = x.2.1.sum row u (if y = · then 1 else 0)
  ranged : ∀ n x, Y.shapes[n]? = some x → ∀ r ∈ x.2.2, ∀ t < Y.tiles, Y.hotAt row u n t = 1 →
    ∀ card < 8, ∀ low < 2 ^ Y.tile, ∀ e < 512, Between r.1 r.2 (Y.cell u t card low e)
end Yard
structure Book.Holds (G : Book) : Prop where
  pair : ∀ i < G.count * G.bits, u [G.words + 2 * i, row] + u [G.words + (2 * i + 1), row] = 1
  counted : ∀ y < 2 ^ G.bits, ∑ t ∈ range G.count, ∏ b ∈ range G.bits, u [G.words + (2 * (G.bits * t + b) + y / 2 ^ b % 2), row] =
    (G.members.map (·.sum row u (if y = · then 1 else 0))).sum + if y = G.blank then G.count - (G.members.map (·.sum row u 1)).sum else 0
def Rule.Holds : Rule → Prop
  | bits c n => ∀ i < n, IsIdempotentElem (u [c + i, row])
  | first c n => ∀ i < n, u [c + i, row] * u [c, row] = u [c + i, row]
  | after c n => ∀ i < n, u [c + 1 + i, row] * u [c + i, row] = u [c + 1 + i, row]
  | within a b => u [a, row] * u [b, row] = u [a, row]
  | range c n lo hi => ∀ i < n, Between lo hi (u [c + i, row])
  | places r c n lo hi => ∀ card < 8, ∀ i < n, ∀ e < 512, Between lo hi (u [2 ^ 25 * card + 512 * (c + i) + e, r])
def Survey.Runs (S : Survey) : Prop := ∀ m ∈ S.masks, ∃ k, ∀ i < m.2, u [m.1 + i, S.row] = if i < k then 1 else 0
def Survey.Holds (S : Survey) : Prop :=
  (∀ Y ∈ S.yards, Y.Holds S.row u) ∧ (∀ G ∈ S.books, G.Holds S.row u) ∧ ∀ x ∈ S.rules, x.Holds S.row u
def Where.val (is : List ℕ) : Where → ZMod p
  | «at» c r => u [c.val is, r.val is]
  | tiled Y n bits card place word => ∑ t ∈ range Y.tiles,
    Y.holds row u n bits (place.val is / 2 ^ Y.tile) t * Y.cell u t (card.val is) (place.val is % 2 ^ Y.tile) (word.val is)
/-- The index of each group. -/
def spelt : List (List ℕ) → List ℕ → List ℕ
  | [], _ => []
  | g :: l, is => (is.zip g).foldl (fun high d => d.2 * high + d.1) 0 :: spelt l (is.drop g.length)
open scoped Classical in
def Sight.Holds (x : Sight) (w : List ℕ → ZMod p) : Prop := ∀ is, List.Forall₂ (· < ·) is x.groups.flatten →
  w (spelt x.groups is) = if ∀ m ∈ x.masks, u [m.val is, row] = 1 then
    (x.parts.map fun q : ℕ × _ × Where => if ∀ z ∈ q.2.1, z.1.val is = z.2 then (q.1 : ZMod p) * q.2.2.val row u is else 0).sum else 0
end
end KL.Lots
