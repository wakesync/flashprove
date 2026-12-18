-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the held tables say of pairs: labels, weights, and the sums u and e (spec/LONG.md, section 2). -/
import Protocol.Chain.Plan
import Direct.World
import KL.FarLabels
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Model
local notation "𝔽" => Direct.F
/-- Rows and keys count (card, slot, position). -/
structure Pair where (layer head row key : ℕ)
/-- gate is 1 at a pair that exists, and d has its distance for each push. Both are polynomials in the tables' bits. -/
structure Pairs where
  (gate : Pair → 𝔽) (d : Pair → ℕ → 𝔽)
  /-- What the link has for gate x d, and for the gate of later keys. -/
  (gated : Pair → ℕ → 𝔽) (late : Pair → 𝔽)
variable [M : Far]
abbrev pushOf (i : ℕ) : KL.Far.Push := M.setting.push i
def labelIn (i : ℕ) (lifted : 𝔽) : Option ℕ := if (pushOf i).lift ≤ lifted.val then some (lifted.val - (pushOf i).lift) else none
/-- Label plus lift. Later pushes serve earlier ones. -/
def liftedBy (d : ℕ → 𝔽) : (fuel i : ℕ) → 𝔽
  | 0, _ => 0
  | fuel + 1, i => d i + (pushOf i).lift -
    (((M.setting.serving i).map (KL.Far.phiOf M.setting fun j => labelIn j (liftedBy d fuel j))).sum : ℤ)
def Pair.Inside (x : Pair) : Prop := x.layer < layers ∧ x.head < M.frame.heads ∧ x.row < bands * g ∧ x.key < bands * g
/-- Class 1 of push 0. -/
def Pair.Later (x : Pair) : Prop := x.row / g = x.key / g ∧ x.row < x.key
/-- The tiles of tileGroups. -/
def Pair.Tiled (x : Pair) : Prop := (x.row / g, x.key / g) ∈ tileGroups.flatten
/-- Pair m of a cell. -/
def Tiling.pair (T : Tiling) (card unit page place m : ℕ) : Option Pair := (T.tiles[perPage * page + place / g]?.join).map
  fun q => ⟨unit % layers, M.cards * (unit / layers) + card, g * q.1 + m, g * q.2 + place % g⟩
namespace Pairs
variable (P : Pairs) (x : Pair) (i : ℕ)
def On : Prop := x.Tiled ∧ P.gate x = 1
def lifted : ℕ := (liftedBy (P.d x) (66 - i) i).val
def label : Option ℕ := labelIn i (P.lifted x i)
def phi : ℕ := (KL.Far.phiOf M.setting (P.label x) i).toNat
def InTable : Prop := ∃ n ∈ P.label x i, n < if i = 0 ∧ x.Later then (pushOf i).others else (pushOf i).labels
/-- **What the bounding constraints give.** -/
def Tame : Prop := ∀ x : Pair, x.Inside → x.Tiled → P.gate x = 0 ∨ P.gate x = 1 ∧
  ∀ i < M.setting.pushes, 1 ≤ P.lifted x i ∧ P.lifted x i ≤ (pushOf i).count
/-- The link's forms are right. -/
def Even : Prop := ∀ x : Pair, x.Inside → x.Tiled → (∀ i < M.setting.pushes, P.gated x i = P.gate x * P.d x i) ∧ (x.Later → P.late x = P.gate x)
/-- **What the chain shows.** -/
def Tabled : Prop := ∀ x : Pair, x.Inside → P.On x → ∀ i < M.setting.pushes, P.InTable x i
/-- The low part of the weight, on piece j of the curves. -/
def low (j : ℕ) : ℕ := if P.On x ∧ ¬x.Later then (P.label x 0).elim 0 fun n => if n / 256 = j then KL.Far.curve.getD (n % 256) 0 else 0 else 0
/-- On curve k, in units of 2 ^ -179. -/
def weight (k : ℕ) : ℕ := ∑ j ∈ range (curves[k]!).length, (curves[k]!)[j]! * P.low x ((curves.take k).flatten.length + j)
/-- **An implicit sum**, of y(key). -/
def implicit (k layer head row : ℕ) (y : ℕ → ℤ) : ℤ := ∑ key ∈ range (bands * g), P.weight ⟨layer, head, row, key⟩ k * y key
variable (T : Tiling) (card unit k page place : ℕ)
/-- For limbs on (m, piece, k). -/
def u (limbs : Direct.Values) : ℕ := ∑ m ∈ range g, (T.pair card unit page place m).elim 0 fun x =>
  ∑ j ∈ range curves.flatten.length, (limbs [m, j, k]).val * P.low x j
/-- For exponents on (m, push, t or t', half k). -/
def e (t : Direct.Values) : 𝔽 := ∑ m ∈ range g, (T.pair card unit page place m).elim 0 fun x => P.gate x *
  (∑ i ∈ range M.setting.pushes, t [m, i, 0, k] * (P.d x i + (pushOf i).lift) + if x.Later then t [m, 0, 1, k] else 0)
/-- The same in the link's forms. -/
def weighed (t : (push which : ℕ) → 𝔽) : 𝔽 :=
  ∑ i ∈ range M.setting.pushes, t i 0 * (P.gated x i + P.gate x * (pushOf i).lift) + if x.Later then P.late x * t 0 1 else 0
def linked (t : Direct.Values) : 𝔽 := ∑ m ∈ range g, (T.pair card unit page place m).elim 0 (P.weighed · (t [m, ·, ·, k]))
end Pairs
/-- The sum over (card, unit, k < ks, page). -/
def Tiling.rows {R : Type} [AddCommMonoid R] (T : Tiling) (ks : ℕ) (f : (card unit k page : ℕ) → R) : R :=
  ∑ card ∈ range M.cards, ∑ unit ∈ range units, ∑ k ∈ range ks, ∑ page ∈ range T.pages, f card unit k page
end Readable.Chain
