-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's trees in the power constraint. -/
import Third.Terms
noncomputable section
namespace Readable.Direct.Thd
open KL hiding Lot Sieve
open Finset Readable.Chain Thd.Chain Thd.Sumcheck
variable [Setting]
/-- The nodes of a level. A place is (column, row). -/
def nodes (y : Chain.Spot → Gf) (rows level card unit page column : ℕ) : ℕ → F :=
  node rows (fun r => y (card, unit, page, column.pair r)) level
@[denT] theorem den_level {ω} {a : Chain.Valued × ℕ × ℕ} {b} : den ω a b → den ω (hint "level" a)
    (V.operands fun _ i θ l => nodes (b.1 θ) b.2.1 b.2.2 l[0]! l[1]! l[2]! l[3]! (2 * l[4]! + i)) := fun _ => den_think
variable [M : Far] {ω : World}
abbrev whole (x : Direct.F) : Gf := x.valMinAbs
/-- The leaves of the buckets' trees, and of the items'. -/
def byLine (S : Sieve) (W : ℕ → Gf) (n : ℕ) : Gf := S.line whole W (n.unpair.1 / buckets) (n.unpair.1 % buckets) n.unpair.2
def byItem (S : Sieve) (W : ℕ → Gf) (inverses : Values) (bit : (k item b : ℕ) → Direct.F) (n : ℕ) : Gf :=
  let (item, row) := n.unpair; let j := row - buckets
  1 + if row < buckets then whole (S.picks [row, item / 16, item % 16]) * (∏ i ∈ range netRows, S.line whole W (item / 16) row i - 1)
  else (inverses [j / S.bits, j % S.bits] - 1) * bitInG (bit (j / S.bits) item (j % S.bits))
@[denT] theorem den_lines {a : Chain.Sums × Chain.Valued × Lot} {b} : den ω a b → den ω (valued "lines" a)
    fun θ (x : Chain.Spot) => byLine b.1.sieve (b.2.2.of (b.2.1 θ) x.1 x.2.1 x.2.2.1) x.2.2.2 := fun _ => trivial
@[denT] theorem den_items {a : Chain.Sums × Chain.Valued × Lot × Leaf} {b} : den ω a b →
    den ω (valued "items" a) fun θ (x : Chain.Spot) =>
    byItem b.1.sieve (b.2.2.1.of (b.2.1 θ) x.1 x.2.1 x.2.2.1) b.2.2.2 (b.1.sieve.bit θ b.2.2.1 x.1 x.2.1 · x.2.2.1) x.2.2.2 :=
  fun _ => trivial
end Readable.Direct.Thd
