-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of the run: lows, sums, states and the rounds' tables. -/
import Third.Merge
import Chain.Implied
noncomputable section
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct Thd.Chain
local notation "𝔽" => Direct.F
variable [Setting]
/-- The table S gets these bits. -/
def _root_.Readable.Direct.Mind.sieved (m : Mind) (S : Sums.V) (v : Tabs 𝔽 → Values) : Mind :=
  m.set "table" S.table.id fun h => v (m.tabs h)
variable [M : Far]
def Start.V.logs (x : Start.V) (drawn : Array LeafV) : Logs := logsBy x.limbs x.bases fun r a => halvesOf drawn[r]! [a]
/-- The honest table, on (card, place). -/
def Start.V.table (x : Start.V) (drawn : Array LeafV) (θ : Tabs 𝔽) (card j : ℕ) : Gf :=
  (pairsIn x.regions θ).table x.tiling (x.logs drawn) drawn.size x.beta (64 * (M.cards * (j / 64) + card) + j % 64)
@[den] theorem den_table {ω} {a : Start × Array Leaf} {b} : den ω a b → den ω (hint "table of a round" a)
    (V.operands fun _ _ θ l => ((b.1.table b.2 θ l[0]! l[1]!).toNat / 2 ^ (64 * l[2]!) % 2 ^ 64 : ℕ)) := fun _ => den_hint
variable {ω : World}
@[den] theorem den_sumsOfU {a : Tiling × List Region × Sums × Leaf} {b} : den ω a b → den ω (hint "sums of u" a)
  (V.ghost (·.sieved b.2.2.1 fun θ => b.2.2.1.sieve.counts b.1 ((pairsIn b.2.1 θ).us b.1 b.2.2.2))) := fun _ => den_hint
@[den] theorem den_sumsOfE {a : Start × Sums × Leaf} {b} : den ω a b →
    den ω (hint "sums of e" a) (V.ghost (·.sieved b.2.1 fun θ =>
  b.2.1.sieve.counts b.1.tiling fun k c => (pairsIn b.1.regions θ).whole b.1.tiling c k b.2.2)) := fun _ => den_hint
@[den] theorem den_starts {a : Tiling × List Region × Leaf × Leaf} {b} : den ω a b → den ω (valued "starts" a)
  fun θ => (pairsIn b.2.1 θ).state b.1 (logsBy b.2.2.1 b.2.2.2 0) 0 := fun _ => trivial
@[den] theorem den_lastStates {a : Start × Exponents} {b} : den ω a b → den ω (valued "last states" a)
  fun θ => (pairsIn b.1.regions θ).state b.1.tiling b.2.logs rounds := fun _ => trivial
end Chain
namespace Direct
open Readable.Chain
@[den] theorem den_lows [Setting] [Far] {ω} {a : List Chain.Region} {b} : den ω a b →
    den ω (unseen "lows" a) fun θ => (pairsIn b θ).lows :=
  fun _ => trivial
end Readable.Direct
