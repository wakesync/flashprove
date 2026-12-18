-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sums of a net over p. -/
import Chain.SieveMath
import Floats.Vault
noncomputable section
namespace Readable.Chain
open Finset Direct
instance plainLot : Plain Lot := {}
instance plainTiling : Plain Tiling := {}
twin_structure Net Sums
def Sums.V.sieve (S : Sums.V) : Sieve := ⟨S.toNet.wires, S.toNet.picks, S.table.id, S.table.J1, S.table.A, S.ks, S.bits⟩
/-- The sums under weights on the items, on (card, j1, a). -/
def Sieve.under (S : Sieve) (w : ℕ → Direct.F) (θ : Tabs Direct.F) : Values := fun l => ∑ item ∈ range 160,
  w item * ∑ b ∈ range S.bits, 2 ^ b * S.bitAt θ l[0]! (S.A * l[1]! + l[2]!) item b
@[den] theorem den_sums [Setting] {ω} {a : Sums × (Ix → Ex)} {b} : den ω a b →
    den ω (hint "sums" a) (V.operands fun _ _ => b.1.sieve.under b.2) := fun _ => den_hint
end Readable.Chain
