-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Pairs of words under binary roots, and weights on them (spec/LONG.md, section 3). -/
import Protocol.BinaryClaim
namespace Readable.Chain
open KL List

def laterCoinsE (name : String) (n : ℕ) : P (Ix → ExE) := do
  let k ← rawStrings n riskE; return k.entryE (← made name k (.ext n))
/-- So many pairs of words on each card, 32 to a column. -/
def piece (name : String) (pairs : ℕ) : P Table := do
  require (32 ∣ pairs) "whole columns"
  pure { id := ← fresh, name, J1 := 1, A := pairs / 32, J2 := 1, slots := 1, width := 128, hashed := true }
def weighBlocks (t : Hashed) (onBlock : BlockValue) : B Unit := do
  require (128 ∣ t.J2 * t.rows ∧ 2 ∣ t.rows ∧ (← get).roots.any (t ∈ ·.tables)) "whole columns of an open root"
  modify fun s => { s with terms := (t, ⟨fun _ => 0, fun _ => pure fun _ _ _ => 0, onBlock⟩) :: s.terms }
/-- Weights w(card, word) on a table's words in a row. They are first added up under eq on the lowest one or two digits of 64. -/
def weighWords (t : Hashed) (w : Ix → Ix → ExE) : B Unit := do
 let c ← cards
 weighBlocks t fun b factor r => do
  let slices := b.slices; let onWord ← eqE (r.take 6); let r := (r.drop 6).take b.size
  let k := if t.J1 * slices = 1 ∧ 6 ≤ b.size ∧ 64 ∣ t.A then 6 else 0; let n := 2 ^ k
  let low ← eqE (r.take k); let high ← eqE (r.drop k)
  let folded ← defineE "folded weights" <| arrE card < c, u < t.J1 * t.A * slices / n;
    sumE i < n, word < 64; low [i] * onWord [word] * w card (64 * (n * u + i) + word)
  pure (sumE card < c, j1 < t.J1, m < slices, run < b.many, i < 2 ^ b.size / n; factor card j1 m run * high [i] *
    folded [card, slices * (t.A * j1 + ↑(b.a / n) + 2 ^ b.size / n * run + i) + m])
end Readable.Chain
