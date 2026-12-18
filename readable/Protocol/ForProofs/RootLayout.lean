-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the layout of a binary root must keep. -/
import Protocol.BinaryLayout
namespace Readable
open KL List

def RootLayout.rooms (x : RootLayout) (folded : List ℕ) : List (ℕ × ℕ) :=
  x.parts ++ (x.islands.zip folded).flatMap fun q => [(q.1.1, q.2 / 64), (q.1.2, q.2 / 64)]
/-- All is aligned and inside, and nothing overlaps. -/
def RootLayout.fits (x : RootLayout) (tails : ℕ) (tables : List Hashed) (folded : List ℕ) : Bool :=
  let unit := x.unit; let total := x.firsts.getLast!
  (∀ q ∈ x.parts.zip x.firsts, unit ∣ q.2 ∧ unit ∣ 64 * q.1.1 ∧ (unit ∣ 64 * q.1.2 ∨ q.2 + 64 * q.1.2 = total)) ∧
  (∀ b ∈ x.blocks, b.table ∈ tables ∧ b.a + 2 ^ b.size * b.many ≤ b.table.A ∧ 2 ^ (b.size + b.width) ∣ b.address ∧
    b.address + b.words ≤ total ∧ b.size + b.width ≤ log2 unit ∧ unit = 2 ^ log2 unit ∧ log2 unit ≤ 6 + log2 x.length) ∧
  (∀ q ∈ x.islands.zip folded, 0 < q.2 ∧ 64 ∣ q.2 ∧ q.1.1 ≤ q.1.2 ∧ 2 ^ log2 q.2 ∣ 64 * q.1.1 ∧ 2 ^ log2 q.2 ∣ 64 * q.1.2) ∧
  x.islands.length = folded.length ∧ (∀ room ∈ x.rooms folded, tails ≤ room.1 ∧ room.1 + room.2 ≤ x.length) ∧
  (x.rooms folded).Pairwise fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1
end Readable
