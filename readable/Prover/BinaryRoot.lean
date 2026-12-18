-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of binary roots. Operand j 0 has the words of folded row j. -/
import Direct.Coding
import Prover.Mind
import Prover.Offer
import Direct.BinaryLayoutFill
import Direct.FingerprintReduce
noncomputable section
namespace Readable.Direct
open KL
variable [Setting] {ω : World}
local notation "c" => Setting.parameters.cards
namespace Mind
variable (m : Mind) (h : Hid)
/-- The elements under an oracle on (card, column, row). -/
def elements (id card i r : ℕ) : E := Bin.word (m.rows id h [c * i + card, r]).val
/-- Word k of a long place is a pair of rows. -/
def tableWord (t : Hashed) (card j1 a k : ℕ) : E := spell 64 fun j => t.of (m.get "table" t.id h) [card, j1, a, 2 * k + j / 32, j % 32]
def rootMessage (q : RootLayout × ℕ × List Hashed × List ℕ) (card : ℕ) : ℕ → HashCore.Bf :=
  Offer.pick h.leaves (fun N l => (N l.head!).toNat) <| q.1.Lays q.2.1 q.2.2.1 q.2.2.2 (m.tableWord h · card · · · |>.c0)
    fun j i => Bin.ext (m.operand j 0 h) [card, i]
def rootRows (q : RootLayout × ℕ × List Hashed × List ℕ) : Mind :=
  m.say fun h l => ((m.rootMessage h q (l[0]! % c) (64 * (l[0]! / c) + l[1]!)).toNat : ℕ)
end Mind
@[den] theorem den_rootRows {q : RootLayout × ℕ × List Hashed × List ℕ} :
    den ω (hint "binary rows" q) (V.ghost (·.rootRows q)) := den_hint
end Readable.Direct
