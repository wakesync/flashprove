-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of folded trees. Operand 0 0 has a table's words on (card, element, word). -/
import Prover.BinaryClaim
import Protocol.Chain.Folded
noncomputable section
namespace Readable.Direct
open KL hiding Trees
open Readable.Chain
instance : Plain FoldCode := {}
twin_structure Chain.Tree Trees
variable [Setting] {ω : World}
namespace Mind
variable (m : Mind)
/-- Coefficient 16 c + r lies at [c, r]. -/
def tree (size : ℕ) : Mind := m.say fun h l => let k := 16 * l[0]! + l[1]! - 384; m.operand 0 0 h [k / 2 / size, k / 2 % size, k % 2]
def message (x : Trees.V) (h : Hid) (n k : ℕ) : HashCore.Bf := x.made[n]?.elim 0 fun y => .ofNat (m.rows y.word.id h [k / 16, k % 16]).val
/-- The bits of a piece of a group's messages, from coefficient first on. -/
def treeBits (x : Trees.V) (group : ℕ) (t : Table.V) (first : ℕ) (h : Hid) : Values := clip (t.slab.shape Setting.parameters.cards) fun l =>
  bitsOfE (.ofB (m.message x h (32 * group + l[3]! / 4) (first + 2 * (t.A * l[0]! + l[2]!) + l[3]! / 2 % 2))) (32 * (l[3]! % 2) + l[4]!)
def laidOut (all : List (Trees.V × List (List Table.V))) : List (ℕ × (Hid → Values)) :=
  all.flatMap fun x => x.2.zipIdx.flatMap fun g => (g.1.zip [0, 352, 384]).map fun q => (q.1.id, m.treeBits x.1 g.2 q.1 q.2)
def pieces (all : List (Trees.V × List (List Table.V))) : Mind :=
  { m with get := Function.update m.get "table" fun id => ((m.laidOut all).lookup id).getD (m.get "table" id) }
end Mind
@[den] theorem den_tree {n : ℕ} : den ω (hint "tree" n) (V.ghost (·.tree n)) := den_hint
@[den] theorem den_pieces {a : List (Trees × List (List Table))} {b} : den ω a b → den ω (hint "pieces" a) (V.ghost (·.pieces b)) := fun _ => den_hint
end Readable.Direct
