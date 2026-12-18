-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of sets. -/
import Direct.SetsPoints
import Direct.Twins.Sheet
import Prover.Mind
noncomputable section
open scoped Classical
namespace Readable.Direct
variable [Setting]
/-- Bit k of how often value v occurs, on (card, k, v). -/
def countBits (sets : List Readable.Values) (bag : ℕ → Bag) : Values :=
  fun l => if (occurs (allListed sets) (bag l[0]!) l[2]!).testBit l[1]! then 1 else 0
def powersOf (w : ℕ) (T : Values) : Values := fun l => powers w (T [l[0]!, l[1]!, ·]) l[2]!
/-- The set 2 ^ 11 is none. -/
def limbCount (sets : List Readable.Values) (own : ℕ) : ℕ := if own = 2 ^ 11 then 0 else max sets[own]!.width 1
namespace Mind
variable (m : Mind)
/-- The caller has put the entries' sets on (card, row, column), and their limbs behind a further index. -/
def entries (sets : List Readable.Values) (h : Hid) : Entries := fun n card row i => let own := (m.get "entries" n h [card, row, i]).val
  (own, (List.range (limbCount sets own)).map (m.get "entries" n h [card, row, i, ·]))
def leaves (h : Hid) (name : ℕ) : Leafage := (m.get "leaves" name h [·, ·, ·, ·])
def grow (leaves : Hid → ℕ → Leafage) : Mind :=
  { m with get := Function.update m.get "leaves" fun name h l => leaves h name l[0]! l[1]! l[2]! l[3]! }
def children (trees : List Products.V) : Mind := m.operands fun k half h => trees[k]!.children (trees[k]!.own (m.leaves h)) half
def counts (x : SecretV × List Member × List Readable.Values) : Mind :=
  let bits h := countBits x.2.2 (bagOf x.2.1 (m.entries x.2.2 h)); (m.set "counts" 0 bits).fill x.1 bits
def gapped (x : List SetPoints.V × List Member × List Readable.Values) : Mind := m.grow fun h =>
  let own := gapLeaves x.1 (m.entries x.2.2 h)
  Function.update own 0 fun card _ j i => -roots x.2.1 own i card j
def powers : SecretV × List LeafV × ℕ × ℕ → Mind := fun (R, differences, w, room) =>
  let T h := bitProducts room (m.get "counts" 0 h) differences
  ((m.grow fun h => Function.update (m.leaves h) 1 (bitLeaves w (m.get "counts" 0 h) differences)).set "products" 0 T).fill R
    fun h => powersOf w (T h)
def steps (w : ℕ) : Mind := m.operands fun _ i h => let T := m.get "products" 0 h; stepOperands (powersOf w T) T i
end Mind
variable {ω : World}
at_hint "children" b : List Products => (·.children b)
at_hint "counts" b : Secret × List Member × List Readable.Values => (·.counts b)
at_hint "leaves" b : List SetPoints × List Member × List Readable.Values => (·.gapped b)
at_hint "powers" b : Secret × List Leaf × ℕ × ℕ => (·.powers b)
@[den] theorem den_steps {w : ℕ} : den ω (hint "steps" w) (V.ghost (·.steps w)) := den_hint
twin lowerTrees descendTrees batchInCounts batchInSets
end Readable.Direct
