-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover of the commit proof of a class. -/
import Prover.CommitProof
import Direct.ClassChunks
noncomputable section
open scoped Classical
namespace Readable.Direct
open Menu
variable [Setting] [Outline]
/-- The advice is in its ranges, and constraints and identities hold. -/
structure Obtains (identities : Array Tensor.V) (x : Format.V) (θ : Tabs F) : Prop where
  members : ∀ m ∈ x.members, m.1.reads = [x.advice] → ∀ n < volume m.1.axes, Once.Among m.2.least m.2.most (m.1.entry θ n)
  zero : ∀ a ∈ x.rules ++ identities, ∀ η, InRange η → a.val θ η = 0
/-- The tensors of trees, and else the rows. -/
def tiledTabs (trees : List (ℕ × Readable.Tree)) (u : Values) : Tabs F := fun i => (trees.lookup i).elim u (·.tensor u)
def tiledEntries (x : Format.V) (tiled : List Chunk) (θ : Tabs F) : Entries := fun n card row i => let sets := Format.sets.V x
  tiled[n]?.elim (let q := (Format.reading.V x x.advice)[n - tiled.length]!; (sets.idxOf q.2, [q.1.inRow θ card row i])) fun y =>
    (y.setAt (y.tile row)).elim (2 ^ 11, []) fun own =>
      (sets.idxOf own, [y.area.inTile y.tree (θ (x.advice + 1)) card (y.tile row) i])
def Mind.tiled (m : Mind) : Array Tensor.V × Format.V × List (ℕ × Readable.Tree) × List Chunk → Mind :=
  fun (identities, x, trees, tiled) =>
  let θ (h : Hid) : Tabs F := Offer.pick h.leaves Offer.joined fun θ => Obtains identities x θ ∧
    ∀ i ≠ x.advice, θ i = tiledTabs trees (fun l => m.rows KL.given h ((2 ^ 20 + l.headD 0) :: l.tail)) i
  let entries (n : ℕ) h (l : List ℕ) : F :=
    let q := tiledEntries x tiled (θ h) n l[0]! l[1]! l[2]!; if l.length = 3 then q.1 else q.2.headD 0
  Mind.operands { m with get := Function.update (Function.update m.get "table" fun i h => θ h i) "entries" entries }
    fun j _ h l => (Format.reading.V x x.advice)[j]!.1.inRow (θ h) l[0]! l[1]! l[2]!
at_hint "class" b : Array Tensor × Format × List (ℕ × Readable.Tree) × List Chunk => (·.tiled b)
end Readable.Direct
namespace Readable.Direct
twin Menu.Chunk.counted Menu.proveTiled
end Readable.Direct
