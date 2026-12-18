-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tables of a class's prover. -/
import Prover.Batch
import Direct.TilesCut
import Direct.Twins.MenuClass
import Direct.Twins.Batch
import Direct.Twins.Tiles
noncomputable section
namespace Readable.Direct
section
open KL Model
variable [Setting] [Outline]
def guardTensors (g : Values) (l : List ℕ) : F :=
  g (guardLayout.entry 8 (2 ^ 20) l[0]! (Readable.volume guardOracle[l[0]!]!.columns) l[1]!)
/-- The oracles' tensors lie in the tiles of the rows u, and the safeguard's in g. -/
def InTrees (trees : List (ℕ × Readable.Tree)) (guard : ℕ) (u g : Values) (θ : Tabs F) : Prop :=
  (∀ q ∈ trees, θ q.1 = q.2.tensor u) ∧ θ guard = guardTensors g
abbrev inTrees (trees : List (ℕ × Readable.Tree)) (guard : ℕ) (σ : Leaves F) := InTrees trees guard (σ wts) (σ guardWts)
end
open Model Menu
twin_structure Plan
@[den] theorem den_classTables [Setting] [Outline] {ω} {a : Plan × List (ℕ × Readable.Tree)} {b} :
    den ω a b → den ω (hint "tables of a class" a) (V.ghost (Mind.tabled b.1.seating (inTrees b.2 b.1.guard) b.1.stages)) :=
  fun _ => den_hint
end Readable.Direct
