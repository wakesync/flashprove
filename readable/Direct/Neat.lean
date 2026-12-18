-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the commit proof of a class shows of words and rows, beside its format. -/
import Direct.Twins.MenuTests
import Direct.TilesLabels
import Direct.TilesCut
import Direct.Paging
import Direct.FormatRules
import Direct.Batching
noncomputable section
namespace Readable
open Direct Finset Menu
local notation "𝔽" => Direct.F
def Direct.Nil (e : ℕ × (ℕ → 𝔽)) : Prop := ∀ i < e.1, e.2 i = 0
variable [Setting]
namespace Area
variable (x : Area)
/-- 1 on the tiles of tensor i. -/
def mark (i t : ℕ) : 𝔽 := if x.tile > 0 then x.hot i t else
  ∑ j ∈ range (2 ^ x.tensors[i]!.1), if t = (x.starts.1.lookup x.tensors[i]!.2).get! + j then 1 else 0
def Labelled : Prop := ∀ t < x.tiles, (∀ s < x.tensors.length, Bit (x.hot s t)) ∧ Bit (∑ s ∈ range x.tensors.length, x.hot s t) ∧
  ∀ k < x.bits - x.tile, (∀ e < 2, Bit (x.digit k e t)) ∧
    x.digit k 0 t + x.digit k 1 t + ∑ s ∈ range x.tensors.length with k < x.tensors[s]!.1 - x.tile, x.hot s t = 2
/-- Each live number labels one tile. -/
def Counted (T : Tree) : Prop := ∀ q ∈ T.on x, ∀ y < 2 ^ (x.bits - x.tile),
  ∑ t ∈ range x.tiles, x.holds x.bits q.2 y t = liveTiles.V q.1 [y % 2 ^ (q.1.bits - q.1.tile)]
/-- Entry e of tile t. -/
def inTile (T : Tree) (u : List ℕ → 𝔽) (card t e : ℕ) : 𝔽 := let along := x.places / 2 ^ x.tile
  T.tiles.cell u card (x.first + t / along) (2 ^ x.tile * (t % along) + e / 512) (e % 512)
end Area
/-- The tiles of a tensor with a set have their entries in it. -/
def Tree.Ranged (T : Tree) (sets : String → Option Readable.Values) (u : List ℕ → 𝔽) : Prop := ∀ x ∈ T.areas, ∀ q ∈ (T.on x).zipIdx,
  ∀ own ∈ sets (q.1.1.name ++ if q.1.1.scale > 1 then "^" else ""), ∀ t < x.tiles, x.mark q.2 t = 1 →
    ∀ card < Setting.parameters.cards, ∀ e < 512 * 2 ^ x.tile, Once.Among own.least own.most (x.inTile T u card t e)
/-- What the last toss shows. -/
structure Direct.WordBits (areas : List Area) (within : List (String × String)) : Prop where
  labels : ∀ x ∈ areas, x.Labelled
  words : ∀ q ∈ tested Setting.parameters, ∀ e ∈ bitTests.V q.1 q.2.2 (wordOf q.1), Nil e
  within : ∀ q ∈ within, wordOf s!"mask/{q.1}" 0 * (1 - wordOf s!"mask/{q.2}" 0) = 0
/-- m adds a public number, which is 0 if P holds, and otherwise cancels nothing but by luck. It fails unless R holds. -/
def Direct.Probes [Judge] (m : V Unit) (P : Prop) (R : Prop := True) : Prop := ∀ s (W : 𝔽), State.Fine s → wp m s fun _ s' =>
  R ∧ ∃ δ : 𝔽, Gains s s' (fun _ => δ) ∧ (P → δ = 0) ∧ (Sure → W + δ = 0 → W = 0 ∧ P)
/-- **Neat** words and rows u. -/
structure Direct.Neat (trees : List Readable.Tree) (within : List (String × String)) (sets : String → Option Readable.Values) (u : List ℕ → 𝔽) : Prop where
  bits : WordBits (trees.flatMap (·.areas.filter (·.tile > 0))) within
  tiles : ∀ T ∈ trees, ∀ x ∈ T.areas, x.tile > 0 → x.Counted T
  pages : Paging
  rows : ∀ T ∈ trees, T.Ranged sets u
end Readable
