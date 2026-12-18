-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function in bf16 whose layers have attention or state space, and gated neurons or several experts: axes and weights
(functions/hybrid/FUNCTION.md; spec/MIXED.md). -/
import Protocol.Floats.Shape
import KL.MixLine
namespace Readable
open List Bfloat
open Model hiding piece heads

@[nospecialize] class Mixed extends Bfloat where
  sizes : KL.Bf16.Mix.Sizes
namespace Mixed
variable [M : Mixed]
/-- The frames and sizes that these pages take. -/
def supported : Bool := let S := M.sizes
  Bfloat.supported ∧ !M.frame.bound ∧ 0 < layers ∧ S.scan.ok ∧ S.experts.ok ∧ [S.pool, S.latent, S.picked, S.shared].all (128 ∣ ·)

/-! ## Several experts -/
def member := axis "member" (M.sizes.pool / M.cards)
def pool : Axes := [axis "keeper" M.cards, member]
def pick := axis "pick" M.sizes.chosen
def latent : Axes := splitAxis "l" M.sizes.latent [2, 2, 32]
def pickedNeurons : Axes := splitAxis "a" M.sizes.picked [4, 32]
def sharedNeurons : Axes := splitAxis "s" M.sizes.shared [2, 2, 32]
def turns : Axes := splitAxis "turn" 128 [2, 32]

/-! ## State space -/
def group := axis "group" M.sizes.groups
def members : Axes := splitAxis "fellow" (M.sizes.heads / M.sizes.groups) [2]
def scanHeads : Axes := group :: members
def headChannels : Axes := splitAxis "channel" 64 [32]
def states : Axes := splitAxis "state" 128 [32]
def tap := axis "tap" 4
/-- B or C. -/
def either := axis "either" 2
def ofX : Axes := scanHeads ++ headChannels
def ofBC : Axes := either :: group :: states

/-! ## Weights -/
/-- Each with the number of stages after which it closes (closeAfter). -/
def matrices : List (Shape × ℕ) :=
  let D := channels; let L := latent; let held := [owner, member]; let (rest, gated) := Bfloat.matrices.splitAt 7
  rest ++ [("scan_x", ofX), ("scan_bc", ofBC), ("scan_z", ofX), ("scan_step", scanHeads)].map (fun x => (⟨x.1, x.2, D, 0⟩, 1)) ++
  [⟨"scan_out", D, ofX, 0⟩, small "scan_gain" ofX, small "scan_x_taps" (ofX ++ [tap]), small "scan_x_bias" ofX,
    small "scan_bc_taps" (ofBC ++ [tap]), small "scan_bc_bias" ofBC, ⟨"sorter", pool, D, 0⟩, ⟨"latent_in", L, D, 0⟩,
    small "latent_gain" D, small "shared_gain" D].map (·, 2) ++ gated ++
  [(⟨"shared_up", sharedNeurons, D, 0⟩, 1), (⟨"picked_up", held ++ L.dropLast, L.getLast! :: pickedNeurons, 0⟩, 1),
    (⟨"shared_down", D, sharedNeurons, 0⟩, 0), (⟨"picked_down", held ++ pickedNeurons, L, 0⟩, 0), (⟨"latent_out", D, L, 0⟩, 0)]
def layerWords : List (String × Axes) := Bfloat.layerWords.take 4 ++
  [("sources", heads ++ [source]), ("awake", heads), ("scan_bias", scanHeads), ("scan_skip", scanHeads),
    ("scan_rate", scanHeads ++ [piece]), ("scan_numbers", [quantity, piece]), ("bonus", pool ++ [piece]),
    ("live", turns.drop 2), ("scale", turns.drop 2), ("lift", sharedNeurons.drop 3)]
/-- Bit 2 i is 1 if layer i has attention, and bit 2 i + 1 if it has gated neurons. -/
def tenants : Shape := ⟨"all/tenants", [axis "tenant" (roundUp (2 * layers) M.cards)], [axis "one" 1], 0⟩
def oracles : List (String × List Shape) := Bfloat.oracles matrices layerWords [tenants]
end Mixed
end Readable
