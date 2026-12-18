-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of each index of the weights of a layer with all kinds (KL.Bf16.Mix.Plan.shapes). -/
import Floats.Booking
import Protocol.Mixed.Shape
namespace Readable.Mixed
open List Bfloat
open Model hiding piece heads
variable [M : Mixed]
def xGroups : List Axes := [[group], members ++ headChannels]
def bcGroups : List Axes := [[either], [group], states]
def stepGroups : List (String × List Axes) :=
  [("scan_step", [[group], members, channels]), ("scan_bias", [[group], members]), ("scan_rate", [[group], members, [piece]])]
def scanGroups : List (String × List Axes) := let D := channels
  [("scan_x", xGroups ++ [D]), ("scan_bc", bcGroups ++ [D]), ("scan_z", xGroups ++ [D]), ("scan_out", D :: xGroups),
    ("scan_gain", xGroups), ("scan_x_taps", xGroups ++ [[tap]]), ("scan_x_bias", xGroups), ("scan_bc_taps", bcGroups ++ [[tap]]),
    ("scan_bc_bias", bcGroups), ("scan_skip", [[group], members]), ("scan_numbers", [[quantity], [piece]])] ++ stepGroups
def manyGroups : List (String × List Axes) := let D := channels; let held := [owner, member]
  [("sorter", [pool, D]), ("latent_in", [latent, D]), ("shared_up", [sharedNeurons, D]), ("picked_up", [held, latent, pickedNeurons]),
    ("shared_down", [D, sharedNeurons]), ("picked_down", [held, pickedNeurons, latent]), ("latent_out", [D, latent]),
    ("bonus", [pool, [piece]]), ("live", [turns.drop 2]), ("scale", [turns.drop 2]), ("lift", [sharedNeurons.drop 3]),
    ("latent_gain", [D]), ("shared_gain", [D])]
/-- Beside those of Bfloat.layerGroups. -/
def furtherGroups : List (String × List Axes) := ("awake", [heads]) :: scanGroups ++ manyGroups
def booking : List (String × KL.Spec.Nm × List Axes) := Bfloat.booking ++ ("all/tenants", ⟨.weight, 0, "all/tenants"⟩, [tenants.rows ++ tenants.columns]) ::
  (range layers).flatMap fun i => furtherGroups.map fun q => (s!"layer{i}/{q.1}", ⟨.weight, i, q.1⟩, q.2)
end Readable.Mixed
