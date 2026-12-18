-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A second half with several experts a token (spec/MIXED.md, section 3). All constraints are exact. Cf. Hugging Face transformers (Copyright 2024 The HuggingFace Inc. team; Copyright (c) 2025, NVIDIA CORPORATION; Apache-2.0) for a part. -/
import Protocol.Mixed.Shape
import Protocol.Floats.Layer
namespace Readable.Mixed
open List hiding span
open KL.Bf16 (valueEntry sigmoidEntry rankEntry shareEntry pickedEntry sharedEntry gatheredEntry)
open Bfloat hiding experts
open Model hiding heads neurons expert piece share
variable [M : Mixed] [Seating] (name : String) (n : Normed)

/-- The live picks are the largest keys, score + bonus: those over the edge, and those on it up to the seat last.
A share is scale x score over the total of the picks' scores. Returns the picks' one-hots and their shares. -/
def rank : X (Tensor × Tensor) := do
  let seats := splitAxis "place" (volume pool) [4, 32]; let turn := turns.drop 2; let most := volume pool - 1
  let [score, rank, share] ← [("sigmoids", sigmoidEntry, seats), ("ranks", rankEntry, seats), ("shares", shareEntry, turns)]
    |>.flatMapM fun (key, entry, axes) => siteTable s!"{name}/{key}" [entry] axes (hashed := true) | throw "rank"
  let (t, [edge, total, factor, below, above, last, lower, spare, higher]) ←
    words s!"{name}/rank" [11, 6, 3, 6, 6, 32, 32, 32, 32] | throw "rank"
  let (own, [ownScore, ownShare, rise, ownSeat]) ← words s!"{name}/pick" [6, 7, 1, 1] [pick] | throw "pick"
  let picks ← table s!"{name}/picks" [] [slot, span] (pick :: pool.take 1) [member] pos [("on", 1)] (hashed := true) (fill := 256)
  closeAfter 0 { tables := [score.table, rank.table, share.table, t, own] }; closeAfter 1 { tables := [picks] }
  let hot := picks "on"; let seated : Tensor ← mapOf pool seats (range (volume pool))
  let first : Tensor ← marking (pick :: turn) fun i => i / 32 = i % 32
  let live := (first * (← read name "live")).summed turn; let scale := (first * (← read name "scale")).summed turn
  score.equals ((seated * n.tensor * (← read name "sorter")).summed (pool ++ channels))
  rank.equals (score.value + (seated * ((← read name "bonus").summed [piece] - (edge * two (-175) - two 131))).summed pool)
  let routed := seats.take 2 ++ [axis "seat2" 32] -- Layout: the powers of two on lanes are those of route.
  let spell (a : Tensor) := spelled (a.rename seats routed) routed
  let zero := rank.form rankEntry.zero; let past := 1 - rank.form (.plane 0) - zero
  let seat := ((← counting pool) * hot).summed pool; let earlier := axis "earlier" pick.size
  let before : Tensor ← marking [pick, earlier] fun i => i / pick.size = i % pick.size + 1
  let turned := first * (← Bfloat.placed (turns.take 2) 0 [1]); let bits := t.slots ++ t.lanes
  share.equals ((turned * scale * factor * ownScore).summed [pick] * two (-199))
  -- Live picks rise, and the others have the last seat.
  [hot.summed pool - 1, seat - (before * (seat.rename [pick] [earlier] + live)).summed [earlier] - rise,
    seat - most * (1 - live) - ownSeat, (t "on" * (← Bfloat.placed bits 1024 (replicate 1024 1))).summed bits - 1,
    lower + spare + 1 - last, (← spell zero) - lower - last * (1 + 2 * higher),
    ((← spelled hot pool) - two most * (1 - live)).summed [pick] - (← spell past) - lower - last,
    ownScore * two (-175) - (hot * seated * score.value).summed (pool ++ seats),
    total - (live * ownScore).summed [pick] - two 109, factor * total + below - two 199, below + above + 1 - total,
    ownShare * two (-133) - (turned * share.value).summed turns].forM exact
  pure (hot.rename (pool.take 1) [owner], ownShare * two (-133))
/-- A neuron is max(S, 0) ^ 2, which isn't rounded again. -/
def squared (key : String) (entry : KL.Bf16.Entry) (features : Axes) (S : Tensor) : X Tensor := do
  let [x] ← siteTable s!"{name}/{key}" [entry] features | throw key
  closeAfter 0 { tables := [x.table] }; x.equals S; pure x.value
/-- What the picked experts, which work on a narrow latent row, and the shared one add to the stream. -/
def experts : X Tensor := do
  let [row, gathered] ← [("latent", valueEntry), ("gathered", gatheredEntry)].flatMapM
    fun (key, entry) => siteTable s!"{name}/{key}" [entry] latent (hashed := true) | throw "latent"
  closeAfter 1 { tables := [row.table] }; closeAfter 0 { tables := [gathered.table] }
  let (hot, share) ← rank name n; let held := [owner, member]
  let through (gain key : String) : X Tensor :=
    return ({ n with gain := ← read name gain }.tensor * (← read name key)).summed channels
  let x ← row.nearest (← through "latent_gain" "latent_in")
  let shared ← squared name "shared" sharedEntry sharedNeurons (← through "shared_gain" "shared_up")
  let picked ← squared name "picked" pickedEntry (pick :: pickedNeurons)
    ((hot * x * (← read name "picked_up")).summed (held ++ latent))
  let y ← gathered.nearest ((share * hot * picked * (← read name "picked_down")).summed (pick :: held ++ pickedNeurons))
  pure ((y * (← read name "latent_out")).summed latent +
    (shared * (← read name "lift") * (← read name "shared_down")).summed sharedNeurons)
end Readable.Mixed
