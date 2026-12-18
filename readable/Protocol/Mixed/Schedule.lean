-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer with both mixers and both halves, and the proof of a batch (spec/MIXED.md, section 1). -/
import Protocol.Mixed.Experts
import Protocol.Mixed.Scan
import Protocol.Floats.Schedule
namespace Readable.Mixed
open List Bfloat
open KL.Bf16 (valueEntry wideEntry)
open Model hiding heads attention layer
variable [M : Mixed]

/-- middle is x plus both mixers' updates, rounded, and the next input is middle plus both halves'. A kind that the model
doesn't take has weights 0, and adds 0. -/
def layer [Seating] : X Layering := do
  let C ← tiles
  return fun name n before => do
    for (w, wait) in matrices do closeAfter wait { weights := [← weight s!"{name}/{w.name}"] }
    closeAfter 2 before
    let awake ← read name "awake"; require (awake.reads ≠ []) "awake"
    let o ← attention name C n awake
    let mixed := n.x + (o * (← read name "o")).summed (heads ++ coordinates) + (← scan name n)
    let [x] ← siteTable s!"{name}/middle" [valueEntry] channels | throw "middle"
    let middle ← x.nearest mixed
    let inner ← norm name "2" middle
    closeAfter 1 { tables := [x.table, inner.words] }
    let (share, hot) ← route name inner
    let update := (← gated name false inner.tensor 1) + (← gated name true share hot) + (← Mixed.experts name inner)
    let [y] ← siteTable s!"{name}/x" [wideEntry] channels (hashed := true) | throw "x"
    pure (← y.nearest (middle + update), y.table)
/-- The tables that take a side. -/
def sides : List (String × ℕ × ℕ) := (range layers).flatMap fun i =>
  [["scores", "q", "kv", "o"], ["scan_z", "scan_bc", "scan_x", "scan_g"],
   ["neurons", "routed_neurons"],
    ["shared", "picked"]].zipIdx.flatMap
    fun (keys, kind) => keys.map (s!"layer{i}/{·}", 2 * i + kind / 2, kind % 2)
def batchText (queryWork file : ℕ) : Text := Bfloat.batchText queryWork file oracles Mixed.supported layer
    (.plain (modify ({ · with ways := scanWays }))) do
  let w ← (weight tenants.name : X _)
  let .weight oracle part .. := w.kind | throw "bits"
  giveBits oracle part (volume w.axes) sides
end Readable.Mixed
