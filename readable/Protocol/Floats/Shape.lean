-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of the function in bf16 with exact sums, and the shapes of its committed weights (functions/exact/FUNCTION.md). -/
import Protocol.Layout
import KL.TurnRules
namespace Readable
open List
open Model hiding piece

/-- The frame, the terms of its requests and a batch's size. The head takes so many rows at once. -/
@[nospecialize] class Bfloat where
  frame : KL.Bf16.Frame
  terms : KL.Ends.Terms
  (cards slots spans atOnce rowLength symbols : ℕ)
  (unshown : List ℕ := []) (packed : Bool := false)
namespace Bfloat
instance [M : Bfloat] : Outline :=
  { M with layers := M.frame.layers, channels := splitAxis "d" M.frame.width [2, 2, 32]
           embeddingLines := cutLines (2 ^ 18) M.cards 4 }
variable [M : Bfloat]
/-- The frames that these pages take: experts in every layer and a menu of turns. A bound frame also serves long requests. -/
def supported : Bool := let Z := M.frame
  Z.fixes ≠ [] ∧ Z.strict = (true, true, true) ∧ Z.pins ++ Z.alone ++ Z.mix = [] ∧ !M.terms.clamps ∧
  128 ∣ Z.width ∧ Z.width ≤ 2 ^ 13 ∧ 128 ∣ Z.neurons ∧ Z.neurons < 2 ^ 14 ∧ 4 ∣ Z.heads ∧ Z.heads < 256 ∧ M.cards ∣ Z.experts ∧
  Z.experts ≤ 256 ∧ 32 * M.spans ≤ Z.turns ∧ Z.turns = 8192 ∧ M.terms.vocabulary = 2 ^ 18 ∧ M.cards = 8 ∧
  0 ∉ [Z.width, Z.heads, Z.sources, Z.neurons, Z.experts, Z.rows.length] ∧ 8 ∣ Z.heads * Z.sources ∧ (Z.bound ∨ Z.far = [])

def heads : Axes := splitAxis "h" M.frame.heads [2, 2]
def source := axis "source" M.frame.sources
/-- Neighbouring coordinates of a head turn together. -/
def side := axis "side" 2
def pairs : Axes := splitAxis "c" 64 [2, 16]
def coordinates : Axes := pairs ++ [side]
def neurons : Axes := splitAxis "n" M.frame.neurons [4, 32]
def expert := axis "expert" (M.frame.experts / M.cards)
def experts : Axes := [axis "holder" M.cards, expert]
/-- A norm's width and epsilon, each in four pieces; cosine and sine, and the heat of late queries, each in two. -/
def quantity := axis "number" 2
def piece := axis "piece" 4
def trig := axis "trig" 2
def half := axis "half" 2
def heat := axis "heat" 256
def heatPiece := axis "heat_piece" 2
def angles : Axes := [axis "span" (M.frame.turns / 32), pos] ++ pairs ++ [trig]

/-- A small tensor has as few rows as the cards can share. -/
def small (name : String) (axes : Axes) : Shape :=
  let k := ((range' 1 axes.length).find? fun k => M.cards ∣ volume (axes.take k)).getD 0; ⟨name, axes.take k, axes.drop k, 0⟩
/-- A layer's matrices, each with the number of stages that pass before it closes. -/
def matrices : List (Shape × ℕ) :=
  let D := channels; let N := neurons; let q := heads ++ coordinates; let k := source :: coordinates; let held := [owner, expert]
  [small "gain1" D, small "gain2" D, ⟨"q", q, D, 0⟩, ⟨"k", k, D, 0⟩, ⟨"v", k, D, 0⟩, ⟨"o", D, q, 0⟩,
    ⟨"router", experts, D, 0⟩].map (·, 2) ++
  [(⟨"gate", N, D, 0⟩, 1), (⟨"up", N, D, 0⟩, 1), (⟨"down", D, N, 0⟩, 0),
    (⟨"routed_gate", held ++ D, N, 0⟩, 1), (⟨"routed_up", held ++ D, N, 0⟩, 1), (⟨"routed_down", held ++ N, D, 0⟩, 0)]
def layerWords : List (String × Axes) :=
  [("numbers1", [quantity, piece]), ("numbers2", [quantity, piece]),
    ("turn_q", angles ++ [half]), ("turn_k", angles ++ [half])] ++
  if !M.frame.bound then [("sources", heads ++ [source])] else
    [("heat", [heat, heatPiece]), ("far", [quantity, piece]), ("sources", heads ++ [source]), ("heard", heads ++ [source])]
/-- **The model commitment**: the ends, an oracle for the matrices that close in each stage, and one for all small words. -/
def oracles (matrices := matrices) (layerWords := layerWords) (more : List Shape := []) : List (String × List Shape) :=
  let V := embeddingLines
  let byLayer (words : List (String × Axes)) : List Shape :=
    (range layers).flatMap fun i => words.map fun (key, x) => small s!"layer{i}/{key}" x
  let all := (range layers).flatMap fun i => matrices.map fun (x, wait) => (i + wait, { x with name := s!"layer{i}/{x.name}" })
  ("embedding", [⟨"embedding/lines", ownedLines.take 3, ownedLines.drop 3 ++ channels, 0⟩]) ::
  ("head", [⟨"head/lines", V.take 3, V.drop 3 ++ channels, 0⟩, ⟨"head/unused", V.take 1, V.tail, 0⟩]) ::
  (all.map (·.1)).eraseDups.map (fun n => (s!"tree{n}", (all.filter (·.1 = n)).map (·.2))) ++
  [("words", byLayer layerWords ++ byLayer [("dense", [quantity, piece])] ++
    [small "last/numbers" [quantity, piece], small "last/gain" channels] ++ more)]
/-- A card's run of a row has the first limbs of its numbers, then the second, and so on. -/
def layout (oracles := oracles) : List Kept := layOracles 0 (M.rowLength / 4) 1024 oracles
def stackFrame (oracles := oracles) : Frame :=
  { frameOf M.symbols M.rowLength (layout oracles) with longer := if 2 ^ 28 < M.rowLength then 4 else 1 }
end Bfloat
end Readable
