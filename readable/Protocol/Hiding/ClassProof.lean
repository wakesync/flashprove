-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proof of a class (spec/HIDING.md, section 6). -/
import Protocol.Hiding.ClassFormat
import Protocol.Hiding.Batch
import Protocol.Hiding.Tests
namespace Readable.Menu
open List Model Format
variable [M : Outline]

/-- Arrays laid end to end, in room for n entries. -/
def endToEnd (xs : List Arr) (n : ℕ) : Arr := arr j < n; total (xs.zipWith (fun x (first : ℕ) =>
  .overAll x.shape fun is => same j (first + digits (is.zip x.shape)) * x is) (starts (xs.map (·.size))))
/-- Words of one range lie in a row, and keep it. -/
def wordsInRange : Format.Stating Unit := do
  let all ← allWords
  for (least, most) in (all.map (·.2.2)).eraseDups.erase (0, 1) do
    let own : List Arr := (all.filter (·.2.2 = (least, most))).map (·.2.1); let n := (own.map (·.size)).sum
    let row : Tensor ← knownOn [axis s!"words{n}" n] (← define "row" (endToEnd own n))
    let limb := limbsFor (most - least); let worth ← constants ((range limb.size).map (128 ^ ·))
    require (least ≤ most ∧ limb.size ≤ 17) "a range of words"
    for a in [row - least, most - row] do
      Format.rule (a - (↑(← vectorOn [limb] (worth [·])) * (← limbs limb a.axes 127)).summed [limb])

def doubled (trees : List Tree) : List String := ((trees.flatMap (·.tensors)).filter (·.1.scale > 1)).map (·.1.name)
/-- The sets of weights, by name. -/
def setsBy (trees : List Tree) (Y : Shapes) : List (String × Values) := (Y.flatMap (·.2)).flatMap fun w =>
  (setsOf w.name w.bits (w.name ∈ doubled trees)).zipWith (fun (least, most) mark => (w.name ++ mark, { least, most })) ["", "^"]
def stated [Reach] [KL.Menu.Depth] [Hybrid.Bounds] (oracles : List ℕ) (doubled : List String) (weight : String → Atom) :
    P (Array Tensor × Format) := do
  let advice ← fresh; require (advice ∉ oracles) "advice"
  let ((_, facts), x) ← ((do format weight; wordsInRange : G Unit).run { doubled }).run { advice }; pure (facts.identities, x)
variable (K : Class) (Y : Shapes) (lines : String)
def Class.usual : Bool := K.host.picks = 24 ∧ K.host.grain ∈ [256, 384] ∧ K.host.budgets ≠ [] ∧ K.cells.most = 8110096 ∧
  (@KL.Llama.soft K.depth.reach K.cells 0).weight 0 = 8110096
def Class.proved : Readable.F Tie := do
  let (channels, B, oracles, all) ← K.declared Y; let trees := (K.laid Y).2.1
  let _ := K.depth lines; let _ := K.outline channels; let _ := K.reach
  require K.usual "sizes"
  proveTiled (oracles.zip trees) (setsBy trees Y) within <|
    stated oracles (doubled trees) fun name => (all.weights.find? (·.name = name)).get!
/-- **The commit proof of a class** serves the batches of all lengths. With several lengths there are more labels to test,
under more work. -/
def Class.commitProof (file : ℕ) : Text :=
  let lengths := K.host.budgets.filter (·.head! = 0); let (frame, _, words) := K.laid Y
  let work := if lengths.length = 1 then 13 else 14 + largest (lengths.map (ceilDiv ·[2]! 8))
  .mk (K.with { Parameters.seldom K.cards true true with work }) <| blind =<< Tie.finish =<< do
    stackSteps (frame.stack 1 512) (startIndex file) file (K.proved Y lines) 1 (← modelWords, words)
end Readable.Menu
