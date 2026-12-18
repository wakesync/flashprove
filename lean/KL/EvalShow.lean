-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalShow.lean: a network from files, and a pass in print. Untrusted. -/
import KL.EvalFiles
import KL.EvalPass
namespace KL.Eval
open Lean (Json)
variable (S : Scheme) [Load S.Ends] [Load S.Block]
instance : Load (Network S) := ⟨fun s j => Network.mk <$> Load.load s j <*> field s j "layers", ⟨Load.blank, []⟩, none⟩
def line {α} [ToString α] (n : ℕ) (x : Vec α) : String := " ".intercalate ((List.range n).map fun i => toString (x i))
/-- A line for each tap and position, one of logits for each position, and one of saturations. -/
def Network.show {S : Scheme} [Serial S] (N : Network S) (greatest : ℕ) (text : List ℕ) : IO Unit := do
  let p := N.pass greatest text; let n := text.length; let depth := N.layers.length
  for i in List.range (depth + 1) do
    let x := p.taps i; let all := rows n fun t => line (S.d_model N.ends) (S.activation (x t).1)
    for t in List.range n do IO.println (all t)
  let all := rows n fun t => line (S.vocab N.ends) (p.logits t)
  for t in List.range n do IO.println (all t)
  IO.println (line n (vec n fun t => (p.taps depth t).2.toNat))
/-- Tables and curves by name. -/
abbrev Functions := List (String × (List ℚ → List ℚ))
/-- Each line of the file has a name and numbers, and gets a line of values. -/
def Functions.main (F : Functions) (file := "/dev/stdin") : IO UInt32 := do
  let lines ← IO.FS.lines file
  let number (x : String) : ℚ := match x.splitOn "/" with | [a, b] => a.toInt! / b.toInt! | _ => x.toInt!
  let all := rows lines.size fun i => let words := lines[i]!.splitOn " "; (F.lookup words.head!).elim "?" fun f => " ".intercalate ((f (words.tail.map number)).map toString)
  for i in [:lines.size] do IO.println (all i)
  return 0
/-- MEMBER TOKEN .. -/
def showMain (arguments : List String) : IO UInt32 := do
  let (s, j) ← readJson (arguments.headD "")
  let N : Network S ← IO.ofExcept (Load.load s j)
  N.show (← IO.ofExcept (field s j "depth")) (arguments.tail.map String.toNat!); return 0
end KL.Eval
