-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslMain.lean: the program kld, which reads specs. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslCheck
import KL.NearWalk
import KL.DslTranslate
import KL.EvalFitsMember
namespace KL.Dsl

/-- The canonical text of a file with one block. -/
def canonicalText (text : String) : Except String String := do
  match ← parse text with
  | [.protocol ..] => readProtocol text >>= protocolText
  | [.constraints ..] => readBlock text >>= (·.text)
  | source => need (source.all (·.isModel)) "one block is due" *> (readModel text >>= (·.text))
def whole (texts : List String) : Except String Spec := do
  let spec ← readWritten texts
  discard spec.text
  return spec
def proved (texts : List String) : Except String Spec := do
  let spec ← whole texts
  need (spec.proves.isSome || spec.families.all (·.variants = [])) "the model has variants: write prove MODEL.NAME"
  return spec
def parametersIn (text : String) : Except String Value := do discard (canonicalText text); return .node "protocol" (← readProtocol text)
def verdict (spec : Spec) (files : List (String × Value)) (parameters : Value) : String × UInt32 :=
  match spec.check files parameters *> spec.outerOffered *> need (spec.blocks.isEmpty || spec.decoding.score.isSome || spec.judging.isSome) "one Scored is due" *> (spec.inner.resolved files).offered *> spec.paired *> (spec.inner.resolved files).walk *> if ((parameters.field "commitment").field "toy").isWord "true" then pure () else (spec.filled files).carded with
  | .ok _ => ("provable\n", 0)
  | .error why => ("no: " ++ why ++ "\n", 1)

/-- The output, and the exit code: 0 for yes, 1 for no, 2 for a refused text. -/
def answer (files : List (String × Value)) : String → List String → Except String (String × UInt32)
  | "check", texts => do
    let (parameters, others) := texts.partition fun text => parse text matches .ok [.protocol ..]
    pure (verdict (← whole others) files ((← parameters.mapM parametersIn).headD (.list [])))
  | "walk", texts => do
    let spec ← whole texts
    pure (match spec.check files *> (spec.resolved files).walk with | .ok U => (Parse.put U ++ "\n", 0) | .error why => ("no: " ++ why ++ "\n", 1))
  | "near", texts => do pure (match ((← whole texts).inner.resolved files).near with | .ok _ => ("near\n", 0) | .error why => ("no: " ++ why ++ "\n", 1))
  | "whole", texts => do let spec ← proved texts; pure ((← spec.text) ++ (← spec.digest) ++ "\n", 0)
  | "blocks", texts => do pure (← (← proved texts).text, 0)
  | "keys", parameters :: texts => do
    let parameters ← parametersIn parameters
    pure ("----\n".intercalate ((commitmentText parameters ++ "\n") :: (← (parameters.field "keys").items.mapM (keyText (← proved texts) parameters))), 0)
  | "scores", texts => do
    let rule := (← whole texts).decoding
    need rule.known "a level that no score has"
    pure (s!"[{rule.mask}, {rule.hottest}]\n", 0)
  | "syntax", [text] => do pure (print (← parse text), 0)
  | "print", [text] => do pure (← canonicalText text, 0)
  | "digest", [text] => do pure (hexOf (digestOf (← canonicalText text)) ++ "\n", 0)
  | "file", [bytes] => do need (readData bytes).isSome "no array of integers in the one form"; pure (fileDigest bytes ++ "\n", 0)
  | "fits", [member, spec] => do
    let written ← whole [spec]
    let spec := written.resolved files
    let member ← whole [member]
    let each (x : Spec) : List Spec := let n := x.families.head?.elim 0 (·.variants.length)
      if x.proves.isSome ∨ n = 0 then [x] else (List.range n).map fun k => { x with proves := some k }
    let fit (a b : Spec) := Eval.fitsTight (a.resolved files) (b.resolved files)
    match (each written ++ each member).forM (·.check files) *> fit member written <* ((each member).zip (each written)).forM fun (a, b) => discard (fit a b) with
    | .ok (family, values) => pure (fitJson spec family values, 0)
    | .error mismatch => pure ("no: " ++ mismatch ++ "\n", 1)
  | _, _ => throw "usage: kld print | digest | syntax | file FILE; kld check SPEC.. [PAR]; kld blocks | whole | scores | walk | near SPEC..; kld keys PAR SPEC..; kld fits MEMBER MODEL; kld batch. SPEC.. have the model and its constraints; a folder among the arguments holds the files of numbers, under any names; under their digests they may lie beside the texts, or in files/ there"

def run (command : String) (paths : List String) : IO (String × UInt32) := do
  let read (path : System.FilePath) : IO (Option String) := (String.fromUTF8? <$> IO.FS.readBinFile path) <|> pure none
  let folders ← paths.filterM fun path : String => System.FilePath.isDir path
  let data ← folders.flatMapM fun folder : String => do (← System.FilePath.readDir folder).toList.filterMapM (read ·.path)
  let texts ← (paths.filter (· ∉ folders)).mapM fun path : String => read path
  let named := (texts.flatMap fun text => ((text.getD "").splitOn "0x").tail.map (·.take 64 |>.toString)).eraseDups.filter (·.all isHex)
  let near := (paths.filterMap fun path : String => System.FilePath.parent ("." / path)).eraseDups.flatMap fun folder => [folder, folder / "files"]
  let data := data ++ (← near.flatMapM fun folder => named.filterMapM fun digits : String => read (folder / digits))
  match (texts.mapM fun text => text.elim (throw "a file is missing or isn't ASCII") pure) >>= answer (readFiles data) command with
  | .ok result => pure result
  | .error message => pure ("refused: " ++ message ++ "\n", 2)

/-- With batch, each line of the input is a command with its files, and a line ==== follows each answer. -/
def main (arguments : List String) : IO UInt32 := do
  if arguments = ["batch"] then
    for line in (← (← IO.getStdin).lines) do
      let words := (line.splitOn " ").filter (· ≠ "")
      IO.println ((← run (words.headD "") words.tail).1 ++ "====")
    return 0
  let (text, code) ← run (arguments.headD "") arguments.tail
  IO.print text
  return code

end KL.Dsl
