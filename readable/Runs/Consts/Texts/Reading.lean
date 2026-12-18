-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Quote
/- Closed terms from the files in examples. -/
open Lean KL KL.Dsl
namespace Consts
def sample (x : String) := IO.FS.readFile s!"../examples/{x}"
def specIn (model rules : String) : IO Spec := do IO.ofExcept (readWritten [← sample s!"{model}.model", ← sample s!"{rules}.constraints"])
/-- The canonical texts and the blocks; with files, also spec, contents and the resolved spec. -/
def readSpec (model rules : String) (files : Option (List String)) : CoreM Unit := do
  let n := (← getCurrNamespace).str; let spec ← specIn model rules
  quoted (n "A") (← IO.ofExcept spec.text); quoted (n "M") (← IO.ofExcept spec.modelAlone.text); quoted (n "G") (← IO.ofExcept spec.inner.guardText); quoted (n "blocks") spec.blocks
  if let some files := files then
    let contents := readFiles (← files.mapM (sample s!"{·}.constants"))
    quoted (n "spec") spec; quoted (n "contents") contents; quoted (n "read") (spec.inner.resolved contents)
/-- The parameters and the text of each key. -/
def readKeys (model rules par : String) : CoreM Unit := do
  let n := (← getCurrNamespace).str; let spec ← specIn model rules; let par := Value.node "protocol" (← IO.ofExcept (readProtocol (← sample s!"{par}.par")))
  quoted (n "parameters") par true; quoted (n "texts") (← IO.ofExcept ((par.field "keys").items.mapM (keyText spec par))) true
end Consts
