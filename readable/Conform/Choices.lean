-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Files of choices: a line has a name and numbers. -/
import Protocol.Program
namespace Readable.Conform

def readChoices (file : String) : IO Choices := do
  let lines ← IO.FS.lines file
  return lines.foldr (init := {}) fun l m => let words := (l.splitOn " ").filter (· ≠ ""); let key := words.takeWhile (!·.isNat)
    m.alter (" ".intercalate key) fun a => some ((words.drop key.length).map (·.toNat!) :: a.getD [])
/-- All files of these folders (with commas between) by name; the first counts. The batch's program has the file of its key, and
a root that of a link. -/
def choicesIn (folders key : String) : IO (String → Choices) := do
  let files ← (← (folders.splitOn ",").flatMapM fun x => (·.toList) <$> System.FilePath.readDir x).filterM (notM ·.path.isDir)
  let all ← files.mapM fun x => return (x.fileName, ← readChoices x.path.toString)
  pure fun name => (all.lookup (if name = "proof" then key else if name.startsWith "root" then "link" else name)).getD {}
end Readable.Conform
