-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The command line of the program conform. It ends in 0 for yes and in 1 for no. -/
import Conform.Matches
import Conform.Choices
namespace Readable.Conform
open KL KL.Shell

def pinnedTexts (batch : String) (opt : String → Option String) : IO Main.Sources := do
  let some pin := opt "pin" | wrong "a pin is missing"
  let texts ← Main.sources batch opt
  if Main.hex (Quick.Run.L (Main.pinOf texts)) = pin then IO.println s!"pin {pin}"; pure texts else refuse "these aren't the pinned files"
/-- A no says so if the schedules can't be taken. -/
def answered (yes : Bool) (all : List Main.Sources) : IO Bool := do
  unless yes do for texts in all do match Main.papers texts with
    | .ok (_, true) => pure () | .ok _ => IO.println "the schedules lack a safeguard" | .error why => IO.println s!"the schedules are refused: {why}"
  pure yes
def second (opt : String → Option String) (k : String) : Option String :=
  opt ("b." ++ k) <|> if k ∈ Main.programs ∧ !k.startsWith "g" then opt k else none
/-- It names what is compared. The words of a twin need a twin. -/
def named (set name : String) (twin : Bool) (words : List String) : IO Unit := do
  if !twin ∧ words.any (·.startsWith "b.") then wrong "there are words for a twin, and no twin"
  IO.println s!"{if twin then "twin beside " else ""}key {name} of {set}"
def command (args : List String) : IO UInt32 := do
  let roles := "pin" :: Main.roles ++ Main.further
  let author (work choices name : String) : IO Author := do
    let some work := work.toNat? | wrong "WORK is a number"
    pure ⟨work, ← choicesIn choices name⟩
  let yes ← match args with
    | "check" :: work :: choices :: name :: batch :: words => do
      let l ← keyed roles words
      let texts ← pinnedTexts batch (l.lookup ·)
      answered (conform texts (← author work choices name)) [texts]
    | "twin" :: work :: choices :: name :: batch :: twin :: words => do
      let l ← keyed (roles ++ roles.map ("b." ++ ·)) words
      let (texts, texts') := (← pinnedTexts batch (l.lookup ·), ← pinnedTexts twin (second (l.lookup ·)))
      answered (conformTwin texts texts' (← author work choices name)) [texts, texts']
    | _ => wrong "conform check WORK CHOICES NAME BATCH pin=.. ROLE=FILE .., or \
        conform twin WORK CHOICES NAME BATCH TWIN pin=.. b.pin=.. ROLE=FILE b.ROLE=FILE ..; a yes counts only beside the validity check"
  if yes then IO.println "circuit files weren't tested against their laws and labels"
  IO.println (Main.yes yes); pure (if yes then 0 else 1)
end Readable.Conform
