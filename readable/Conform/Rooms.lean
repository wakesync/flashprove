-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program conforms, for closed keys. It ends in 0 for yes and in 1 for no. -/
import Conform.Command
import Conform.Room
import Emit.Run
import Present
open Readable Conform KL

def conforms (args : List String) : IO UInt32 := do
  let (words, set :: name :: batch :: twin) := Main.parted args
    | Shell.wrong "conforms SET KEY BATCH [TWIN] ends=A,..,H pin= [b.pin=] .., with the words of klv keep and klo keep"
  let opt ← Emit.wordsOf words; let r ← Emit.among present set name opt
  named set name (twin ≠ []) words
  let files ← Emit.givenFor r opt; let texts ← pinnedTexts batch opt
  let yes ← match twin with
    | [] => answered (r.conforms files texts) [texts]
    | [twin] => do let texts' ← pinnedTexts twin (second opt); answered (r.twinConforms files texts texts') [texts, texts']
    | _ => Shell.wrong "there is one twin"
  if yes ∧ twin ≠ [] ∧ !r.mode.compared then IO.println "the outputs of circuits weren't compared"
  IO.println (Main.yes yes); pure (if yes then 0 else 1)
def main (args : List String) : IO UInt32 := do IO.Process.forceExit (← Shell.start conforms args).toUInt8
