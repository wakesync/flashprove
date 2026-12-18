-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the program conform decides for one key. -/
import KL.ConformSound
import Conform.Whole
import Protocol.Verifier
import KL.KlvPin
import KL.KeptText
namespace Readable.Conform
open KL KL.Klv

/-- What the author of a description adds. -/
structure Author where
  queryWork : ℕ
  choices : String → Choices
/-- With two verdicts only the last bit is shown. -/
def inputsOf (T : Papers) (lineup : Ends.Lineup) (a : Author) : Inputs :=
  { a, T with lineup, packed := 1 < T.spans, unshown := if T.verdicts = 2 then .range 64 else []
              rowLength := T.model.code.len - T.model.tail, symbols := T.model.code.n }
def listed (x : Inputs) : String := s!"slots {x.slots}, packed {x.packed}, scores {x.scores}, hottest {x.hottest}, \
  unshown {x.unshown.length}, row {x.rowLength}, code {x.symbols}, work {x.queryWork}\nterms {Parse.put x.terms}\n\
  settings {Parse.put x.lineup}"
def filesIn (texts : Main.Sources) (d : ℕ) : ByteArray := (texts s!"tape{d}").getD .empty
def conform (texts : Main.Sources) (a : Author) : Bool :=
  match Main.papers texts with
  | .ok (T, true) => let x := inputsOf T (Bridge.laidBy (Main.laidOf texts)).lineup a
    dbgTrace (listed x) fun _ => match key x with
      | .error why => tell why false
      | .ok K => whole (filesIn texts) T K (fun _ => (prove ·))
  | _ => false
end Readable.Conform
