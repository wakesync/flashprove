-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeMain.lean: klv tape, which writes the tapes of a program's laws. Untrusted. -/
import KL.Bridge
import KL.Sheet
namespace KL.Main
open KL.Tape KL.Parse
def taping (part : KL.Part) (given : List (ℕ × Given)) (file out : String) (check : Bool) (boxes : Bool := false) : IO UInt32 := do
  let pub (files : List (ℕ × ByteArray)) := Bridge.publicOf part (given.filterMap fun q => match q.2 with
    | .dense l => some (q.1, .dense l) | .pick l => some (q.1, .pick l) | .digit d low width => some (q.1, .digit ((files.lookup d).getD .empty) low width) | _ => none)
  let first := pub []
  let names := Std.HashMap.ofList ((← IO.FS.lines (file ++ ".names") <|> pure #[]).toList.filterMap fun l => match l.splitOn " " with
    | "leaf" :: n :: w => some (n.toNat!, (" ".intercalate (w.takeWhile (!·.startsWith "("))).map fun c => if c.isDigit then '#' else c) | _ => none)
  let laws := part.laws.flatMap (·.gives.debts); let mut made := []; let mut good := true
  for law in laws do
    let .follows src [] needs gives := law | continue
    let some (g, last, i) := aim needs gives | IO.println "a law of another form"; continue
    let some (.digit d ..) := (src.lookup (g.D.headD 0)).bind (given.lookup ·) | IO.println "no digits"; continue
    let t ← IO.monoMsNow; let w := g.wires .empty
    let some (nodes, ends, outs) := (let bs := if boxes then Even.boxes first src else []; graph (Even.tapeData first src bs) g needs last (i.top + 1) (16 * min bs.length 1)) | IO.println s!"tape {d}: NO"; good := false; continue
    let inputs := match needs.head?.bind (·.terms.getLast?) with | some ⟨_, _, (_, [_, a]) :: _⟩ => a.most + 1 | _ => 0
    let s := seating nodes.nodes (outs.filterMap id) 8; let slots (q : ℕ × ℕ × ℕ) := q.1 + 2 * q.2.1 + 16 * q.2.2; let all := Tape.tally s 0 s.size
    IO.println s!"tape {d}: {slots all + 16 * outs.size} gates, records {[all.2.2 + outs.size, all.2.1, all.1, inputs]}, room {[w.n16, w.n2, w.start - w.n16 - w.n2, w.stop - w.start].map (w.C * ·)}, sizes {yes g.ok}, {← since t}"
    let bill := (ends.zip (#[0] ++ ends.map (·.2))).map fun q => (q.1.1, slots (Tape.tally s q.2 q.1.2))
    let kinds := bill.foldl (fun (m : Std.HashMap String ℕ) q => m.alter (names.getD q.1 "") (some <| ·.getD 0 + q.2)) {}
    IO.println s!"  {(kinds.toArray.qsort (·.2 > ·.2)).extract 0 16}\n  leaves {((bill.filter (999 < ·.2)).qsort (·.2 > ·.2)).extract 0 24}"
    let some m := lay w inputs nodes outs | IO.println "  NO room"; good := false; continue
    IO.FS.createDirAll s!"{out}/tape{d}"; for (f, a) in [(s!"{out}/tape{d}/addresses", m.addresses), (s!"{out}/tape{d}/steps", m.steps)] do unless (← (some <$> Shell.read f) <|> pure none) = some a do Shell.fresh f; Shell.write f a
    IO.println s!"  {m.steps.size / 16} steps, depth {(ranks { w with a := m.addresses }).foldl max 0}, {← since t}"; made := (d, m.addresses) :: made
  let second := pub made
  if check then for law in part.laws.filter Even.taped do
    let t ← IO.monoMsNow; let y ← IO.lazyPure fun _ => Even.tapeLaw second (high + 2) part.laws law
    IO.println s!"law: {yes y}, {← since t}"; good := good ∧ y
  return if good then 0 else 1
/-- Writes OUT/tapeD/addresses and steps, and prints the gates by kind of define. With check, it tries both laws on these files; with boxes, long programs get fewer gates. -/
def tape (file out : String) (check : Bool) (boxes : Bool := false) : IO UInt32 := do
  let some (_, _, _, part, _, _, given) ← side (ℕ × Code × (ℕ × ℕ × ℕ × ℕ × List ℕ) × KL.Part × List Cert × List ℕ × List (ℕ × Given)) file | throw (.userError "no file")
  taping part given file out check boxes
def tapeMain : List String → IO UInt32 | file :: out :: rest => tape file out ("check" ∈ rest) ("boxes" ∈ rest) | _ => pure 2
end KL.Main
