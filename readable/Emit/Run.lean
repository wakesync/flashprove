-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program emit reads and writes files. Not proved. -/
import Emit.Regroup
import Emit.Room
import Conform.Run
import FV.Lower.Note
import FV.Lower.Twin
import KL.BondMain
namespace Readable.Emit
open KL KL.Klv KL.Shell Conform

abbrev Words := String → Option String
/-- The words of klv keep and klo keep are taken; most aren't read. -/
def wordsOf (words : List String) : IO Words := do
  let texts := ["pin", "batch"] ++ Main.textKeys
  return ((← keyed (["ends", "spec", "seal", "oseal", "gseal"] ++ Main.specKeys ++ texts ++ texts.map ("b." ++ ·)) words).lookup ·)
/-- A key's words call the circuits tape0, tape3 and tape7. -/
def tapeOf (r : Room) (d : ℕ) : ℕ := if d = r.inputs.modelFile then 3 else if d = r.inputs.guardFile then 7 else 0
/-- ends has the last digits of the eight labels, in the order of emit labels. All keys must print one digest for one file. -/
def givenFor (r : Room) (opt : Words) (whole := true) : IO (String → Option ByteArray) := do
  let given ← r.circuits.mapM fun d => return (toString d, ← read (← Main.needed opt s!"tape{tapeOf r d}"))
  let ends ← ((opt "ends").toList.flatMap (·.splitOn ",")).mapM fun x => Main.digest (fun _ => x) "ends"
  if whole ∧ ends.length ≠ 8 then wrong "ends= takes eight digests"
  let named := [(r.inputs.modelFile, 0, 1), (r.safeguard, 2, 2), (r.inputs.guardFile, 3, 3), (r.inputs.batchFile, 4, 5)] ++ r.root.toList.map (·.number, 6, 7)
  let all := given ++ named.map fun (n, i, j) => (toString (10000 + n), ends.getD i .empty ++ ends.getD j .empty)
  if whole then for (name, a) in all do IO.println s!"file {name} {Main.hex (Quick.Run.L (Hash.blake false a))}"
  pure (all.lookup ·)
/-- The labels without their last 64 digits. The circuits aren't checked. -/
def fronts (r : Room) (opt : Words) : IO UInt32 := do
  let files := filesOn (← givenFor r opt false); let K := r.shown (← IO.ofExcept (key r.inputs)); let N := r.labels files K
  let twin ← r.root.toList.flatMapM fun R => do
    let T := r.twinLabels files R K (← IO.ofExcept (r.twin R K)); pure [("root", T.proofLabel true), ("twin", T.batchLabel)]
  for (name, l) in [("weights", N.proofLabel false), ("weights.index", N.indexLabel false), ("safeguard", N.proofLabel true),
      ("safeguard.index", N.indexLabel true), ("batch", N.batchLabel), ("batch.index", N.batchIndexLabel)] ++ twin do
    IO.println s!"{name} {String.ofList ((l.take (l.length - 64)).map (·.toChar))}"
  return 0
/-- Room.bytecode up to the lowering. -/
def emit (r : Room) (out twinOut : String) (opt : Words) : IO UInt32 := do
  let need := Main.needed opt; let t ← IO.monoMsNow
  let (a₁, a₂, a₃) := (← read (← need "seal"), ← read (← need "oseal"), ← read (← need "gseal"))
  let (a, twin) ← match r.written (← givenFor r opt) FV.Note.mark FV.Note.twinMark with | .ok x => pure x | .error why => refuse why
  let put file (sealed : Option ByteArray) := sealed.elim (refuse "an index record doesn't pass") (Main.written file · t)
  for b in twin do discard (put twinOut (Bond.sealing (Hash.blake false b) b (stamped ((readKept b).elim [] (·.papers.model.indexFrame)) a₂)))
  put out (Entry.sealingAll FV.Note.mark (Hash.blake false a) a (Entry.packSeals a a₁ a₂ a₃))
/-- Writes OUT/tapeD/addresses and steps, as klt tape does, or given schedules only theirs, with what goes before each one's second line. -/
def circuits (r : Room) (out : String) (opt : Words) : IO UInt32 := do
  let K ← IO.ofExcept (key r.inputs)
  for (P, roles) in [(K.safeguard.commit, ["gonce", "gonce2"]), (K.weights.commit, ["once", "once2"]), (K.batch, ["batch", "again"])] do for c in P.circuit do
    if (opt roles[0]!).isNone ∧ ["gonce", "once", "batch"].any (opt · ≠ none) then continue
    let home := s!"{out}/tape{tapeOf r c.file}"; IO.FS.createDirAll home
    for role in roles do for file in opt role do
      let some (_, _, _, part, _, _, data) ← Main.side (ℕ × KL.Code × (ℕ × ℕ × ℕ × ℕ × List ℕ) × KL.Part × List Cert × List ℕ × List (ℕ × Main.Given)) file | wrong s!"no {file}"
      let some l := c.regroup P part data | refuse s!"{file} has no circuit"
      write s!"{home}/{role}" s!"regrouped {((claims l).run {}).2.s}".toUTF8
    let some m := c.compiled (P.handed c) P.data | refuse s!"no room in {home}"
    write s!"{home}/addresses" m.addresses; write s!"{home}/steps" m.steps
  return 0
/-- The set fastest-8K lies in Sets/Fastest8K. -/
def among (sets : List (String × List (String × Room))) (set name : String) (_ : Words) : IO Room :=
  ((sets.find? (·.1.toLower = (set.replace "-" "").toLower)).bind (·.2.lookup name)).elim (wrong "there is no such key") pure
/-- Given the keys by set and name. -/
def run (find : String → String → Words → IO Room) (args : List String) : IO UInt32 := do
  let (words, rest) := Main.parted args; let opt ← wordsOf words
  match rest with
  | ["labels", set, name] => fronts (← find set name opt) opt
  | ["circuits", set, name, out] => circuits (← find set name opt) out opt
  | [set, name, out, twinOut] => emit (← find set name opt) out twinOut opt
  | _ => wrong "emit SET KEY OUT TWINOUT ends=A,..,H tape0= tape3= tape7= seal= oseal= gseal=: sealed files for the klv, klo and lower of this folder
emit labels SET KEY tape0= tape3= tape7=
emit circuits SET KEY OUT [batch= again= once= once2= gonce=]"
end Readable.Emit
