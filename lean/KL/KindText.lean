-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindText.lean: the file of certificates as text, and a program that tries one. Untrusted. -/
import KL.KindTop
import KL.Parse
namespace KL.Parse
open KL.Sorting KL.Run KL.Dist
set_option linter.unusedVariables false
text_of Tab Mx Rn De Ce Bo Tr Shape Rare
/-- The distance carries 2 ^ 32 for each held sum of a block. -/
instance : Text Far := ⟨do let h ← get; let w ← nat; pure ⟨h, w % 2 ^ 32, ← get, ← get, ← get, ← get, .rev (.ofNat _ (w / 2 ^ 32))⟩, fun r => put (r.shape, r.d + 2 ^ 32 * r.hashed.rev, r.e, r.mixes, r.tree, r.boxes)⟩
/-- What follows the three lists isn't read. -/
instance : Text Proofs := ⟨do pure ⟨← get, ← get, ← get <* modify fun s => { s with pos := s.a.usize }⟩, fun P => put (P.tabs, P.far, P.rare)⟩
def tryProofs (args : List String) : IO UInt32 := do
  let P ← IO.ofExcept (read Proofs (← IO.FS.readBinFile args.head!))
  let timed (s : String) (f : Unit → Bool) : IO Bool := do
    let t ← IO.monoMsNow; let b ← IO.lazyPure f; IO.println s!"{s} {b} {(← IO.monoMsNow) - t} ms"; pure b
  unless ← timed "tables" fun _ => allTasks Tab.ok P.tabs do IO.println (P.tabs.zipIdx.filterMap fun t => if t.1.ok then none else some t.2)
  for r in P.far do
    unless ← timed s!"far {r.shape.S} {r.shape.sides} {r.d} {r.hashed} {r.e}" fun _ => r.ok P.tabs do
      if ok : r.shape.ok then
        let m := r.shape.mat ok
        IO.println s!"{m.sane} {rowOK m r.d r.e r.tree (r.boxes.map (·.1))} {r.mixes.map (Mx.ok r.hashed (kapOf m.A) (rhoOf m.A))}"
        for b in r.boxes do
          unless boxOK P.tabs r.mixes m b.1 b.2.1 b.2.2.1 b.2.2.2 do
            IO.println s!"{put b.1} cells {b.2.2.2.map (cellOK m b.1 b.2.2.1)} dealings {b.2.2.1.map fun d => dealOK P.tabs r.mixes b.1 d.tn d.T d.tmn d.first (m.dl d.who) d}"
  for r in P.rare do discard (timed s!"rare {r.shape.S} {r.shape.sides} {r.e}" fun _ => r.ok)
  pure 0
end KL.Parse
