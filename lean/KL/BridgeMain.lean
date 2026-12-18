-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeMain.lean: the program klb: a layout's digest, and the rules of a line-up that the files don't have. A tool. -/
import KL.BridgeTry
import KL.BridgeLabels
import KL.BridgeKlv
import KL.BridgeKlvBlank
import KL.LineupTotal
namespace KL.Bridge
open Spec Ends
def main (args : List String) : IO UInt32 := do
  if let "digest" :: kind :: file :: n :: len :: e :: slack :: skip :: rows :: tail :: question := args then
    let a ← IO.FS.readBinFile file; let (U, l) := readSetup a
    if l.isEmpty ∧ (((String.fromUTF8? a).getD "0 weight").splitOn "\n").any (fun x => (x.splitOn " ").getD 1 "" ∈ ["weight", "guard"]) then IO.eprintln s!"{file} can't be read"; return 1
    IO.println (String.fromUTF8! (hexDigest ((laidAt U l).reading (kind ≠ "model") ⟨n.toNat!, len.toNat!, e.toNat!, slack.toNat!, skip.toNat!⟩ rows.toNat! tail.toNat! (l.foldl (max · <| ·.branch + 1) 0) ⟨(question.headD "23").toNat!, (question.getD 2 "0").toNat! % 2 = 1, (question.getD 3 "0").toNat!, (question.getD 4 "0").toNat!, (question.getD 2 "0").toNat! / 2 % 4, (question.getD 2 "0").toNat! / 8 % 2 = 1, (question.getD 2 "0").toNat! / 16 % 2 = 1, (question.getD 2 "0").toNat! / 32 % 2 = 1, lengthOf ((question.getD 2 "0").toNat! / 64 % 1024), .ofWord ((question.getD 2 "0").toNat! / 2 ^ 16), (question.getD 5 "").toNat?⟩ (question.getD 1 "0").toNat!)).toByteArray)
    return 0
  let [dir, d] := if args.head? = some "digest" then [] else args.take 2 | IO.println "klb digest model|guard FILE n len e slack skip rows tail [question [index rows [marked+2pool+8strict+16anchored+32clamps heats members [start token]]]] (it leaves out tensors that the line-up doesn't read; kit.py tests for them) | klb FOLDER BRANCH [question= marked strict anchored clamps heats= members= start=] [guard|blank|shapes] (as KL/BridgeTry; the planner's two layouts go in as all.laid and guard.laid; a file lineup heads the first)"; return 2
  let (U, l) := readSetup ((← IO.FS.readBinFile (dir ++ "/lineup") <|> pure .empty) ++ (← IO.FS.readBinFile (dir ++ "/all.laid"))); let l := l ++ (readSetup (← IO.FS.readBinFile (dir ++ "/guard.laid") <|> pure .empty)).2; let three := l.any (·.branch = 2); let d := d.toNat!
  let opt (k : String) := args.findSome? fun a => if a.startsWith k then (a.drop k.length).toNat? else none
  let q : Manner := ⟨(opt "question=").getD 23, "marked" ∈ args, (opt "heats=").getD 0, (opt "members=").getD 0, 0, "strict" ∈ args, "anchored" ∈ args, "clamps" ∈ args, none, {}, opt "start="⟩; let all := (U.members three oneSlot q).map (·.ends)
  let some S := all[d]? | return 2
  if "guard" ∈ args then
    let (X, _) ← loadBranch (dir ++ "/guard.moves") 0; let m := prime.toNat; let L := (laidAt U l).safeguard d; let pub := publicOf X.part X.data
    let n := lengthsIn l; let g := guardingAt all n
    let H := rawHints X m (L.laid.headD []) (rawNaming (S.naming ((U.namings three oneSlot).getD d {})) n q.question) [] (g.raw ++ g.each d) {}
    let check (R : Rules) := partFaults Even.guide m L X.part pub H [] (fun _ => wts) [] [([], [], R)]
    IO.println (check (g.each d) ++ if d ≠ 0 then [] else check g.raw ++ partBack Even.guide m L X.part pub H [] (fun _ => wts) [] (fun _ => X.part.rules.headD {}) (backs X m H fun _ => g.raw) [([], g.raw)])
    return 0
  let blank (b : Blank) := let L := laidAt U l; let l := L.laid.getD d []; let s := [2 ^ 30, 2 ^ 20]; (blankFaults prime.toNat wts s l L.word d [] b (if L.tidy.isEmpty then spread prime.toNat s l L.word d b else []) l (labelled prime.toNat l b)).take 20
  if let some W := U.whole ⟨8, 1, 32, true⟩ q then
    IO.println s!"ends {decide S.ok} {decide W.ends.shares} {decide W.ok}, {wholeFaults (laidAt U l).toLayout (← loadBranch (dir ++ "/ranges.moves") 0).1.part.rules}, {blank W.blank}"; return 0
  if (U.late oneSlot q).isSome then
    IO.println s!"ends {decide S.ok}, {wholeFaults (laidAt U l).toLayout (← loadBranch (dir ++ "/ranges.moves") 0).1.part.rules}, {blank (U.lateMore oneSlot q).2}"; return 0
  let some H := (U.honests three)[d]? | return 2
  IO.println s!"line-up {U.ok oneSlot}{U.why oneSlot false} {U.served && plainClass (laidAt U l)}{U.why oneSlot true}, ends {decide S.ok} {decide (S.at ⟨8, 1, 48, true⟩ q).shares} {decide (S.fits H.toHonest H.most)}"
  if let (true, .menu P D) := (args.contains "uncut", U) then let X := Menu.more D; IO.println (Menu.uncut X.cut ((Menu.laced D).once ++ X.rules), Menu.uncut X.cut ((Menu.laced D).rules Menu.farthest)); return 0
  if let (true, .menu P D) := (args.contains "shapes", U) then IO.println ((Menu.Shape.usual P).map fun s => blank (Menu.blank (Menu.families D) s (Menu.more D) ++ S.endsBlank)); return 0
  if let (true, some f) := (args.contains "blank", sampledAt (laidAt U l) [2 ^ 30, 2 ^ 20] q (if U.spread then Menu.farthest else oneSlot)) then IO.println (f.take 20); return 0
  if "blank" ∈ args then IO.println (blank (H.blank ++ S.endsBlank)); return 0
  tryBranch (fun B => do
    if U.spread then IO.println s!"sizes {U.suits B} {U.roomy B} {decide (S.at B q).ok} {decide ((S.at B q).fits H.toHonest H.most)}"
    pure (S.at B q, (U.namings three B).getD d {}, H.promised B)) args l (if U.lengthy then some fun B => (U.maps B q, U.large B) else none)
end KL.Bridge
