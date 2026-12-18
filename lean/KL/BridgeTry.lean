-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeTry.lean: names every rule of one branch that a folder of stand-in files doesn't have, and back. A tool. -/
import KL.BridgeFind
import KL.BridgeGuard
import KL.PicksLaid
namespace KL.Bridge
open _root_.KL.Even Spec Parse Ends
inductive Any | dense (l : Array ℤ) | pick (l : Array ℕ) | first (least : Array ℕ) | depth (least : Array ℕ) | digit (a low width : ℕ)
text_of Any
/-- The file, with branch d's rules and tables alone. -/
def loadBranch (file : String) (d : ℕ) : IO (Given × ℕ) := do
  let p : P (ℕ × KL.Part × List (ℕ × Any)) := do
    let h : ℕ × Code × ℕ × ℕ × ℕ × ℕ × List ℕ ← Text.get; let part ← Text.get; let _ : List Cert × List ℕ ← Text.get; pure (h.2.2.2.2.1, part, ← Text.get)
  let (slots, part, data) ← match p { a := ← IO.FS.readBinFile file } with | .ok x _ => pure x | .error e _ => throw (.userError s!"{file}: {e}")
  let named := readNamed (← IO.FS.readBinFile (file ++ ".named")); let mine := Std.HashSet.ofList ((named.filter (·.branch = d)).map (·.id))
  pure (⟨{ part with tables := part.tables.filter (mine.contains ·.T), laws := part.laws.filter (!taped ·), rules := (part.rules.take (d + 1)).mapIdx fun i R => if i = d then R else {} },
    data.filterMap fun q => match q.2 with | .dense l => some (q.1, .dense l) | .pick l => some (q.1, .pick l) | .digit _ l w => some (q.1, .digit .empty l w) | _ => none, named⟩, slots)
/-- Arguments: FOLDER BRANCH, then any of once, batch, back, slow, cut (leaves out rules on tensors that the file lacks). -/
def tryBranch (member : Batch → IO (Model × Naming × Rules)) (args : List String) (laid : List Laid := []) (spread : Option (Batch → List Maps.Pick × List String) := none) : IO UInt32 := do
  let t ← IO.monoMsNow; let dir := args.getD 0 ""; let d := (args.getD 1 "0").toNat!; let m := prime.toNat
  let (once, _) ← loadBranch (dir ++ "/ranges.moves") d; let (batch, slots) ← loadBranch (dir ++ "/proof.moves") d
  let other (x : Named) := args.any fun a => a.startsWith "not=" ∧ x.name.contains (a.drop 4).toString
  let batch := { batch with named := batch.named.map (fun x => if other x ∧ x.kind = "stored" then { x with kind := "table" } else x), part := { batch.part with tables := batch.part.tables.filter fun t => ¬ batch.named.any fun x => x.id = t.T ∧ other x } }
  let free : Free := ((batch.part.data.filter fun q => (batch.data.lookup q.1).isNone ∧ "flat" ∉ args ∧ ("lists" ∈ args → q.2.headD 0 + 1 = slots)).zip ["layout/first", "layout/depth"]).map fun q => (⟨.data, 0, q.2⟩, q.1.1, q.1.2.mapIdx fun i n => ⟨n, 2 * i⟩)
  let spans := free.head?.elim 32 fun q => (q.2.2.getLastD pos).top + 1
  let B : Batch := ⟨8, slots / 8 / (if free = [] then 1 else spans), spans, free ≠ []⟩
  let B := if "eight" ∈ args then (if free = [] then { B with spans := volume (batch.part.own.getD 3 (0, [])).2 / 32 } else B) else if spread.isSome then ⟨1, slots, volume (batch.part.own.getD 3 (0, [])).2 / 32, false⟩ else B
  let (maps, large) := spread.elim ([], []) (· B); let free := free ++ Maps.found batch.part batch.data maps
  for q in maps do unless (free.lookup q.name).any (q.lies batch.part batch.data ·.1) do IO.println s!"* no map {q.name.key} {q.name.layer} {q.rows + 1} {q.columns + 1}"
  let (S, N, promised) ← member B; let N := S.naming N; let b := Maps.lean large S.branch; let Z := S.toTerms; let own := batch.part.own.map (·.1)
  let keep (X : Given) (R : Rules) : Rules := let f := found (X.advised fun k => if k = d then some (N, b.once) else none) d N [] [b.once, b.rules]
    let ok (n : Nm) := n.kind = .data ∨ n.kind = .own ∨ f.entries.contains n
    ⟨R.zero.filter fun a => (uses a []).all (ok ·.1), R.bits.filter (ok ·.1.table), R.within.filter (ok ·.1)⟩
  if "lost" ∈ args then for (X, R) in [(once, b.once), (batch, b.rules)] do
    let f := found (X.advised fun k => if k = d then some (N, b.once) else none) d N [] [b.once, b.rules]
    for n in ((usesOf R).map (·.1)).eraseDups do if n.layer < 3 ∧ n.kind ≠ .data ∧ n.kind ≠ .own ∧ ¬ f.entries.contains n then IO.println s!"lost {n.layer}:{n.key} {(f.line none n).map (·.axes.map fun a => (a.1, a.2.top + 1))}"
  let b := if "cut" ∈ args then { b with once := keep once b.once, rules := keep batch b.rules } else b
  let at' {α : Type} (none x : α) : List α := List.replicate d none ++ [x]
  let L := named ((readLaid (← IO.FS.readBinFile (dir ++ "/all.laid"))).filter (fun _ => laid.isEmpty) ++ laid) (at' ({}, []) (N, [b.once, b.rules]))
  IO.println s!"read, {(L.laid.headD []).length} entries, {B.slots} slots of {B.spans} spans, {(← IO.monoMsNow) - t} ms"; (← IO.getStdout).flush
  let mut n := 0
  for (name, X, keys, free, owns, data, tabs, R, other, more) in [("once", once, [], [], [], b.onceData, [], b.once, b.rules, {}), ("batch", batch, Z.keys, free, mask :: own, b.data, b.tabs, b.rules, b.once, (if "cut" ∈ args then keep batch promised else promised) ++ holder slots)] do
    if name ∉ args ∧ ("once" ∈ args ∨ "batch" ∈ args) then continue
    let (H, e) := hints X keys (at' ({}, [], [], {}, {}) (N, data, tabs, R, other)); let pub := publicOf X.part X.data; let at'' key := own.getD (keys.idxOf key) mask
    IO.println s!"hints {e.length} {(H.data d).length} {(H.views d).cells.length}, {(← IO.monoMsNow) - t} ms"; (← IO.getStdout).flush
    for a in args do if a.startsWith "show=" then for x in X.named do if x.name = (a.drop 5).toString then for c in (X.part.rules.getD d {}).claims do if x.id ∈ ids c.terms then IO.println s!"CLAIM {showE (H.views d).route.say ⟨none, [], c.terms⟩}"
    if "names" ∈ args then (for f in e do IO.println f); continue
    let .ok (x : ℕ × ℕ × List Props) _ := (Text.get : Parse.P _) { a := ← IO.FS.readBinFile (dir ++ if name = "once" then "/ranges.plans" else "/proof.plans") } | throw (.userError "plans")
    let X := if "bare" ∈ args then { X with part := { X.part with tables := [] } } else X
    if "laws" ∈ args then
      let say := (H.views d).route.say; let debt : Debt → String | .within a s lo hi => s!"within {say a} {s} {lo} {hi}" | .among a s V n => s!"among {say a} {s} {V} {n}" | .format => "format" | _ => "other"
      let D := H.defs pub
      for l in X.part.laws do if let f :: _ := lawsFaults guide m { X.part with laws := [l] } pub H D free L.tidy then
        IO.println s!"* law {f} {l.needs.debts.map debt} {l.needs.claims.map fun c => showE say ⟨none, [], c.terms⟩} GIVES {l.gives.debts.map debt} {l.gives.claims.map fun c => showE say ⟨none, [], c.terms⟩}"
      if name = "once" then for q in L.tidy do unless shows (X.part.rules.getD d {}) q do IO.println s!"* not shown {q.2} {showE say q.1}"
      continue
    if "blocks" ∈ args then
      let H := H.shared X keys (at' ([], {}) (tabs, R)); let A := stage guide m (H.names d) data L d pub (H.defs pub) (H.data d) free (H.blocks d)
      for (b, k) in (H.blocks d).zipIdx do if (A.blocks.getD k none).isNone then
        for g in b.goals do for f in zeroAt guide m A.N (Even.scene guide m b.hyps.toArray A.defs [] [] b.route) b.cond b.ps g do IO.println s!"* block {k}: {f}"
    let all := if "back" ∈ args then (partBack guide m L X.part pub H free at'' owns (fun k => if k = d then untidy pub (if name = "once" then L.tidy else []) ((X.part.rules.getD d {}).add (x.2.2.getD d {})) else {}) (backs X m H fun k => if k = d then R ++ more else {}) (at' ([], {}) (data, R ++ more)))
      else let H := if "slow" ∈ args then H else H.shared X keys (at' ([], {}) (tabs, R))
        ((if name = "once" then (wholeFaults L X.part.rules).filter (·.contains s!"branch {d}") else []) ++ partFaults guide m L X.part pub H free at'' owns (at' ([], [], {}) (data, tabs, R)))
    for f in e.map ("name " ++ ·) ++ all.filter fun f => (List.range d).all fun k => ¬ f.startsWith s!"branch {k}" do IO.println s!"* {name}: {f}"; n := n + 1
  IO.println s!"{n} faults, {(← IO.monoMsNow) - t} ms"
  return 0
end KL.Bridge
