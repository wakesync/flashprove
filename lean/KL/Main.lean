-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Main.lean: the program klv. It reads files and prints; KL/Entry has the rest. Not proved. -/
import KL.EntrySplit
import KL.RequestEntry
import KL.EntryTold
import KL.KindText
import KL.Shell
import KL.Mark
import KL.IndexPlain
import KL.OnceKlv
import KL.EntryName
import KL.EntrySpec
import KL.OnceEntry
import KL.OnceCommit
import KL.EntrySides
import KL.JudgeTie
namespace KL.Main
open KL.Run KL.Hash KL.Klv KL.Entry KL.Shell FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)

/-- The KEY=VALUE words, and the others but -v. -/
def parted (args : List String) : List String × List String := (args.filter (· ≠ "-v")).partition fun s => s.contains '=' ∧ ((s.splitOn "=").headD "").all fun c => c.isAlphanum ∨ c = '_' ∨ c = '.'
def unhex (s : String) : ByteArray := spelt s.toUTF8
def isHex (s : String) : Bool := s.length % 2 = 0 ∧ s.all fun c => c.isDigit ∨ 'a' ≤ c ∧ c ≤ 'f'
/-- A line of JSON with short numbers and little nesting. -/
def json (l : String) : Except String Lean.Json :=
  let (_, _, worst) := l.foldl (fun (quoted, n, worst) c => if quoted = 2 then (1, n, worst) else if quoted = 1 then (if c = '"' then 0 else if c = '\\' then 2 else 1, n, worst) else
    let n : ℕ × ℕ := if c.isDigit then (n.1 + 1, n.2) else if c = 'e' ∨ c = 'E' then (77, n.2) else if c = '[' ∨ c = '{' then (0, n.2 + 1) else if c = ']' ∨ c = '}' then (0, n.2 - 1) else if c = '+' ∨ c = '-' then n else (0, n.2)
    (if c = '"' then 1 else 0, n, max worst (max n.1 n.2))) ((0 : ℕ), (0, 0), 0)
  if worst ≤ 80 then Lean.Json.parse l else throw "a number is too long, or the nesting too deep"
def nats (j : Lean.Json) (k : String) : Except String (List ℕ) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getNat?)
def own (j : Lean.Json) : Except String Own := do
  let seed ← (← j.getObjVal? "seed").getStr?
  unless isHex seed ∧ seed.length ≤ 64 do throw "the seed takes 64 hex digits"
  let number (k : String) := (j.getObjValD k).getNat?.toOption; let flag (k : String) := j.getObjValD k == .bool true; let (reply, limit) := (← nats j "reply", number "limit")
  let o : Own := ⟨← (← j.getObjVal? "number").getNat?, ← (← j.getObjVal? "temperature").getNat?, unhex seed, ← nats j "prompt", reply, limit,
    match j.getObjVal? "ending", nats j "stops" with | .ok (.str s), _ => s | .error _, .ok stops => Entry.ending reply stops ((nats j "closed").toOption.getD []) | _, _ => "", flag "cut", !(j.getObjValD "probe").isNull, if flag "unlisted" then some 0 else none, 2 ^ 42 - 1⟩
  if (j.getObjValD "piece").isNull then return o
  let [k, n, a, most] ← nats j "piece" | throw "piece takes four numbers"
  unless 3 ≤ most ∧ n = (Chat.cut a most o.prompt o.reply).length do throw "the text has another number of pieces"
  (o.piece a most k).elim (throw "there is no such piece") pure
def hexAt (j : Lean.Json) (k : String) : Except String ByteArray := do
  let s ← (← j.getObjVal? k).getStr?
  if isHex s then pure (unhex s) else throw s!"{k} isn't in hex digits"
/-- A judge's line has no score. -/
def sent (j : Lean.Json) (scored := true) : Except String Entry.Sent := do
  let [g, k, e] ← if scored then nats j "score" else pure [0, 0, 0] | throw "score"
  pure ⟨← (← j.getObjVal? "number").getNat?, g, k, e, ← hexAt j "receipt", ← (← j.getObjVal? "bits").getNat?, ← hexAt j "opening"⟩
def theirs (file : Option String) : IO (List String) := do
  let l ← file.elim (pure []) (Shell.lines · true)
  if 2 ^ 16 < l.length then Shell.refuse s!"{file.getD ""} has too many lines" else pure l
def ownOf (opt : String → Option String) : IO (List Own) := do
  (← (opt "requests").elim (pure []) Shell.lines).zipIdx.mapM fun (l, i) => match json l >>= own with | .ok o => pure o | .error e => wrong s!"{(opt "requests").getD ""}, line {i + 1}: {e}"
/-- A line of the prover's that can't be read counts as missing. -/
def sentOf (opt : String → Option String) (scored := true) : IO (List Entry.Sent) := do
  let l := (← theirs (opt "receipts")).filterMap fun l => (json l >>= (sent · scored)).toOption
  if (Std.HashSet.ofList (l.map (·.number))).size < l.length then Shell.refuse "two receipts have one number" else pure l
def veiledOf (opt : String → Option String) : IO (List Veiled) := do
  let l ← (← theirs (opt "committed")).mapM fun l => match json l >>= fun j => do let o ← hexAt j "opening"; if (hexAt j "commitment").toOption.any (L · ≠ L (o.extract 4 36)) ∨ ¬(j.getObjValD "commitment").isNull ∧ (hexAt j "commitment").toOption.isNone then throw "its commitment isn't that of its opening" else pure (⟨← (← j.getObjVal? "number").getNat?, ← (← j.getObjVal? "bits").getNat?, o⟩ : Veiled) with | .ok x => pure x | .error e => Shell.refuse s!"a committed request can't be read: {e}"
  if (Std.HashSet.ofList (l.map (·.slot))).size < l.length ∨ (Std.HashSet.ofList (l.map fun x => hex (L (x.opening.extract 4 36)))).size < l.length then Shell.refuse "two committed requests have one slot or one commitment" else pure l
def named (file : String) : IO (List Bridge.Named) := do pure (Bridge.readNamed (← read (file ++ ".named")))
def needed (opt : String → Option String) (k : String) : IO String := (opt k).elim (wrong s!"{k}= is needed") pure
/-- The safeguard's names follow, from branch 100 on. -/
def namedOnce (opt : String → Option String) : IO (List Bridge.Named) := do pure ((← named (← needed opt "once")) ++ (← named (← needed opt "gonce")).map fun x => { x with branch := 100 })
def bytesAt (opt : String → Option String) (k : String) : IO ByteArray := match opt k with | none | some "-" => pure .empty | some f => read f true
def sharedOf (opt : String → Option String) : IO Shared := do pure ⟨← bytesAt opt "weights", ← bytesAt opt "names", ← bytesAt opt "batch", ← bytesAt opt "gweights", ← bytesAt opt "gnames"⟩
def laterOf (opt : String → Option String) : IO (Option ByteArray × Option ByteArray) := do pure (← (opt "linked").mapM (read · true), ← (opt "glinked").mapM (read · true))
def proofsOf (file : String) (opt : String → Option String) : IO Proofs := do
  let some p ← side Proofs ((opt "proofs").getD (file ++ ".proofs")) | if let some f := opt "proofs" then wrong s!"{f}: no such file" else pure ⟨[], [], []⟩
  pure p
def digest (opt : String → Option String) (k : String) : IO ByteArray := do
  let s ← needed opt k; if s.length = 64 ∧ isHex s then pure (unhex s) else wrong s!"{k}= takes 64 hex digits"
/-- A file that the spec names, in the folder files=. -/
def filed (opt : String → Option String) (digits : String) : IO String := do text s!"{← needed opt "files"}/{digits}"
/-- The key's spec and, if files= is given, the tokenizer that it names. -/
def statementOf (opt : String → Option String) : IO (Option String × String) := do
  let spec ← (opt "spec").mapM text
  pure (spec, ← ((spec.bind Dsl.tokenizerIn).filter fun _ => (opt "files").isSome).elim (pure "") (filed opt))
/-- The texts, if they have the pin. -/
def pinnedTexts (file : String) (opt : String → Option String) : IO (ByteArray × Sources) := do
  let (pin, src) := (← digest opt "pin", ← sources file opt)
  if L (pinOf src) = L pin then pure (pin, src) else Shell.refuse "these aren't the pinned texts"
/-- A test of keep, for calls that count beside it. -/
def plainly (src : Sources) : IO Unit := do unless ← IO.lazyPure fun _ => Bridge.plainClass (Bridge.laidBy (laidOf src)) do Shell.refuse "the class has no plainest member"
def answer (all : List Asked) (veiled : List Veiled) (slots t : ℕ) (s : Verdicts) (toy : Bool) (own : List Own) : IO UInt32 := do
  let say (l : String) := IO.println (if toy then "TOY " ++ l else l); let said := s.1
  for ((o, x, y), i) in (own.zip (all.zip s.1)).zipIdx do
    let r := Ends.request x.client.1 x.client.2.1
    if x.client.2.2.isEmpty then say s!"request on line {i + 1}: NO, it has no receipt of this number, bits and opening that can be read" else
    say s!"slot {x.veiled.slot}: {if y then s!"YES, m {r.replyLength}, G {r.G}, K {r.K}, E {r.E}, {(Reading.reply (seen o x.client y)).1}{if r.piece then ", with the seed that marks a piece of a longer text" else ""}, bits {x.bits}" else "NO"}"
  for (x, y) in veiled.zip s.2 do say s!"slot {x.slot}: {if y then s!"YES, bits {x.bits}, commitment {hex (L (x.opening.extract 4 36))}" else "NO"}"
  unless veiled.isEmpty do say s!"committed: {s.2.count true} YES, {s.2.count false} NO, of {slots} slots; the others weren't opened"; say "A yes on a slot says only that its bits are right for a request whose own check passes at this slot under the same kept files, pin, id, gid, seals, commit files, links, places and batch file (on held files: the same line files). The commitment is printed as the opening has it; no theorem speaks of it."
  if (all.zip s.1).any fun (x, y) => let r := Ends.request x.client.1 x.client.2.1; y ∧ r.temperature = 0 ∧ r.G ≠ 0 then say "Greedy scores above 0 say little unless the logits are honestly scaled."
  say s!"{said.count true} YES, {said.count false} NO, {← since t}{if all.isEmpty then "; no text was checked" else ""}"; (← IO.getStdout).flush
  return exit all veiled own s
def indexed (T : Papers) (toy : Bool) : IO Unit := if T.root = [] ∧ ¬toy then wrong "these files have no index, and no theorem covers their bits" else pure ()
def listing (scores : ℕ) (o : Own) : Own := { o with listed := scores }
def listedLine (scores hottest : ℕ) : String := s!"listed scores {(List.range 42).filter scores.testBit}, temperature up to {hottest}"
/-- Requests come with their texts, or by their commitments. -/
def asking (text : Option String) (scores : ℕ) (toy : Bool) (opt : String → Option String) : IO (List Own × List Asked × List Veiled × Option ByteArray) := do
  if (opt "receipts").isSome ≠ (opt "requests").isSome ∨ (opt "requests").isNone ∧ (opt "committed").isNone then wrong "pair needs receipts= with requests=, or committed="
  if text.isNone ∧ ¬toy then wrong "spec= is needed"
  if (opt "committed").isSome ∧ (text.bind (Dsl.readKey · |>.toOption)).any (·.1.outerBits ≠ []) then wrong "committed= has no place beside a spec with a Judge"
  let (own, sent, veiled) := ((← ownOf opt).map (listing scores), ← sentOf opt, ← veiledOf opt)
  if own.isEmpty ∧ veiled.isEmpty then Shell.refuse "there is nothing to check"
  let sent := sent.filter fun s => s.number = (Asked.veiled ⟨([], [], s.receipt), 0, .empty⟩).slot  -- A line has the number of its slot.
  pure (own, own.map (Entry.asked sent), veiled, ← (opt "packed").mapM (read · true (2 ^ 26)))
/-- The bars' edge is DiFR's number. A request is past it by the client's word, by the rows that its program leaves open or by its own length. -/
def edgeOf (opt : String → Option String) : IO ℕ := (opt "edge").elim (pure (2 ^ 18)) fun s => s.toNat?.elim (wrong "edge= takes a number") pure
def past (edge rows : ℕ) (said : Option ℕ) (tokens : ℕ) : Option ℕ := if said.isSome ∨ edge < rows ∨ edge + 1 < tokens then some edge else none
/-- A client's record: its requests, with the scores that klv pair said yes to. -/
def ruling (file : String) (salt : Option String) (alarm : Bool) (edge : ℕ) : IO UInt32 := do
  let all := (← Shell.lines file).zipIdx
  let some word := salt <|> all.head?.bind fun l => (json l.1 >>= (·.getObjVal? "salt") >>= (·.getStr?)).toOption | wrong "the salt is needed"
  let rows ← (all.drop salt.isNone.toNat).mapM fun (l, i) => match json l >>= fun j => do pure (j, ← own (j.setObjVal! "number" (0 : ℕ))) with
    | .ok (j, o) => pure { seen o ([], o.reply, .empty) false with score := match nats j "score" with | .ok [g, k, e] => some (g, k, e) | _ => none, pending := j.getObjValD "state" == .str "pending" }
    | .error e => wrong s!"{file}, line {i + 1}: {e}"
  -- The rule reads of a prompt only its length and which others equal it.
  let rows : List Reading.Request := rows
  let rows := rows.map fun r => { r with beyond := past edge 0 r.beyond (r.prompt.length + r.reply.length) }
  let asks := rows.foldl (fun (m : Std.HashMap (List ℕ) ℕ) r => m.insertIfNew r.prompt m.size) {}
  let rows := rows.map fun r => { r with prompt := match r.prompt with | [] => [] | _ :: rest => asks.getD r.prompt 0 :: rest.map fun _ => 0 }
  let (out, rest) := rows.partition fun r => r.unlisted ∧ (Reading.reply r).1 ≠ "exact"; let said := Reading.group rest word alarm
  let (words, passes) := if !out.isEmpty ∧ (said.2 ∨ rest.isEmpty) then (Reading.noBars edge, false) else said
  IO.println s!"group of {rows.length}: {words}"; return if passes then 0 else 2
section
variable [Built]
/-- A kept file serves only programs with the definitions that made it. -/
def mark : IO String := pure Built.sum
def written (out : String) (a : ByteArray) (t : ℕ) : IO UInt32 := do
  unless (← (some <$> read out) <|> pure none) = some a do Shell.fresh out; write out a
  IO.println s!"{a.size} bytes, {← since t}\n{hex (L (blake false a))}"; return 0
def textKeys : List String := ["again", "laid", "glaid", "proofs"] ++ programs ++ (List.range 24).map (s!"tape{·}")
def batchKeys : List String := ["batch", "receipts", "requests", "committed", "packed"]
def sealKeys : List String := ["seal", "oseal", "gseal"]
def onceKeys : List String := ["weights", "names", "gweights", "gnames", "linked", "glinked"]

def places (packed : Option ByteArray) : String := packed.elim "" fun b => s!"\nplaces {hex (L (blake false b))}"
def fromText (note : String) : Bool := "programs from the text" ∈ note.splitOn ", "
def trusted (file note : String) : String := s!"{file} is trusted: {if fromText note then "it says that its programs are from the text, which no keep checks; it is worth one's own emit" else "it is worth one's own keep"}, seal, split and hold, or its publisher, who must not be the prover"
def rowsIn (P : KL.Part) : ℕ := (P.own.getD 3 (0, [])).2.headD 0 + 1
def unsealed (file : String) (a : ByteArray) : IO Unit := do if ← IO.lazyPure fun _ => waitsAll a then wrong s!"{file} needs its seals: klv seal"
/-- A seal that is named, or lies beside its program X.moves, as X.moves.seal or X.seal. -/
def sealAt (named program : Option String) : IO (Option ByteArray) := do
  let beside ← program.elim (pure none) fun f => [f, (f.dropSuffix ".moves").toString].findSomeM? fun f => do let g : String := f ++ ".seal"; pure (if ← System.FilePath.pathExists g then some g else none)
  (named <|> beside).mapM (read · true (2 ^ 20))
def onceSeals (opt : String → Option String) : IO (Option ByteArray × Option ByteArray) := do pure (← sealAt (opt "oseal") (opt "once"), ← sealAt (opt "gseal") (opt "gonce"))
def indexLines (note : String) : String := s!"{indexLine note}\n{onceLines note}"
def idLines (index once gonce : Option Bytes) : String := let id (x : Option Bytes) := x.elim "none" hex; s!"index {id index}\noindex {id once}\ngindex {id gonce}"
/-- Those of a kept file, which may be a base; and those of seals that are brought, whether they pass or not. -/
def keptLines (a : ByteArray) : String := (firstPart a).elim (indexLines "") fun T => idLines T.sealedAs T.model.sealedAs T.guard.sealedAs
def brought (frames : Bytes × Bytes × Bytes) (s : ByteArray) (seals : Option ByteArray × Option ByteArray) : IO Unit := do
  for (k, frame, x) in [("oseal", frames.2.1, seals.1), ("gseal", frames.2.2, seals.2)] do
    if frame.isEmpty = x.isSome then wrong (if x.isSome then s!"{k}= has no place here: its program has no index" else s!"{k}= is needed")
  IO.println (idLines (sealId frames.1 (L s)) (seals.1.map (sealId frames.2.1 <| L ·)) (seals.2.map (sealId frames.2.2 <| L ·)))
/-- The two inputs: those in the key's spec, or the texts written= (names with commas between) and par=; and the files of numbers. -/
def specFiles (opt : String → Option String) (own : String) : IO (Dsl.Files × String) := do
  if (opt "written").isSome ≠ (opt "par").isSome then wrong "written= and par= come together"
  let (texts, parameters) ← match opt "written", Dsl.partsOf own with
    | some names, _ => do pure (← (names.splitOn ",").mapM text, ← text (← needed opt "par"))
    | none, (spec, parameters) => pure ([spec], parameters)
  match Dsl.readTied ⟨texts, []⟩ parameters with
  | .ok (spec, _) => pure (⟨texts, ← spec.files.mapM (filed opt)⟩, parameters)
  | .error why => Shell.refuse why
def specLine (own : String) : String := let digits (a : String) := String.ofList ((Says.digest a.toUTF8.toList).map (·.toChar))
  s!"whole {wholeOf own}, model {digits (Dsl.modelText own)}, served constraints {digits (Dsl.guardText own)} (of the protocol the commit texts name Commitment; security, cards, batching{if (Says.Judging.ofText own).length = 0 then ", shown" else ""} and the key's sizes are tied to the files)"
/-- whole= is the digest of the spec without its key: that of the text, or else the one in the note. -/
def wholly (opt : String → Option String) (text : Option String) (note : String := "") : IO Unit := do
  if let some told := opt "whole" then
    discard (digest opt "whole"); let own := (text.map wholeOf <|> wholeIn note).getD "none"
    unless own = told do Shell.refuse s!"the spec has another digest than whole=: {own}"
/-- The pinned texts must be those of the spec. -/
def specified (opt : String → Option String) (own : String) (pin : ByteArray) (src : Sources) : IO Unit := do
  wholly opt own; let (spec, parameters) ← specFiles opt own
  unless ← IO.lazyPure fun _ => (Dsl.tiedKey pin src own spec parameters).isSome do Shell.refuse s!"the texts aren't those of this spec: {Dsl.whyUntied pin src own spec parameters}"
  IO.println (specLine own)

def servedIn (text : String) : IO Dsl.Spec := match Dsl.readServed text with | .ok spec => IO.println (label text) *> pure spec | .error why => Shell.refuse why

def specKeys : List String := ["files", "written", "par"]
/-- With toy, which only klt sets, it takes only files that klt kept. -/
def pair (log : Bool) (file : String) (opt : String → Option String) (toy := false) : IO UInt32 := do
  let t ← IO.monoMsNow
  let (id, id') := (number (L (← digest opt "id")), number (L (← digest opt "gid"))); let (c, c') : Commitment × Commitment := ((id.testBit ·), (id'.testBit ·))
  let thin := (opt "held").isSome; let own := (opt "kept").isSome ∨ thin
  for k in (if thin then "pin" :: "kept" :: "hold" :: specKeys ++ sealKeys ++ textKeys ++ onceKeys else if own then "pin" :: specKeys ++ sealKeys ++ textKeys else ["hold", "batches"]) ++ (if (opt "hold").isSome then "batches" :: batchKeys else if (opt "batches").isSome then batchKeys else []) do
    if (opt k).any (· ≠ "-") then wrong s!"{k}= has no place here"
  let (text, tokens) ← statementOf opt
  for name in (text.bind (Dsl.readKey · |>.toOption)).elim [] (·.1.outerBits) do IO.println s!"not checked here: {name.quote}"
  if text.isNone then IO.println "without spec=, a Judge that the spec may name isn't listed"
  let edge ← edgeOf opt; let inRoom (rows : ℕ) (l : List Own) := l.map fun o => { o with beyond := past edge rows o.beyond (o.prompt.length + o.reply.length) }
  if !own then
    let (pin, src) ← pinnedTexts file opt; let (mine, all, veiled, packed) ← asking text (listedIn src).1 false opt; let (f, later) := (← sharedOf opt, ← laterOf opt)
    IO.println (listedLine (listedIn src).1 (listedIn src).2)
    let some own := text | wrong "spec= is needed"
    specified opt own pin src
    let packed := packed <|> if ((src "batch.ends").bind (begun ((ℕ × ℤ × ℕ × ℕ) × ℕ) · |>.toOption)).any (·.2 / 64 % 1024 ≠ 0) then some .empty else none  -- With a classifier's prompt the layout is empty.
    let (proofs, once, batch) := (← proofsOf file opt, ← namedOnce opt, ← named file); IO.println s!"{label text}\ndigest {hex (L (blake false f.batch))}{places packed}"
    let rows ← IO.lazyPure fun _ => ((src "batch").bind (begun ((ℕ × Code × ℕ × ℕ × ℕ × ℕ × List ℕ) × KL.Part) · |>.toOption)).elim 0 (rowsIn ·.2)
    let rows := Ends.Terms.upTo ⟨0, 0, rows, shutIn src⟩ rows
    if let some s ← sealAt (opt "seal") file then
      let (build, seals) := (← mark, ← onceSeals opt); let frame k := (keyedIn (src k)).2; brought (frame "batch.keyed", frame "once.keyed", frame "gonce.keyed") s seals
      let b ← IO.lazyPure fun _ => keptSealedAll build pin src proofs once batch text tokens (packSeals · s seals.1 seals.2)
      return ← answer all veiled ((b.bind firstPart).elim 0 (·.slots)) t (← IO.lazyPure fun _ => verifyFile build text log c c' f packed later b all veiled) false (inRoom rows mine)
    wrong "seal= is needed; texts without an index aren't taken"
  let jobs ← (opt "batches").elim (pure [opt]) fun file => do (← Shell.lines file).mapM fun l => do let l ← keyed batchKeys ((l.splitOn " ").filter (· ≠ "")); pure (l.lookup ·)
  let (d, a, build) := (← digest opt (if thin then "held" else "kept"), ← read file, (if toy then "TOY " else "") ++ (← mark)); let note := noteOf a (if thin then 3 else 35)
  IO.println (if thin then indexLines note else keptLines a)
  unless Entry.fits none build note do wrong s!"{file} isn't a {if thin then "held" else "kept"} file of this build"
  unless Entry.fits text build note do wrong s!"{file} was kept with another spec: {checked note}"
  wholly opt text note
  let (f, later) := (← sharedOf fun k => if k = "batch" then none else opt k, ← laterOf opt)
  if let some out := opt "hold" then
    unless L (blake false a) = L d do wrong s!"{file} has another digest"
    unsealed file a
    let some b ← IO.lazyPure fun _ => holding text log c c' f later build d a | IO.println "NO"; return 1
    IO.println s!"{note}\n{trusted file note}"; return ← written out b t
  unless thin do unsealed file a
  let o ← IO.lazyPure fun _ => if thin then none else opening text log c c' f later build d a
  let h ← IO.lazyPure fun _ => if thin then held text c c' build d a else none
  unless o.isSome ∨ h.isSome do wrong s!"{file} has another digest{if thin then ", or is held for other IDs" else ""}"
  if ((h.map (·.papers)) <|> o.map (·.1.papers)).any (fun T => T.open ∨ T.openOnce) then wrong s!"{file} needs its seals: klv seal"
  IO.println s!"{note}\n{trusted file note}"
  for T in (h.map (·.papers)) <|> o.map (·.1.papers) do indexed T toy; IO.println (listedLine T.scores T.hottest)
  let (rows, prompted, scores, slots) := ((h.map (·.papers)) <|> o.map (·.1.papers)).elim (0, false, 0, 0) fun T => (T.terms.upTo T.terms.rows, T.spans = 0, T.scores, T.slots)
  worst <$> jobs.mapM fun job => do
    try
      let (mine, all, veiled, packed) ← asking text scores toy job; let proof ← bytesAt job "batch"
      let packed := packed <|> if prompted then some .empty else none  -- With a classifier's prompt the layout is empty.
      let lines := s!"digest {hex (L (blake false proof))}{places packed}"
      IO.println s!"batch {(job "batch").getD ""}\n{lines}{if thin then s!"\nfiles {hex (L (filesDigest d proof packed))}" else ""}"
      answer all veiled slots t (← IO.lazyPure fun _ => (if thin then verifyHeld log h else verifyKept log o) proof packed all veiled) toy (inRoom rows mine)
    catch e => if (toString e).startsWith "NO: " then IO.println s!"batch {(job "batch").getD ""}\n{e}\n0 YES, 0 NO, {← since t}"; (← IO.getStdout).flush; pure 1 else throw e
/-- One side is checked and held alone; two held sides are joined on any kept file or base whose sides are the same. -/
def siding (log : Bool) (plain words : List String) (toy := false) : IO UInt32 := do
  let t ← IO.monoMsNow; let build := (if toy then "TOY " else "") ++ (← mark); let file := plain.getD 1 ""
  let l ← keyed (["kept", "id", "gid", "spec", "whole"] ++ if plain.length = 2 then ["weights", "names", "linked", "hold"] else ["held", "gheld"]) words; let opt := (l.lookup ·)
  let (text, d, a) := ((← statementOf opt).1, ← digest opt "kept", ← read file); let note := noteOf a; IO.println (keptLines a)
  unless Entry.fits none build note do wrong s!"{file} isn't a kept file of this build"
  unless Entry.fits text build note do wrong s!"{file} was kept with another spec: {checked note}"
  wholly opt text note
  unless L (blake false a) = L d do wrong s!"{file} has another digest"
  let model : IO ℕ := (number <| L ·) <$> digest opt "id"
  unsealed file a; IO.println s!"{note}\n{trusted file note}"
  if let ["join", _, one, two, out] := plain then
    let (id, id', x, y) := (← model, number (L (← digest opt "gid")), (← digest opt "held", ← read one), ← digest opt "gheld", ← read two)
    let some b ← IO.lazyPure fun _ => joinSides text (id.testBit ·) (id'.testBit ·) build build d a x.1 x.2 y.1 y.2 | wrong "the held sides have other digests, IDs or builds, or were checked by other programs than this file's"
    return ← written out b t
  let guard := (opt "gid").isSome
  if guard = (opt "id").isSome then wrong "one of id= and gid= is needed"
  let (id, out, w, n, link) := (← (if guard then (number <| L ·) <$> digest opt "gid" else model), ← needed opt "hold", ← read (← needed opt "weights") true, ← read (← needed opt "names") true, ← (opt "linked").mapM (read · true))
  let some b ← IO.lazyPure fun _ => holdSide guard text log (id.testBit ·) build build d a w link n | IO.println "NO"; return 1
  written out b t
/-- One commitment's one-time proof, alone. -/
def committed (log : Bool) (file : String) (words : List String) (toy := false) : IO UInt32 := do
  if words.any (·.startsWith "hold=") then return ← siding log ["commit", file] words toy
  let t ← IO.monoMsNow; let l ← keyed ["kept", "own", "owned", "id", "gid", "weights", "spec", "whole"] words; let opt := (l.lookup ·); let guard := (opt "gid").isSome
  if guard = (opt "id").isSome then wrong "one of id= and gid= is needed"
  let name ← digest opt (if guard then "gid" else "id")
  let (text, d, a, w) := ((← statementOf opt).1, ← digest opt "kept", ← read file, ← read (← needed opt "weights") true); let own ← (opt "own").mapM fun f => do pure (← digest opt "owned", ← read f)
  let note := own.elim (noteOf a) (noteOf ·.2 3); let build := (if toy then "TOY " else "") ++ (← mark); IO.println (keptLines a)
  unless Entry.fits none build note do wrong s!"{file} isn't a kept file of this build"
  unless Entry.fits text build note do wrong s!"{file} was kept with another spec: {checked note}"
  wholly opt text note
  unless L (blake false a) = L d do wrong s!"{file} has another digest"
  unsealed file a; IO.println s!"{note}\n{trusted file note}"; let id := number (L name)
  if (noteOf a).endsWith "for hold= alone" ≠ own.isSome ∨ (opt "owned").isSome ≠ own.isSome then wrong "own= and owned= go with a base, and only there"
  if let some (d', o) := own then unless L (blake false o) = L d' ∧ (readThin o).any (noteOf a = baseNote build ·.ids.1) do wrong s!"own= has another digest, or isn't a part beside {file}"
  if ← IO.lazyPure fun _ => own.elim (committing guard text log (id.testBit ·) build d a w) fun (d', o) => committingBase guard text log (id.testBit ·) build d' o d a w then IO.println s!"{if toy then "TOY " else ""}YES, {← since t}"; pure (if toy then 4 else 0) else IO.println s!"NO, {← since t}"; pure 1
def keeping (file out : String) (opt : String → Option String) : IO UInt32 := do
  let t ← IO.monoMsNow; Shell.fresh out; let (text, tokens) ← statementOf opt; let (pin, src) ← pinnedTexts file opt
  let some own := text | wrong "spec= is needed"
  wholly opt own; let judge : Bool := 0 < (Says.Judging.ofText own).length
  let (spec, parameters) ← specFiles opt own
  if judge ∧ !(Dsl.inputsOf spec parameters).any (·.whole own) then Shell.refuse "spec= isn't the canonical text at one of the keys"
  let (proofs, once, batch, build) := (← proofsOf file opt, ← namedOnce opt, ← named file, ← mark)
  let some a ← IO.lazyPure fun _ => if judge then Judge.keepSpecified pin src proofs once batch own build spec.data else keepSpecified pin src proofs once batch own tokens build spec parameters
    | if !judge then specified opt own pin (← sources file opt) else for why in Dsl.judgeFault pin (← sources file opt) own spec.data do Shell.refuse s!"the texts aren't those of this judge: {why}"
      IO.println s!"NO ({label text}; klt ahead tells which check fails)"; return 1
  IO.println (specLine own)
  unless ← IO.lazyPure fun _ => sealableAll a do IO.println "NO (the index's steps haven't the form that a seal asks)"; return 1
  if Entry.fits none (Judge.marked build) (noteOf a) then IO.println "a judge's texts: a yes on them says nothing of a reply, and klv judge takes the file"
  written out a t
/-- A toy's seal is checked as any other. -/
def sealingFile (file sealed out : String) (words : List String) (toy := false) : IO UInt32 := do
  let t ← IO.monoMsNow; Shell.fresh out; let l ← keyed ["kept", "oseal", "gseal"] words; let seals ← onceSeals (l.lookup ·); let (d, a, s, m) := (← digest (l.lookup ·) "kept", ← read file, ← read sealed true (2 ^ 20), ← mark)
  let some build := (if toy then ["TOY " ++ m] else [m, Judge.marked m]).find? (Entry.fits none · (noteOf a)) | wrong s!"{file} isn't a kept file of this build"
  unless L (blake false a) = L d do wrong s!"{file} has another digest"
  brought ((firstPart a).elim ([], [], []) fun T => (T.indexFrame, T.model.indexFrame, T.guard.indexFrame)) s seals
  let some b ← IO.lazyPure fun _ => sealingAll build d a (packSeals a s seals.1 seals.2) | IO.println "NO"; return 1
  written out b t
/-- A judge's kept file is held; then each request meets the line of its number. -/
def judging (log : Bool) (file : String) (words : List String) (toy := false) : IO UInt32 := do
  let t ← IO.monoMsNow; let l ← keyed (["id", "gid", "kept", "hold", "held", "spec", "served", "whole", "name", "batches", "requests"] ++ onceKeys) words; let opt := (l.lookup ·)
  let (id, id') := (number (L (← digest opt "id")), number (L (← digest opt "gid"))); let (c, c') : Commitment × Commitment := ((id.testBit ·), (id'.testBit ·))
  let (a, build, own) := (← read file, (if toy then ("TOY " ++ ·) else Judge.marked) (← mark), ← text (← needed opt "spec")); let say (l : String) := IO.println (if toy then "TOY " ++ l else l)
  let note := noteOf a (if (opt "hold").isSome then 35 else 3)
  IO.println (indexLines note)
  unless Entry.fits own build note do wrong s!"{file} isn't a judge's file of this build and spec"
  if let some out := opt "hold" then
    if (opt "whole").isSome then wrong "whole= has no place beside hold="
    let (d, f, later) := (← digest opt "kept", ← sharedOf fun k => if k = "batch" then none else opt k, ← laterOf opt)
    unless L (blake false a) = L d do wrong s!"{file} has another digest"
    unsealed file a
    let some b ← IO.lazyPure fun _ => holding own log c c' f later build d a | IO.println "NO"; return 1
    IO.println s!"{note}\n{trusted file note}"; return ← written out b t
  let some h := held own c c' build (← digest opt "held") a | wrong s!"{file} has another digest, or is held for other IDs"
  let served ← text (← needed opt "served"); wholly opt served; let sizes (key : Dsl.Value) := ["length", "slots"].map key.field
  unless (Dsl.readKey served).toOption.map (sizes <| ·.2.1.field "judge_key") = (Dsl.readKey own).toOption.map (sizes ·.2.2) do Shell.refuse "spec= isn't at the judge_key of served="
  let some first := Judge.names (← servedIn served) own (← needed opt "name") | Shell.refuse "the served spec has another Judge of this name, or none"
  discard (needed opt "requests"); let mine ← ownOf opt
  let jobs ← (← Shell.lines (← needed opt "batches")).mapM fun l => do let l ← keyed ["batch", "receipts"] ((l.splitOn " ").filter (· ≠ "")); pure (← bytesAt (l.lookup ·) "batch", ← sentOf (l.lookup ·) false)
  IO.println s!"{note}\n{trusted file note}"
  for (job, k) in jobs.zipIdx do IO.println s!"batch {k} digest {hex (L (blake false job.1))}"
  if h.papers.open then wrong s!"{file} was held without its seal"
  indexed h.papers toy
  let (n, terms) := ((Says.Judging.ofText own).length, Judge.within h.papers.terms own)
  let said ← IO.lazyPure fun _ => Judge.verify terms n first (jobs.map fun job => (verifyHeld log h job.1 none, job.2)) mine
  for (o, y) in mine.zip said do
    let bare := ¬Judge.Room terms n first (o.prompt ++ o.reply)
    say s!"request {o.number}: {y.elim "NO" fun b => s!"YES, bit {b.toNat}{if bare then ", without a proof: the judge has no room, which counts as a hit" else ""}"}"
  say "A bit speaks of the text alone; it counts beside klv pair's yes on the same request."
  say s!"{said.countP (·.isSome)} YES, {said.count none} NO, {← since t}"; return if said.all (·.isSome) ∧ said ≠ [] then 0 else 1
def parting (plain words : List String) (toy := false) : IO UInt32 := do
  if plain.length = 5 ∧ plain.head? = some "join" then return ← siding false plain words toy
  let t ← IO.monoMsNow; let build := (if toy then "TOY " else "") ++ (← mark)
  if let ["split", file, out, out'] := plain then
    let l ← keyed ["kept"] words; let (d, a) := (← digest (l.lookup ·) "kept", ← read file); unsealed file a
    let some (b, own) ← IO.lazyPure fun _ => split build d a | wrong s!"{file} has another digest, or isn't a kept file of this build"
    return ← written out b t *> written out' own t
  let ["join", file, file', out] := plain | wrong "split takes three files, join three or four"
  let l ← keyed ["own", "held", "id", "gid", "spec"] words; let opt := (l.lookup ·); let (id, id') := (number (L (← digest opt "id")), number (L (← digest opt "gid")))
  let some b := join (← statementOf opt).1 (id.testBit ·) (id'.testBit ·) build (← digest opt "own") (← read file) (← digest opt "held") (← read file') | wrong "the files have other digests, bases, IDs, builds or specs"
  IO.println s!"{indexLines (noteOf b 3)}\n{noteOf b 3}\n{trusted file (noteOf b 3)}"; written out b t
/-- Each row has a request's bits, those of the other proofs by name, and the policy's bit. -/
def policing (rows : String) (opt : String → Option String) : IO UInt32 := do
  let spec ← servedIn (← text (← needed opt "spec")); let names := spec.outerBits
  if spec.outerFlag = none then wrong "the spec has no flag over a Judge"
  let codes ← (← Shell.lines rows).zipIdx.mapM fun (l, i) => do
    let .ok (v, others, stated) := json l >>= fun j => do pure (← (← j.getObjVal? "bits").getNat?, ← names.mapM fun x => do pure (x, ← (← (← j.getObjVal? "others").getObjVal? x).getBool?), ← (← j.getObjVal? "policy").getBool?)
      | wrong s!"{rows}, line {i + 1}: it needs bits, policy, and others for {names}"
    let y := policy spec v (others.lookup · |>.getD true) = some stated
    IO.println s!"line {i + 1}: {if y then s!"YES, policy {stated.toNat}" else "NO"}"; pure (if y then 0 else 1 : UInt32)
  IO.println s!"no proof was checked\n{codes.count 0} YES, {codes.count 1} NO"; return worst codes
def counting (file : String) (opt : String → Option String) : IO UInt32 := do
  let t ← IO.monoMsNow; let (pin, src) ← pinnedTexts file opt
  let some ((round, total), all, links) ← IO.lazyPure fun _ => pinned none (fun T _ => counts T) pin src | IO.println "NO"; return 1
  IO.println s!"beside keep's yes on this pin: with work credited {inBits (all + 65 / 2 ^ 132)} a check with all three seals, {inBits (all + 65 / 2 ^ 132 + 3 / 5 / 2 ^ 125)} with the string (the theorems use 2^-119.44, or 2^-120 where keep's note says within the count, 2^-120.07 as printed); without, for files fixed ahead, {inBits (max round (1 / 2 ^ 128))} a try and {inBits (total + links + 65 / 2 ^ 132)} a check with links and seals; {← since t}"; return 0
def usage : String := "klv: the verifier. Options are words KEY=VALUE; digests have 64 hex digits; -v tells more.

  klv keep TEXT KEPT pin= TEXTS SPEC                    check the texts once against the spec, write KEPT, print its digest
  klv spec TEXT pin= TEXTS SPEC                         check only that sizes, numbers and names in the texts are the spec's; it counts beside a keep of these texts
  klv seal KEPT SEAL OUT kept= oseal= gseal=            check the seals of the batch's index and of the one-time programs' against KEPT, write OUT with them and without the one-time files that no step reads; all below take OUT for KEPT
  klv pair KEPT kept= id= gid= PROOFS hold=HELD         check the one-time proofs once, write HELD, print its digest
  klv commit KEPT kept= id=|gid= weights= [spec=]  check one commitment's one-time proof alone: the model's (id=) or the safeguard's (gid=); on BASE also own=OWN owned=
  klv split KEPT BASE OWN kept=                         for rooms: write the part of KEPT that they share, for one hold=, and the rest
  klv join OWN HELD OUT own= held= id= gid=             write a room's held file from what was held of BASE
  klv commit KEPT kept= id=|gid= weights= names= [linked=] hold=SIDE    check one side's proofs once, on KEPT or BASE, and write SIDE
  klv join KEPT MODEL SAFEGUARD OUT kept= held= gheld= id= gid=    write what hold= writes on KEPT or BASE, from two SIDE files of any keys with the same one-time programs
  klv pair HELD held= id= gid= spec= BATCH              check a batch
  klv pair KEPT kept= id= gid= spec= PROOFS BATCH       check the one-time proofs and a batch
  klv pair TEXT pin= id= gid= TEXTS SPEC PROOFS BATCH [seal= oseal= gseal=]    check all at once; a seal that isn't named lies beside its schedule, as TEXT.seal (for X.moves also X.seal)
  klv judge KEPT kept= id= gid= spec= PROOFS hold=HELD    the same for a judge, whose texts keep takes too
  klv judge HELD held= id= gid= spec= served= name= requests= batches=
                                                        check that the texts of the requests met the judge of this name, with the bits stated; a line of batches= has batch= receipts=, and a receipt there has the number of its request and no score
  klv count TEXT pin= TEXTS                             print the errors, with and without credit for proofs of work
  klv rule ROWS [salt= line_alarm=1 edge=]                read a client's requests, with the scores that got a YES, as a group; the salt may be the first line, {\"salt\": ..}
  klv policy ROWS spec=                                 check a flag that names a Judge, in the served key's spec; a row is {\"bits\": 5, \"others\": {\"judge\": true}, \"policy\": true}; it checks no proof
  klv narrow LINEUP                                     print the words and rules that a class's pattern adds
  klv note [FILE]                                       print what a kept or held file says of itself, or this build's mark

  TEXT    the batch's schedule; its side files lie beside it
  TEXTS   once= gonce= link= glink= laid= glaid= tape0= .. proofs=
  PROOFS  weights= names= gweights= gnames= [linked= glinked=]
  BATCH   batch= [packed=], with receipts= requests=, or committed=, or both; or batches=FILE, one such line a batch
  A receipt is a line of JSON from the provider: number (the slot, as in the request), score, receipt, bits (the revealed bits, as one number) and opening. A line of committed= has number (the slot), bits and opening: a request that is given by its commitment alone. Nothing shows that all slots were given. On a held file pair prints a line files, a digest of held file, batch file and places: a slot's bits count for a request only if both calls print the same.
  A request is a line of JSON: number, seed, temperature, prompt, reply, and for the reading [limit, cut, probe, unlisted] and either stops (with closed), the tokens that end a reply (or close a channel), or ending, in check.py's words. Without these the reply isn't judged.
  With piece: [k, n, start, most] the line stands for piece k of the n into which its text is cut: most tokens each, behind the first token start. If all n get a YES (the exit code is then 2), each piece has met the safeguard; runs over a quarter of most, or across prompt and reply, may be missed.
  edge= is the length in tokens up to which the reading has bars, 262144 unless given; past it only an exact reply passes.
  SPEC    spec= files= [written= par=]: the key's spec (kld keys prints it), the folder of the files that it names by their digests and, to compare, the texts of model and constraints as written (with commas between) and the parameters. A score or a temperature that the spec doesn't list gets a NO.
  Programs with an index need its seal: the batch's (seal=) and those of the one-time programs (oseal= gseal=). With the hash as a random oracle, seals may come from anyone if you run klv seal; compare the lines index, oindex and gindex with the listed IDs, since pins leave seals out. kld checks and prints specs.
  served= of judge and spec= of policy must be the file that pair took as spec=. A judge's IDs must be told ahead, as those of the served model.
  spec= is needed on texts and with a batch; beside KEPT or HELD it is compared with the one that keep checked.
  whole= (keep, spec, pair, commit, judge, policy) is the digest of the spec without its key, as kld whole prints it; all keys of a spec have it, and another spec gets a NO. In judge it is the served spec's.
  With the hash as a random oracle, texts, side files and pin= may come from the provider if klv checks them (about 2^-119 a check, work credited), 2^-118 beside a judge; at BLAKE2b their author is trusted (GAPS.md, 8). id= and gid= must be told ahead, the same to all, and so must the spec:
  all yeses then speak of one set of weights and one safeguard, the ones to which the IDs open. In bf16 two functions may read one ID, and the spec tells which runs. Read the spec. held= comes from one's own calls; kept= and own= from one's own keep or emit, or from a publisher who isn't the prover and is trusted for them.

Exit: 0 all pass (hold=, judge and policy judge no reply; pair checks no judge that the spec names; rule checks no proof, so its pass counts only for scores that pair accepted); 2 all proofs are accepted, but the reading doesn't pass, or committed= was given; 1 NO; 3 NO ANSWER (a wrong call, a missing file, want of memory).
No file is overwritten; hold= takes a file that has the same bytes as written. The tools (the texts' pin, ahead, tape, check, verify, run, dry) are in klt."
def pairing (args more words : List String) (file : String) (toy := false) : IO UInt32 := do
  if 4 < more.length then wrong "too many words"
  let l ← keyed (["pin", "id", "gid", "kept", "held", "hold", "batches", "spec", "whole", "edge"] ++ specKeys ++ sealKeys ++ textKeys ++ batchKeys ++ onceKeys) ((["weights=", "names=", "batch=", "receipts="].zipWith (· ++ ·) more) ++ words)
  if toy ∧ (l.lookup "kept").isNone ∧ (l.lookup "held").isNone then wrong "kept= or held= is needed"
  pair ("-v" ∈ args) file (l.lookup ·) toy
def run (args : List String) : IO UInt32 := do
  let (words, plain) := parted args
  match plain with
  | "pair" :: file :: more => pairing args more words file
  | ["spec", file] =>
    let l ← keyed ("pin" :: "spec" :: "whole" :: specKeys ++ textKeys) words; let opt := (l.lookup ·); let (pin, src) ← pinnedTexts file opt
    specified opt (← text (← needed opt "spec")) pin src; plainly src; IO.println "this counts only beside keep's yes on this pin and spec"; pure 0
  | ["keep", file, out] => let l ← keyed ("pin" :: "spec" :: "whole" :: specKeys ++ textKeys) words; keeping file out (l.lookup ·)
  | ["seal", file, sealed, out] => sealingFile file sealed out words
  | "split" :: _ | "join" :: _ => parting plain words
  | ["commit", file] => committed ("-v" ∈ args) file words
  | ["judge", file] => judging ("-v" ∈ args) file words
  | ["count", file] => let l ← keyed ("pin" :: "spec" :: specKeys ++ textKeys) words; counting file (l.lookup ·)
  | ["rule", file] => let l ← keyed ["salt", "line_alarm", "edge"] words; ruling file (l.lookup "salt") (l.lookup "line_alarm" = some "1") (← edgeOf (l.lookup ·))
  | ["policy", rows] => let l ← keyed ["spec", "whole"] words; wholly (l.lookup ·) (← (l.lookup "spec").mapM text); policing rows (l.lookup ·)
  | ["narrow", lineup] =>
    let .menu P D := (Bridge.readSetup (← read lineup)).1 | wrong "the file has no class's line-up"
    let some l := Menu.narrowing D | IO.println "refused"; return 1
    l.forM (IO.println ·.shown); return 0
  | ["note"] => IO.println s!"build {← mark}"; return 0
  | ["note", file] =>
    let a ← read file
    let some n := [35, 3].find? (noteOf a · |>.startsWith "build ") | wrong s!"{file} isn't kept or held"
    IO.println s!"{if n = 3 then indexLines (noteOf a n) else keptLines a}\n{if n = 3 then "held" else "kept"} {hex (L (blake false a))}, {if [← mark, Judge.marked (← mark)].any (Entry.fits none · (noteOf a n)) then "this" else "another"} build\n{noteOf a n}"; return 0
  | _ => IO.println usage; return if plain ∈ [["help"], ["--help"], ["-h"]] then 0 else 3
end
instance : Built := ⟨checksum% run⟩
/-- Only the checks need the second process. -/
def main (args : List String) : IO UInt32 := if (parted args).2.head? ∉ [none, some "help", some "--help", some "-h", some "note"] then start run args else
  try Shell.plain args *> run args catch e => do Shell.last s!"NO ANSWER: {e}"; pure 3
end KL.Main
