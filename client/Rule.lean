-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rule of src/road/rule.rs on replies and groups, without its running alarm. tests/rule.py compares the two. -/
import Lean.Data.Json
import Blake2b  -- third_party/blake2
open Lean
namespace Rule

def bytes (n x : Nat) : List UInt8 := (List.range n).map fun i => (x >>> (8 * i)).toUInt8

structure Request where
  prompt : List Nat
  reply : List Nat
  seed : List UInt8
  temperature : Option Nat
  limit : Option Nat
  ending : String
  cut : Bool
  pending : Bool
  probe : Bool
  score : Option (Nat × Nat × Nat)

/-- a is the score's class, or 0 without a proof. The kinds are greedy (0), drawn at temperature 1 (1) and other (2). -/
structure Row where
  r : Request
  (number kind n a far : Nat)
  (exact unbounded cut ended doubted empty : Bool)

def price (n a : Nat) : Nat := min (704 * n) ((n + 128) * 2 ^ (a - 1))

def row (r : Request) (number : Nat) : Row :=
  let n := r.reply.length
  let (g, far, e) := r.score.getD (0, 0, 0)
  let ended := r.ending == "finished"
  let near := e == 1 || g == 0
  let a := ([1, 2, 3, 4, 5].find? fun a => g ≤ 4 * price n a).getD 6
  let cut := r.cut || r.ending == "closed" || !ended && r.limit.all (n < ·)
  let empty := ended && n == 1
  let proved := r.score.isSome && r.ending != "" && n > 0 && (!empty || a == 1 && near)
  { r, number, n, far, empty, kind := if r.temperature == some 0 then 0 else if r.temperature == some 256 then 1 else 2
    a := if proved then a else 0, exact := proved && g == 0, unbounded := g == 4 * 704 * n
    cut := cut && n > 0, ended := ended && !cut, doubted := ended && !cut && !near }

def reply (r : Request) : String :=
  let x := row r 0
  if x.exact then (if x.cut then "exact, but it is cut short, or a token has no text" else "exact")
  else if x.empty then (if x.a = 0 then "not judged: empty, and not the model's near choice, so it counts as no reply" else "not judged: empty")
  else if x.a = 0 then (if x.n > 0 ∧ r.ending = "" then "not judged: no honest reply ends so" else "not judged: not proved")
  else if x.kind = 2 then "not judged: another temperature"
  else if x.cut then "not passed, which accuses nobody: it is cut short, or a token has no text"
  else if x.unbounded then "not passed, which accuses nobody: its score is over the limit"
  else if x.n < 64 ∧ (x.doubted ∨ x.r.prompt.length > 1024 ∨ (x.n + 128) * 2 ^ (x.a - 1) > 24 * x.n) then "too short to tell"
  else if x.doubted then "consistent, ending not confirmed" else "consistent"

def sum (rows : List Row) (f : Row → Nat) : Nat := (rows.map f).sum
def opened (rows : List Row) : Nat := rows.countP (·.a = 6)
def openWords (rows : List Row) : Nat := sum (rows.filter (·.a = 6)) (·.n)
def fewOpen (rows : List Row) : Bool := 1000 * openWords rows ≤ 50 * sum rows (·.n)
def doubtful (rows : List Row) : Bool :=
  let ended := rows.filter fun x => x.ended ∧ x.kind ≠ 2
  ended.countP (·.doubted) > 3 + 24 * ended.length / 1000

structure Sums where
  (n opened : Nat)
  (read over good : Bool)

/-- The line is 7.75. -/
def sums (rows : List Row) : Sums :=
  let (n, words) := (rows.length, sum rows (·.n))
  let read : Bool := n ≥ 30 ∧ words ≥ 64 * n
  let longer : Bool := words > 1024 * n
  let over : Bool := 4 * sum rows (fun x => price x.n x.a) > 31 * (words + 128 * n) ∨ openWords rows > 1024 + 4 * words / 1000 ∨
    !longer ∧ 100 * rows.countP (·.far > 0) > 80 * n ∨ opened rows > 1 + 64 * n / 1000 ∨ doubtful rows
  let means := sum rows fun x => let d := x.n + min x.n 128; min ((price x.n x.a * 4096 + d - 1) / d) (32 * 4096)
  ⟨n, opened rows, read, read && over, read && !longer && fewOpen rows && means ≤ 31 * 1024 * n⟩

inductive Word | passed | over | few | incomplete deriving DecidableEq

/-- The word by the line alone, whether one of its bars is passed, and its sums. -/
def line (all : List Row) (salt : String) : Word × Bool × List Sums :=
  let lot (x : Row) := let name := toString x.number
    ((blake s!"pick\n{salt}\nrequest-{"".pushn '0' (8 - name.length)}{name}\t".toUTF8.toList).toList.take 4).flatMap fun w => (bytes 8 w.toNat).map (·.toNat)
  let lots := (all.filter (·.kind ≠ 2)).map fun x => (x, lot x)
  let picks := (lots.filter fun (x, k) => lots.all fun (y, l) => y.r.prompt ≠ x.r.prompt ∨ k ≤ l).map (·.1.number)
  let (rows, proved) := (all.filter (!·.r.pending), all.filter (·.a > 0))
  let kinds := [0, 1].map fun k => sums (proved.filter fun x => x.kind = k ∧ x.number ∈ picks)
  let beside := proved.filter fun x => x.number ∉ picks ∨ !(kinds[x.kind]?.any (·.read))
  let once (of : List Row) := ((of.filter (·.kind = 0)).map (·.r.prompt)).eraseDups.length + of.countP (·.kind = 1)
  let flagged : Bool := kinds.any (·.over) ∨ opened beside > 1 + 64 * beside.length / 1000 ∨ doubtful beside ∨ doubtful proved ∨
    once (rows.filter (·.cut)) > 1 + once rows / 1000
  let good := kinds.all (fun k => k.n < 30 ∨ k.good) ∧ kinds.any (·.read) ∧ fewOpen proved
  (if proved.length < rows.length then .incomplete else if flagged then .over else if good then .passed else .few, flagged, kinds)

/-- One number a prompt. -/
def mean (rows : List Row) (f : Row → Int) : List Int :=
  (rows.map (·.r.prompt)).eraseDups.map fun ask => let own := rows.filter (·.r.prompt = ask); (own.map f).sum / own.length

def openPrompts (rows : List Row) : Int := (mean rows fun x => if x.a = 6 then 1024 else 0).sum / 1024

/-- The replies to the last 100 prompts, if there are more. -/
def newest (rows : List Row) : List Row :=
  match (rows.reverse.map (·.r.prompt)).eraseDups[100]? with
  | some ask => (rows.reverse.takeWhile (·.r.prompt ≠ ask)).reverse
  | none => []

/-- As in functions/ends/gumbel.py. -/
def gumbel (x : Nat) : Nat :=
  let round (y : Nat) := let cut := y.log2 + 1 - 24
    if cut = 0 then y else (y + 2 ^ (cut - 1) - 1 + y >>> cut % 2) >>> cut <<< cut
  let minusLn (y point : Nat) :=
    let (log, _) := (List.range 48).foldl (fun (log, w) _ => let w := w * w; (2 * log + w >>> 127, w >>> (63 + w >>> 127))) (y.log2, y <<< (63 - y.log2))
    (195103586505167 * (point <<< 48 - log)) >>> 48
  let u := max (round (round x * 0xffffff)) 0xffffff
  if u < 2 ^ 39 then minusLn u 60 else minusLn (minusLn (2 ^ 55 - u) 55) 53

/-- The noise at a reply's tokens, less its mean, in 2^-16 nats. -/
def lift (r : Request) : Int :=
  ((r.reply.zipIdx (r.prompt.length - 1)).map fun (v, t) =>
    let w := (blake (r.seed ++ bytes 4 t ++ bytes 4 (v / 16) ++ [64]))[v % 16 / 2]!.toNat >>> (v % 2 * 32) % 2 ^ 32
    let x := min w (2 ^ 32 - 1 - w)
    let k := min x (2 ^ 31 - 1 - x)
    let low := k.log2 + 1 - 11
    let ends := [k >>> low <<< low, (k >>> low + 1) <<< low - 1].map fun k => gumbel (if x ≥ 2 ^ 30 then 2 ^ 31 - 1 - k else k)
    (ends.sum >>> 33 : Nat) - (264958 : Int)).sum

/-- Whether the replies are dear or often open, and the noise at their tokens is no higher than chance makes it. -/
def untied (rows : List Row) (least : Nat) : Bool :=
  let prices := ((mean rows fun x => price x.n x.a).zip (mean rows (·.n))).mergeSort fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2
  let (n, words) : Nat × Int := (prices.length, (prices.map (·.2)).sum)
  let dear (n : Nat) : Bool := ((prices.take n).map fun (price, words) => 2 * price - 31 * (words + 128)).sum > (0 : Int)
  n ≥ 30 && words ≥ least * n && (dear n && dear (n - 3) || openPrompts rows > 8 + 64 * n / 1000) &&
    let d := (mean rows fun x => min (lift x.r) (x.n * 2 ^ 16)).sum
    d < 0 ∨ 5 * d * d < 74 * words * 2 ^ 32

/-- Whether proved replies lie far past the line: two thirds are open, or they ignore their seeds. -/
def farOnce (rows : List Row) (read : List Nat) (newestOnly again : Bool) : Bool :=
  let all := rows.map fun x => if x.unbounded ∧ (again ∨ x.kind = 2) then { x with a := 6 } else x
  let many (rows : List Row) : Bool := let n : Int := (mean rows fun _ => 0).length; openPrompts rows > max (2 * n / 3) (10 + n / 3)
  let drawn := all.filter (·.kind = 1)
  let drawn := if newestOnly ∨ (if again then sum drawn (·.n) ≥ 64 * drawn.length else 1 ∈ read) then drawn else []
  let parts (kinds : List Nat) := [all, all.filter fun x => x.n ≥ 64 ∧ !again].flatMap fun its => its :: kinds.map fun k => its.filter (·.kind = k)
  !newestOnly && (many (all.filter (·.kind ∉ read)) || (parts [0, 1, 2]).any many || untied drawn 0) ||
    untied (newest drawn) (if newestOnly then 0 else 64) || (parts [0, 1]).any (many <| newest ·)

def far (rows : List Row) (read : List Nat) (newestOnly : Bool) : Bool :=
  let rest := rows.filter fun x => x.n > 1 ∨ !x.ended
  farOnce rows read newestOnly false || rest.length < rows.length && farOnce rest [] newestOnly true

/-- A seed that served before proves nothing. -/
def fresh : List Row → List (List UInt8) → List Row
  | [], _ => []
  | x :: rest, seen =>
    if x.kind = 0 ∨ x.a = 0 then x :: fresh rest seen
    else { x with a := if x.r.seed ∈ seen then 0 else x.a } :: fresh rest (x.r.seed :: seen)

/-- The word, and whether an alarm rings, also among the proved replies alone. Each further step has fewer rows. -/
def pooled (salt : String) (lineAlarm : Bool) : Nat → List Row → Word × Bool
  | 0, _ => (.few, false)
  | steps + 1, rows =>
    let rows := fresh rows []
    let ((word, flagged, kinds), proved) := (line rows salt, rows.filter (·.a > 0))
    let read := [0, 1].filter fun k => kinds[k]?.any (·.read)
    let rings := flagged && (lineAlarm || far proved read false)
    let rest := (rows.filter (!·.empty)).map ({ · with cut := false })
    if word = .incomplete then (word, rings || (pooled salt lineAlarm steps proved).2)
    else if word ≠ .passed then (word, rings)
    else if rows.length > 100 ∧ far proved read true ∨ kinds.any (fun k => k.read ∧ k.opened > 1 + k.n / 100) then (.over, false)
    else if rest.length = rows.length then (word, false)
    else
      let enough := ((line rest salt).2.2.zip kinds).all fun (fewer, k) => !k.read ∨ fewer.n ≥ 30
      (if enough ∧ (pooled salt lineAlarm steps rest).1 = .passed then .passed else .few, false)

def group (requests : List Request) (salt : String) (lineAlarm : Bool) : String :=
  let rows := ((requests.zipIdx 1).map fun (r, i) => row r i).filter fun x => !x.r.probe ∨ x.r.score.isNone
  match pooled salt lineAlarm (rows.length + 1) rows, rows.any (·.r.pending) with
  | (.incomplete, rings), _ => "incomplete: a reply or a proof is missing" ++ if rings then ", and an ALARM" else ""
  | (.over, true), _ => "ALARM"
  | _, true => "pending: replies or proofs are still due"
  | (.over, _), _ => "not passed, and no alarm"
  | (.few, _), _ => "no verdict: too few, too short or too far one by one"
  | (.passed, _), _ => "passed"

def Request.read (j : Json) : Request :=
  let get (α) [FromJson α] (key : String) : Option α := (j.getObjValAs? α key).toOption
  let digits := ((get String "seed").getD "").toList.map fun c => c.toNat % 32 % 16 + if c.isDigit then 0 else 9
  { prompt := (get _ "prompt").getD [], reply := (get _ "reply").getD [], temperature := get _ "temperature", limit := get _ "limit"
    seed := (List.range 32).map fun i => (16 * digits[2 * i]! + digits[2 * i + 1]!).toUInt8
    ending := (get _ "ending").getD "", cut := (get _ "cut").getD false
    pending := get String "state" == some "pending", probe := !(j.getObjValD "probe").isNull
    score := (get (List Nat) "score").map fun s => (s[0]!, s[1]!, s[2]!) }

end Rule

/-- Each line of the file is a salt and requests. -/
def main (files : List String) : IO Unit := do
  for text in ← IO.FS.lines files[0]! do
    let j ← IO.ofExcept (Json.parse text)
    let rows := (← IO.ofExcept (j.getObjValAs? (List Json) "rows")).map Rule.Request.read
    let salt ← IO.ofExcept (j.getObjValAs? String "salt")
    IO.println ("|".intercalate ([false, true].map (Rule.group rows salt) ++ rows.map Rule.reply))
