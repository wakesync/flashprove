-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Sheet.lean: the texts read from files, and why the kernel says no. The parsers aren't proved, so the system is whatever they make of the pinned bytes. -/
import KL.Klv
import KL.KindParse
import KL.Shell
namespace KL.Main
open KL.Run KL.File KL.Hash KL.Act KL.Klv KL.Parse HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat

inductive Given | dense (l : Array ℤ) | pick (l : Array ℕ) | first (least : Array ℕ) | depth (least : Array ℕ) | digit (tape low width : ℕ)
structure Sheet where
  modulus : ℕ
  code : Code
  (rows tail slots classes : ℕ)
  maskShape : List ℕ
  part : KL.Part
  certs : List Cert
  cards : List ℕ
  given : List (ℕ × Given)
  kinds : Kinds
  moves : List Move
set_option linter.unusedVariables false in
text_of Given Sheet Side
def Sheet.data (F : Sheet) (tapes : ℕ → ByteArray) : Data := F.given.filterMap fun q => match q.2 with
  | .digit d low width => some (q.1, .digit (tapes d) low width) | .dense l => some (q.1, .dense l) | .pick l => some (q.1, .pick l) | _ => none
def Sheet.lists (F : Sheet) : List (ℕ × Bool × Array ℕ) := F.given.filterMap fun q => match q.2 with | .first l => some (q.1, false, l) | .depth l => some (q.1, true, l) | _ => none
/-- The code of the copy that a one-time program pins. -/
def Sheet.longer (F : Sheet) : Option Code := F.moves.findSome? fun | .draw _ _ _ watch => watch.findSome? (fun | .pinned _ f _ _ C => if f = copy then some C else none | _ => none) | _ => none

/-! ## Why the kernel says no -/

def walk (cfg : Config) : List Move → ℕ → State → Ix → (ℕ × Move × State) ⊕ State
  | [], _, z, _ => .inr z
  | m :: ms, n, z, x => match x.step cfg z m with
    | none => .inl (n, m, z)
    | some z' => walk cfg ms (n + 1) z' (x.after cfg z' m)
def atoms : Step → List Step | .both a b => atoms a ++ atoms b | x => [x]
def clipped (s : String) : String := if s.length > 6000 then (s.take 6000).toString ++ " .." else s
def lines (c : Claim) : String := s!"pending {c.pending}" ++ String.join (c.terms.mapIdx fun i t => s!"\n    {i}: {put t}")
def stuck (z : State) (beside : List Claim) : Claim → List Step → ℕ → String
  | c, [], _ => s!"all steps apply and give {lines c}"
  | c, x :: xs, n => match x.apply z.now beside z.live c with
    | some c' => stuck z beside c' xs (n + 1)
    | none => s!"step {n} doesn't apply: {put x}\n  to {lines c}"
def fails (z : State) : Rule → String
  | .cross (.steps _ o beside xs) | .third _ (.shared (.steps _ o beside xs)) | .exact _ (.shared (.steps _ o beside xs)) => let cs := beside.map (·.c); stuck { z with now := o.now, live := cs.filterMap unitOf } cs o.c (xs.flatMap atoms) 0
  | .cross (.lift ts given more) => s!"spans {ts.map (Term.span (given ++ more))}"
  | .cross (.apart ts bounds ..) => s!"spans {ts.map (Term.span bounds)}"
  | _ => "the rule's own conditions fail"
def why (cfg : Config) (z : State) : Move → String
  | .claim d i x => ((z.sides[d]?.bind (pull i ·.todo.claims)).map fun q => stuck z (z.known.claims ++ q.2) q.1 (atoms x) 0).getD "no such claim"
  | .prove c xs => stuck z z.known.claims c (xs.flatMap atoms) 0
  | .live i (some x) _ => ((pull i z.live).map fun q => stuck z z.known.claims q.1 (atoms x) 0).getD "no such claim"
  | .pay d r => match r.apply cfg.book (z.sure ++ z.lucky) with
    | none => fails z r
    | some q => s!"the rule needs, and doesn't find: {put (q.1.without (z.known.add ((z.sides[d]?.map fun s => s.todo.without q.2).getD {})))}"
  | .learn r => match r.apply cfg.book z.sure with
    | none => fails z r
    | some q => s!"the rule needs, and doesn't find: {put (q.1.without z.known)}"
  | .draw _ counts made watch => s!"facts that can't be watched: {put (watch.filter fun f => (watchErr cfg z counts made f).isNone)}; made that don't fit: {put (made.filter fun q => q.1 ∈ z.ids ∨ ¬ q.2.2.fits (counts.getD q.2.1 0))}; claims not covered: {put ((z.live ++ z.checks).filter fun c => ¬ c.covered z.now counts)}"
  | .merge d i j _ => s!"claims: {put ([i, j + if j < i then 0 else 1].filterMap fun k => z.sides[d]?.bind (·.todo.claims[k]?))}"
  | .define id ps b => s!"taken {decide (id ∈ z.ids)}, clean {decide (z.clean cfg (ids b))}, closed {decide (closedIn z.now ps [] b)}"
  | _ => ""
def bits (q : ℚ≥0) : Float := if q = 0 then 999 else let s := q.den.log2 - 60; let t := q.num.log2 - 60
  (Float.ofNat (q.den >>> s)).log2 + s.toFloat - (Float.ofNat (q.num >>> t)).log2 - t.toFloat
def since (t : ℕ) : IO String := do pure s!"{(← IO.monoMsNow) - t} ms"
def hex (b : Bytes) : String := b.foldl (fun s (x : UInt8) => (s.push (x >>> 4).toNat.digitChar).push (x &&& 15).toNat.digitChar) ""
def load (file : String) : IO Sheet := do
  let t ← IO.monoMsNow; let a ← Shell.read file; let d := Task.spawn fun _ => blake false a
  let F ← IO.ofExcept (Parse.read Sheet a); IO.println s!"{file} {hex (L d.get)}: {F.moves.length} moves, {← since t}"; pure F
def explain (cfg : Config) (ms : List Move) (z : State) (more : Props) (rules : List Props) (luck : List Fact) (seen : List ℕ) : IO Unit := do
  match walk cfg ms 0 z (.of z) with
  | .inl (n, m, z) => IO.println s!"NO at move {n} (from 0), round {z.now}: {clipped (put m)}\n  {clipped (why cfg z m)}"
  | .inr z =>
    IO.println (clipped s!"NO at the end: sides {z.sides.length}, debts {put (z.sides.flatMap (·.todo.debts))}, open claims {put (z.checks.filter fun c => c.pending ≠ [] ∨ ¬ ids c.terms ⊆ z.shown ++ cfg.own)}")
    IO.println s!"facts not watched {put (luck.filter (· ∉ z.lucky))}, leaves not shown {seen.filter (· ∉ z.shown)}"
    for g in z.goals do
      IO.println (clipped s!"a goal lacks {put (more.without g)}")
      unless ∃ R ∈ rules, R.sub g do for R in rules do IO.println (clipped s!"and of a branch's rules {put (R.without g)}")
/-- One program alone. A run whose end lacks only goals still gives what the verifier does. -/
def check (what : String) (sane : Bool) (cfg : Config) (ms : List Move) (z : State) (more : Props) (rules : List Props) (luck : List Fact) (seen : List ℕ) : IO (Option (Bool × Ahead)) := do
  let t ← IO.monoMsNow
  let .ok y := Swift.run cfg ms 0 (.of z) | do explain cfg ms z more rules luck seen; pure none
  let yes := y.final cfg ∧ y.meets more (some rules) ∧ luck ⊆ y.lucky ∧ seen.all y.shown.contains
  let credit := y.tossed.reverse.map fun q => bits q.2 + q.1.toFloat; let top := credit.foldl min 999
  IO.println s!"{what}: all moves run, {← since t}; {credit.length} draws, worst 2^-{top} at round {credit.findIdx (· == top)}, {credit.countP (· < 128)} over 2^-128, sum 2^-{100 - (credit.foldl (fun s q => s + Float.exp2 (100 - q)) 0).log2}, without work 2^-{100 - (y.tossed.foldl (fun s q => s + Float.exp2 (100 - bits q.2)) 0).log2}"
  unless yes do explain cfg ms z more rules luck seen
  IO.println (if !sane then "NO: sizes, ids or coins in rules" else if yes then "the kernel takes the schedule" else "NO")
  pure (some (yes ∧ sane, ⟨y.ops cfg, y.tossed.reverse.map (·.1), y.checks, 0, 0⟩))
def checkOnce (S : Programs) : IO (Option (Bool × Ahead)) := let t := S.tie false false
  check s!"one-time (sample 2^-{bits (errSample S.rows S.code)})" S.sane (S.cfg false) t.moves (S.start false) ⟨[S.past t.rows, S.answered t], []⟩ S.once.rules
    [.pinned t.rows copy t.z S.rows (S.codeAt true), .outside copy t.z S.rows (S.codeAt true)] [t.ans, t.z]
def checkBatch (T : Papers) (safe : Bool) : IO (Option (Bool × Ahead)) := let S := T.pair
  if safe then do
    let one what ms z := check what (apart S.begin.ids) S.config ms z ⟨[], [.good S.word 0 S.rows, .good S.other 0 S.guard.rows]⟩ T.part.rules [] []
    let some (yes, A) ← one "batch" T.moves.1 S.begin | pure none
    let all ← (List.range S.index.choices.length).allM fun d => do
      let same := (← one s!"side {d} alone" (S.path false d) (S.solo d)).any fun B => B.1 ∧ B.2.ops = A.ops ∧ B.2.checks = A.checks
      IO.println s!"side {d} alone gives the same verifier: {same}"; pure same
    pure (some (yes ∧ all, A))
  else check "batch" S.toPrograms.sane (S.cfg true) T.moves.1 (S.start true) ⟨[], [.good S.word 0 S.rows]⟩ T.part.rules [] []

/-! ## Files -/

def side (α : Type) [Text α] (file : String) : IO (Option α) := do
  if ← System.FilePath.pathExists file then
    match (get : P α) { a := ← Shell.read file } with | .ok x _ => pure (some x) | .error e _ => throw (.userError s!"{file}: {e}")
  else pure none
def tie (file : String) : IO (Sheet × Tie) := do
  let F ← load file
  let some (r, a, z) ← side (ℕ × ℕ × ℕ) (file ++ ".tie") | throw (.userError s!"no {file}.tie")
  pure (F, ⟨F.moves, r, a, z⟩)
/-- The texts by their roles. -/
abbrev Sources := String → Option ByteArray
def programs : List String := ["once", "once2", "gonce", "gonce2", "link", "link2", "glink", "glink2"]
def roles : List String := ["batch", "batch.texts", "batch.ends", "batch.guard", "again", "again.texts", "laid", "glaid"] ++ programs.flatMap fun k => [k, k ++ ".tie"]
/-- Later roles, which the pin names only if they are there. -/
def further : List String := "batch.index" :: (List.range 8).map (s!"tape{·}") ++ ["once.bound", "gonce.bound"] ++ (List.range 16).map (s!"tape{· + 8}") ++ ["batch.keyed", "once.keyed", "gonce.keyed"]
def sources (file : String) (opt : String → Option String) : IO Sources := do
  let seen ← IO.mkRef ([] : List (System.FilePath × ByteArray))
  let all ← (roles ++ further).filterMapM fun r => do
    let l := r.splitOn "."
    let some f := if l[0]! = "batch" then some file else opt l[0]! | return none
    let f := ".".intercalate (f :: l.tail)
    if (l[0]! = "batch" ∧ l.tail ≠ [] ∨ l.tail ∈ [["bound"], ["keyed"]]) ∧ !(← System.FilePath.pathExists f) then return none
    let p : System.FilePath ← IO.FS.realPath f <|> (pure ⟨f⟩ : IO _)
    if let some a := (← seen.get).lookup p then return some (r, a)
    let a ← Shell.read f; seen.modify ((p, a) :: ·); return some (r, a)
  pure (all.lookup ·)
def begun (α : Type) [Text α] (a : ByteArray) : Except String α := match (get : P α) { a } with | .ok x _ => .ok x | .error e _ => .error e
/-- A link runs on the first side alone. -/
def alone (t : Tie) : Tie := { t with moves := .choose [] [] :: t.moves }
def half (tapes : ℕ → ByteArray) (h : Half) (first second link link' : Option (Sheet × Tie)) : Half :=
  first.elim h fun F => { h with code := F.1.code, longer := F.1.longer, part := { F.1.part with laws := F.1.part.laws ++ second.elim [] (·.1.part.laws.filter (· ∉ F.1.part.laws)), door := .shut }, data := F.1.data tapes, ties := (F.2, second.map (·.2)), links := link.map (alone ·.2, link'.map (alone ·.2)) }
def spelt (a : ByteArray) : ByteArray := let d (c : UInt8) : UInt8 := if c ≤ 57 then c - 48 else c - 87
  ⟨(Array.range (a.size / 2)).map fun i => 16 * d (a.get! (2 * i)) + d (a.get! (2 * i + 1))⟩
def bare (code : Code) (rows tail : ℕ) (frame : Bytes) (bound : Option ByteArray) (indexFrame : Bytes := []) : Half := ⟨code, rows, tail, ⟨[], [], [], [], [], none, .shut⟩, [], (⟨[], 0, 0, 0⟩, none), frame, none, none, bound.elim [] (L <| spelt ·), indexFrame, none⟩
def batchOf (a : ByteArray) : Option ByteArray → Except String (Sheet × Index) | none => do pure (← Parse.read Sheet a, {}) | some b => readTwo Sheet Index a b
/-- The statement's digest and the index's frame, a line each. -/
def keyedIn (a : Option ByteArray) : Bytes × Bytes := let l := (L (a.getD .empty)).splitOn 10; (l.getD 0 [], l.getD 1 [])
/-- The row that no request uses, or 0. -/
def shutIn (src : Sources) : ℕ := (begun ((ℕ × ℤ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) ((src "batch.ends").getD .empty)).toOption.elim 0 (·.2.2)
/-- The listed scores and the highest temperature; none, unless the text has just these ten numbers. -/
def listedIn (src : Sources) : ℕ × ℕ := (Parse.read (((ℕ × ℤ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ) ((src "batch.ends").getD .empty)).toOption.elim (0, 0) (·.2)
/-- What the texts say, and whether there is a safeguard. -/
def papers (src : Sources) : Except String (Papers × Bool) := do
  let sheet (k : String) : Except String (Option Sheet) := (src k).mapM fun a => (Parse.read Sheet a).mapError (s!"{k}: " ++ ·)
  let once := programs.map fun k => Task.spawn fun _ => show Except String _ from do
    (← sheet k).mapM fun F => do let (r, a, z) ← Parse.read (ℕ × ℕ × ℕ) ((src (k ++ ".tie")).getD .empty); pure (F, (⟨F.moves, r, a, z⟩ : Tie))
  let twice := (src "again").any fun a => src "batch" = some a
  let second := Task.spawn fun _ => if twice then pure none else sheet "again"
  let some a := src "batch" | throw "no batch"
  let (F, index) ← (batchOf a (src "batch.index")).mapError ("batch: " ++ ·)
  let tapes (d : ℕ) := (src s!"tape{d}").getD .empty
  let once ← once.mapM (·.get)
  let second ← if twice then pure (some F) else second.get
  if second.isSome ∧ (src "again.texts").map L ≠ (src "batch.texts").map L then throw "the second attempt's texts differ from the first's"
  let words := ((L ((src "batch.texts").getD .empty)).splitOn 10).toArray
  let (vocabulary, start, question) := (← (src "batch.ends").mapM (begun (ℕ × ℤ × ℕ))).getD (0, -1, 0)
  let spans ← if F.lists.isEmpty then pure 1 else do pure (← begun (ℕ × ℤ × ℕ × ℕ) ((src "batch.ends").getD .empty)).2.2.2
  let (marked, heats, members) := (begun ((ℕ × ℤ × ℕ × ℕ) × ℕ × ℕ × ℕ) ((src "batch.ends").getD .empty)).toOption.elim (0, 0, 0) (·.2)
  let g ← (src "batch.guard").mapM (Parse.read (Code × ℕ × ℕ × ℕ × ℕ))
  let (code, rows, tail, verdicts, told) := g.getD (F.code, 0, 0, 0, 0)
  let keyed := keyedIn (src "batch.keyed")
  let all := F :: (if twice then [] else second.toList) ++ once.reduceOption.map (·.1)
  pure ({ F with model := half tapes (bare F.code F.rows F.tail (words.getD 0 []) (src "once.bound") (keyedIn (src "once.keyed")).2) once[0]! once[1]! once[4]! once[5]!, guard := half tapes (bare code rows tail (words.getD 2 []) (src "gonce.bound") (keyedIn (src "gonce.keyed")).2) once[2]! once[3]! once[6]! once[7]!
                 part := { F.part with laws := F.part.laws ++ second.elim [] (·.part.laws.filter (· ∉ F.part.laws)), door := .shut }, verdicts, told, moves := (F.moves, second.map (·.moves)), certs := all.flatMap (·.certs), kinds := all.flatMap (·.kinds), describe := words.getD 1 [], states := keyed.1, indexFrame := keyed.2, scores := (listedIn src).1, hottest := (listedIn src).2, data := F.data tapes, index, lists := if marked / 64 % 1024 = 0 then F.lists else [(2 ^ 40, false, #[])], spans := if marked / 64 % 1024 = 0 then spans else 0
                 cards := (second.filter (16 ∈ F.cards ++ ·.cards)).elim F.cards (F.cards.rightpad (F.moves.countP (· matches .commit ..)) 0 ++ 99 :: ·.cards)
                 terms := ⟨⟨if g.isSome then question else 0, marked % 2 = 1, heats, members, marked / 2 % 4, marked / 8 % 2 = 1, marked / 16 % 2 = 1, marked / 32 % 2 = 1, Ends.lengthOf (marked / 64 % 1024), .ofWord (marked / 2 ^ 16), if start < 0 then none else some start.toNat⟩, vocabulary, ((F.part.own.getD 3 (0, [])).2.headD 0) + 1, shutIn src⟩ }, g.isSome)
def texts (file : String) (opt : String → Option String) : IO (Papers × Bool) := do
  let t ← IO.monoMsNow; let q ← IO.ofExcept (papers (← sources file opt)); IO.println s!"{file}: {q.1.moves.1.length} moves, {← since t}"; pure q
def yes (b : Bool) : String := if b then "YES" else "NO"
end KL.Main
