-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeptText.lean: the file of what is kept. Not proved: keep gives out only a file that reads back. -/
import KL.KlvThin
import KL.Sheet
namespace KL.Klv
open KL.Parse
instance : Text ByteArray := ⟨do pure (← get (α := List UInt8)).toByteArray, (put ·.toList)⟩
text_of Ends.Probe Ends.Probing
instance : Text Ends.Probing := ⟨fun s => match word s with | .ok k s' => if k = Parse.keyOf "test" then Ends.Probing.text.get s' else .ok {} s | .error .. => .ok {} s, fun x => if x = {} then "" else "test " ++ Ends.Probing.text.put x⟩
set_option linter.unusedVariables false in
text_of KL.Routine KL.Ops KL.Ahead Klv.Datum KL.Tie Klv.Half Ends.Manner Ends.Terms Klv.Papers
deriving instance Hashable for Var, Aff, Head, KL.Term
structure Out where
  s : String := ""
  factors : Std.HashMap Factor ℕ := {}
  terms : Std.HashMap KL.Term ℕ := {}
  sums : Std.HashMap (List KL.Term) ℕ := {}
abbrev Pen := StateM Out Unit
def say (w : String) : Pen := modify fun o => { o with s := o.s ++ w ++ " " }
def factor (f : Factor) : Pen := do
  if let some n := (← getThe Out).factors[f]? then say (toString n) else say (put f); modify fun o => { o with factors := o.factors.insert f o.factors.size }
def term (t : KL.Term) : Pen := do
  if let some n := (← getThe Out).terms[t]? then say (toString n) else
    say s!"+ {t.coef} {put t.bound} {t.fs.length}"; t.fs.forM factor; modify fun o => { o with terms := o.terms.insert t o.terms.size }
def terms (ts : List KL.Term) : Pen := do say (toString ts.length); ts.forM term
def claims (cs : List Claim) : Pen := do say (toString cs.length); cs.forM fun c => do say s!"+ {put c.pending}"; terms c.terms
def pen : Ops → Pen
  | .reject => say "reject"
  | .check cs => do say "check"; claims cs
  | .draw now counts made rest => do say s!"draw {now} {put counts} {put made}\n"; pen rest
  | .send id shape rest => do say s!"send {id} {put shape}\n"; pen rest
  | .commit id n rows rest => do say s!"commit {id} {n} {rows}\n"; pen rest
  | .query id f M s i r rest => do say s!"query {id} {f} {M} {s} {i} {r}\n"; pen rest
  | .define id ps ts rest => do say s!"define {id} {put ps}"; terms ts; say "\n"; pen rest
  | .ghost id (.sum ps ts) rest => do say s!"ghost {id} sum {put ps}"; terms ts; say "\n"; pen rest
  | .ghost id (.residue q ps ts) rest => do say s!"ghost {id} residue {q} {put ps}"; terms ts; say "\n"; pen rest
  | .ghost id (.digits ps ts a b c d) rest => do say s!"ghost {id} digits {put ps}"; terms ts; say s!"{a} {b} {c} {put d}\n"; pen rest
  | .ghost id (.sumG ps ts) rest => do say s!"ghost {id} sumG {put ps}"; terms ts; say "\n"; pen rest
  | .ghost id (.exp ps ts) rest => do say s!"ghost {id} exp {put ps}"; terms ts; say "\n"; pen rest
  | .ghost id g rest => do say s!"ghost {id} {put g}\n"; pen rest
  | .routine id R rest => do say s!"routine {id} {put R}\n"; pen rest
def writeAhead (A : Ahead) : ByteArray := ((do pen A.ops; say (put A.works); claims A.checks; say s!"{A.worst} {A.total}" : Pen).run {}).2.s.toUTF8
def Papers.shut (T : Papers) : Papers := { T with model.part.door := .shut, guard.part.door := .shut, part.door := .shut }
def Papers.onFiles (T : Papers) (f : ByteArray → ByteArray) : Papers := let g (D : Data) : Data := D.map fun q => match q.2 with | .digit a low width => (q.1, .digit (f a) low width) | _ => q
  { T with data := g T.data, model.data := g T.model.data, guard.data := g T.guard.data }
/-- Eleven parts and 24 tapes, each behind its length; an empty second attempt is the first. -/
def writeKept (k : Kept) : ByteArray := let T := k.papers
  let tapes := ((T.data ++ T.model.data ++ T.guard.data).filterMap fun q => match q.2 with | .digit a .. => some a | _ => none).eraseDups
  let parts := Task.spawn (fun _ => (put (T.onFiles fun a => ⟨#[(tapes.idxOf a).toUInt8]⟩)).toUTF8) :: ([k.model, k.link, k.guard, k.guardLink, k.batch].flatMap fun A =>
    [Task.spawn fun _ => writeAhead A.1, Task.spawn fun _ => if A.2 = A.1 then .empty else writeAhead A.2]) ++ (tapes.rightpad 24 .empty).map .pure
  parts.foldl (fun a t => a ++ (FlashProve.Compiler.littleEndian 8 t.get.size).toByteArray ++ t.get) (.emptyWithCapacity ((parts.map (·.get.size + 8)).sum + 4096))
def cutUp (a : ByteArray) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, o => let l := (Quick.Run.rd8 a o).toNat; (o + 8, o + 8 + l) :: cutUp a n (o + 8 + l)
def readKept (a : ByteArray) : Option Kept := do
  let p :: l := cutUp a 35 0 | none
  let tapes := (l.drop 10).map fun q => a.extract q.1 q.2
  let l := (l.take 10).map fun q => Task.spawn fun _ => if q.1 = q.2 then some none else (Parse.read Ahead (a.extract q.1 q.2)).toOption.map some
  let T ← (Parse.read Papers (a.extract p.1 p.2)).toOption
  let l ← l.mapM Task.get
  let two (i : ℕ) : Option (Ahead × Ahead) := l[i]!.map fun A => (A, l[i + 1]!.getD A)
  pure ⟨T.shut.onFiles fun x => tapes.getD (x.get! 0).toNat .empty, ← two 0, ← two 2, ← two 4, ← two 6, ← two 8⟩
open FlashProve.Compiler in set_option linter.unusedVariables false in
text_of LeafRule TreeShape
instance : Text (FlashProve.Compiler.Link ℕ) := ⟨do let (a, b, c) ← Text.get; pure ⟨a, b, c⟩, fun l => put (l.statement, l.roots, l.data)⟩
section
open KL.Act KL.Word
set_option linter.unusedVariables false in
text_of Word.Piece
/-- What comes again and again is listed ahead. -/
structure Forms where
  shapes : Array (List ℕ × Bool) := #[]
  tosses : Array (List ℕ × List ℕ) := #[]
  axes : Array (List Var) := #[]
  feeds : Array (List (ℤ × List ℕ) × ℕ × List ℕ × ByteArray) := #[]
def entered {α : Type} [BEq α] (a : Array α) (x : α) : Array α × ℕ := match a.idxOf? x with | some i => (a, i) | none => (a.push x, a.size)
/-- A piece is most often the next message, the next draw's inverse, or this draw's coins. -/
def penRow : List Word.Piece → List ℕ → Name → Forms → StateM Out Forms
  | [], _, _, F => pure F
  | x :: xs, sent, now, F => let (axes, n) := entered F.axes x.term.bound; let F := { F with axes }; match x with
    | .whole id _ => if sent.head? = some id then do say s!"{4 * n}"; penRow xs sent.tail now F else do say s!"3 {put x}"; penRow xs sent now F
    | .coins k _ => do say (if (k.1 + 1, k.2) = now then s!"{4 * n + 1}" else s!"3 {put x}"); penRow xs sent (now.1, now.2 + 1) F
    | .inverse k => do say (if k = (now.1, 0) then "2" else s!"3 {put x}"); penRow xs sent (k.1 + 1, 0) F
    | _ => do say s!"3 {put x}"; penRow xs sent now F
partial def readRow (F : @& Forms) (n : ℕ) (sent : List ℕ) (now : Name) (acc : List Word.Piece) : P (List Word.Piece) := if n = 0 then pure acc.reverse else do
  let c ← nat; let vs := F.axes.getD (c / 4) []
  if c % 4 = 0 then readRow F (n - 1) sent.tail now (.whole (sent.headD 0) vs :: acc) else if c % 4 = 1 then readRow F (n - 1) sent (now.1, now.2 + 1) (.coins (now.1 - 1, now.2) (vs.headD ⟨0, 0⟩) :: acc)
  else let x ← (if c = 2 then pure (.inverse (now.1, 0)) else Text.get : P Word.Piece); readRow F (n - 1) sent (match x with | .inverse k => (k.1 + 1, 0) | .coins .. => (now.1, now.2 + 1) | _ => now) (x :: acc)
def feeding (id : ℕ) (keep : Bool) (sent : List ℕ) : List ℕ := if keep ∧ id >>> 32 = 0 then id :: sent else sent
@[inline] def renamed (f : ℕ → ℕ) (g : Name → Name) (ts : List KL.Term) : List KL.Term := ts.map fun t => { t with fs := t.fs.map fun x => match x.1 with
  | .leaf i => (.leaf (f i), x.2) | .power i => (.power (f i), x.2) | .vec k => (.vec (g k), x.2) | .pow k i => (.pow (g k) i, x.2) | .bit k b => (.bit (g k) b, x.2) | _ => x }
def gaps (o : ℕ) (l : List ℕ) : String := put (l.zipWith (fun a b => (a - b : ℤ)) (o :: l))
partial def ungap (o n : ℕ) (acc : List ℕ) : P (List ℕ) := if n = 0 then pure acc.reverse else do let a := (o + (← int)).toNat; ungap a (n - 1) (a :: acc)
def places (o : ℕ) : P (List ℕ) := do ungap o (← nat) []
/-- A sum is a form, in which leaves and coins have numbers, and the lists of these. -/
def penSum (o now : ℕ) (ps : List Var) (b : Body) : Pen := do
  let is := Std.HashMap.ofList b.ids.zipIdx; let ks := Std.HashMap.ofList b.names.zipIdx; let ts := ⟨0, ps, []⟩ :: renamed (is.getD · 0) (fun k => (ks.getD k 0, 0)) b.terms
  if let some n := (← getThe Out).sums[ts]? then say (toString n) else say "+ 0"; terms ts; modify fun o => { o with sums := o.sums.insert ts o.sums.size }
  say s!"{gaps o b.ids} {gaps now (b.names.map (·.1))} {gaps 0 (b.names.map (·.2))}"
def readSum (o now : ℕ) : P (List Var × Body) := do
  let c : Claim ← Text.get; let is ← places o; let ks := (← places now).zip (← places 0); let a := is.toArray; let b := ks.toArray
  pure ((c.terms.head?.map (·.bound)).getD [], ⟨renamed (a.getD · 0) (b.getD ·.1 (0, 0)) c.terms.tail, is, ks⟩)
def penActs : Acts → (sent : List ℕ) → (last now : ℕ) → Forms → StateM Out Forms
  | .send id shape keep rest, sent, last, now, F => do let (shapes, n) := entered F.shapes (shape, keep); say s!"{4 * n} {(id : ℤ) - last}"; penActs rest (feeding id keep sent) id now { F with shapes }
  | .draw k counts labels made rest, sent, last, now, F => do
    let (tosses, n) := entered F.tosses (counts, labels); say (if k = now ∧ made = [] then s!"{4 * n + 1}" else s!"{4 * n + 2} {k} {put made}"); penActs rest sent last (k + 1) { F with tosses }
  | .drop is ks rest, sent, last, now, F => do say (if is = [] ∧ ks = [] then "27" else s!"3 {gaps last is} {gaps now (ks.map (·.1))} {put (ks.map (·.2))}"); penActs rest sent last now F
  | .row id j xs rest, sent, last, now, F => do say s!"7 {id} {put j} {xs.length}"; penActs rest sent last now (← penRow xs sent.reverse (0, 0) F)
  | .routine id R rest, sent, last, now, F => do
    let (feeds, n) := entered F.feeds (R.ins.map fun q => (q.1 - 8 * R.q, q.2), R.nodes, R.shape, R.code); say s!"15 {id} {R.q} {n}"; penActs rest sent last now { F with feeds }
  | .commit id n rows rest, sent, last, now, F => do say "11"; pen (.commit id n rows .reject); penActs rest sent last now F
  | .query id f M s i r rest, sent, last, now, F => do say "11"; pen (.query id f M s i r .reject); penActs rest sent last now F
  | .define id ps b rest, sent, last, now, F => do say s!"19 {(id : ℤ) - last}"; penSum id now ps b; penActs rest sent id now F
  | .ghost id (.sum ps ts) _ rest, sent, last, now, F => do say s!"23 {(id : ℤ) - last}"; penSum (8 * id) now ps (body ts); penActs rest sent id now F
  | .ghost id g _ rest, sent, last, now, F => do say "11"; pen (.ghost id g .reject); penActs rest sent last now F
  | a, _, _, _, F => do say "11"; pen (left a); pure F
partial def readActs (F : @& Forms) (sent : List ℕ) (last now : ℕ) : P Acts := do
  let c ← nat
  if c % 4 = 0 then let id := (last + (← int)).toNat; let (shape, keep) := F.shapes.getD (c / 4) ([], false); pure (.send id shape keep (← readActs F (feeding id keep sent) id now))
  else if c % 4 < 3 then
    let (counts, labels) := F.tosses.getD (c / 4) ([], []); let (k, made) ← (if c % 4 = 1 then pure (now, []) else Text.get)
    pure (.draw k counts labels made (← readActs F sent last (k + 1)))
  else if c = 27 then pure (.drop [] [] (← readActs F sent last now))
  else if c = 3 then let is ← places last; let ks := (← places now).zip (← Text.get); pure (.drop is ks (← readActs F sent last now))
  else if c = 19 then let id := (last + (← int)).toNat; let (ps, b) ← readSum id now; pure (.define id ps b (← readActs F sent id now))
  else if c = 23 then let id := (last + (← int)).toNat; let (ps, b) ← readSum (8 * id) now; pure (.ghost id (.sum ps b.terms) ⟨[], Act.distinct (KL.under (b.ids ++ b.names.map (·.2))), []⟩ (← readActs F sent id now))
  else if c = 15 then
    let (id, q, n) ← Text.get; let (ins, nodes, shape, code) := F.feeds.getD n default
    pure (.routine id ⟨q, ins.map fun x : ℤ × List ℕ => ((x.1 + 8 * (q : ℕ)).toNat, x.2), nodes, shape, code⟩ (← readActs F sent last now))
  else if c = 7 then let (id, j, n) ← Text.get; let xs ← readRow F n sent.reverse (0, 0) []; pure (.row id j xs (← readActs F sent last now))
  else match ← (Text.get : P Ops) with
    | .commit id n rows _ => pure (.commit id n rows (← readActs F sent last now))
    | .query id f M s i r _ => pure (.query id f M s i r (← readActs F sent last now))
    | .ghost id g _ => pure (.ghost id g ⟨[], Act.distinct g.ids, []⟩ (← readActs F sent last now))
    | .check cs => pure (.check (bodies cs))
    | _ => pure .reject
def lengths : List ℕ → List (ℕ × ℕ) := List.foldr (fun a l => match l with | (n, b) :: m => if a = b then (n + 1, b) :: m else (1, a) :: l | [] => [(1, a)]) []
/-- The routines' codes lie behind the text and a zero. -/
instance : Text Steps where
  get := do
    let (a, b, c, d, (sizes : List ℕ)) ← Text.get; let file := (← getThe St).a
    let codes := (sizes.foldl (fun (o, l) n => (o + n, Array.push l (file.extract o (o + n)))) (file.size - sizes.sum, #[])).2
    let A ← readActs ⟨a, b, c, Array.map (fun (i, n, s, (k : ℕ)) => (i, n, s, codes.getD k .empty)) d⟩ [] 0 0; let w : List (ℕ × ℕ) ← Text.get; let (cs, r) ← Text.get
    pure ⟨A, w.flatMap fun q : ℕ × ℕ => .replicate q.1 q.2, bodies cs, r⟩
  put _ := ""
def writeSteps (A : Steps) : ByteArray := let (F, o) := (do let F ← penActs A.acts [] 0 0 {}; say (put (lengths A.works)); claims (A.mine.map (⟨[], ·.terms⟩)); say (put A.reads); pure F : StateM Out Forms).run {}
  let codes := (F.feeds.toList.map (·.2.2.2)).eraseDups
  codes.foldl (· ++ ·) ((put (F.shapes, F.tosses, F.axes, F.feeds.map fun (i, n, s, a) => (i, n, s, codes.idxOf a), codes.map (·.size)) ++ "\n" ++ o.s).toUTF8.push 0)
end
/-- Three parts. -/
def writeThin (t : Thin) : ByteArray := [(put (t.papers, t.ids, t.heads)).toUTF8, writeSteps t.batch.1, if t.batch.2 = t.batch.1 then .empty else writeSteps t.batch.2].foldl
  (fun a p => a ++ (FlashProve.Compiler.littleEndian 8 p.size).toByteArray ++ p) .empty
def readThin (a : ByteArray) : Option Thin := do
  let [p, q, r] := (cutUp a 3 0).map fun q => a.extract q.1 q.2 | none
  let A ← (Parse.read Steps q).toOption; let (T, ids, heads) ← (Parse.read _ p).toOption
  pure ⟨Papers.shut T, (A, ← (if r.isEmpty then some A else (Parse.read Steps r).toOption)), ids, heads⟩
end KL.Klv
