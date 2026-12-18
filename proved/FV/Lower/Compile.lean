-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the monad to bytes. Unproved code drops the dead instructions, parts the others into tasks, gives each register a slot and shares equal forms and texts.
   Listing.follows then tests that the result computes the draft's outputs. -/
import FV.Lower.Stages
import FV.Lower.Digits

/-- As in dispatch.rs. -/
def FV.OpGroup.number : OpGroup → ℕ
  | .sum => 0 | .table => 1 | .bits => 2 | .view => 3 | .coin => 4 | .step => 5 | .client => 6 | .late => 7 | .far => 8

namespace FV.Low
namespace Encode

/-! ## What machine.rs runs -/

/-- The draft's instruction number origin, with slots for arguments. Its value goes to the slot result, and then the slots frees are emptied.
shared is the place of its form among the listing's, or 0. names are the slots' places in the task's table. -/
structure Step where
  (origin : ℕ) (instr : Instr) (result : ℕ) (frees : List ℕ) (shared : ℕ) (names : List ℕ)
deriving Inhabited
def Step.slots (s : Step) : List ℕ := s.instr.args ++ s.result :: s.frees
def Step.form (s : Step) : List ℕ := s.instr.group.number :: s.instr.code :: s.instr.args.length :: s.slots.length :: s.instr.words
def counted (l : List ℕ) : List ℕ := l.length :: l
def Step.numbers (s : Step) : List ℕ := s.shared :: ((if s.shared = 0 then counted s.form else []) ++ s.names)

/-- A task's steps write its own slots, of which there are size. Later numbers stand for the shared slots, which they only read.
At the stage's end its slots from first on go to the shared slots onto. The rooms are the sizes of the machine's two buffers.
The table and onto are given as runs, whose bases are in the call. number is that of its text. The steps come in parts, each with the number and place of a text. -/
structure Task where
  (size slotsRoom formRoom first : ℕ) (onto : List ℕ) (parts : List (ℕ × ℕ × List Step))
  (number : ℕ := 0) (call gives table : List ℕ := [])
def Task.steps (t : Task) : List Step := t.parts.flatMap (·.2.2)
def Task.text (t : Task) : List ℕ := counted [t.size, t.slotsRoom, t.formRoom, t.first] ++ (counted t.gives ++ (counted t.table ++ counted (t.parts.map (·.2.1))))
def text (steps : List Step) : List ℕ := steps.length :: steps.flatMap Step.numbers
def places (parts : List (List ℕ)) : List ℕ := parts.scanl (fun n l => n + (l.flatMap digits).length) 0
def stageNumbers (stage : List Task) : List ℕ := let calls := stage.map (counted ·.call); counted (places calls) ++ calls.flatten

/-- The inputs have the first shared slots, and spare more follow. -/
structure Listing where
  (inputs spare : ℕ) (outputs : List ℕ) (forms : Array ℕ) (texts : List (List ℕ)) (stages : List (List Task))
def Listing.numbers (l : Listing) : List ℕ := counted [l.inputs, l.spare, l.stages.length, (l.texts.flatten.flatMap digits).length] ++
  (counted l.outputs ++ (counted l.forms.toList ++ (l.texts.flatten ++ l.stages.flatMap stageNumbers)))
def Listing.steps (l : Listing) : List Step := l.stages.flatten.flatMap (·.steps)

/-! ## The tests -/

def Step.listed (forms : Array ℕ) (s : Step) : Bool :=
  s.shared = 0 ∨ forms[s.shared - 1]? = some s.form.length ∧ (forms.extract s.shared (s.shared + s.form.length)).toList = s.form
def Task.told (forms : Array ℕ) (texts : Array (List ℕ)) (places : Array ℕ) (t : Task) : Bool := let table := (spread t.call t.table).toArray
  texts[t.number]? = some t.text ∧ places[t.number]? = t.call[0]? ∧ spread t.call t.gives = t.onto ∧
    ∀ p ∈ t.parts, texts[p.1]? = some (Encode.text p.2.2) ∧ places[p.1]? = some p.2.1 ∧ ∀ s ∈ p.2.2, s.listed forms ∧ s.names.map (table.getD · 0) = s.slots
def Listing.told (l : Listing) : Bool := l.stages.flatten.all (Task.told l.forms l.texts.toArray (places l.texts).toArray)

/-- The register of the draft that each slot holds. -/
abbrev Holding := Array (Option Reg)
def Holding.has (n : ℕ) (h shared : Holding) (slots : List ℕ) (rs : List Reg) : Bool :=
  slots.map (fun k => if k < n then h.getD k none else shared.getD (k - n) none) = rs.map some
def Holding.after (d : Draft) (n : ℕ) (shared h : Holding) (s : Step) : Option Holding := match d.code[s.origin]? with
  | none => none
  | some i => if s.instr = { i with args := s.instr.args } ∧ h.has n shared s.instr.args i.args
      then some (s.frees.foldl (·.setIfInBounds · none) (h.setIfInBounds s.result (some (d.inputs + s.origin)))) else none
def Holding.task (d : Draft) (shared next : Holding) (t : Task) : Option Holding :=
  (t.steps.foldlM (Holding.after d t.size shared) (.replicate t.size none)).bind fun h =>
    (t.onto.zipIdx t.first).foldlM (fun g q => some (g.setIfInBounds q.1 (h.getD q.2 none))) next
def Listing.follows (l : Listing) (d : Draft) (outputs : List Reg) : Bool :=
  (l.stages.foldlM (fun g => List.foldlM (Holding.task d g) g) (Array.ofFn (n := l.inputs + l.spare) fun k => if k < l.inputs then some k.val else none)).any
    (Holding.has 0 #[] · l.outputs outputs)
/-- Each instruction reads only earlier registers. -/
def ordered (d : Draft) : Bool := d.code.zipIdx.all fun q => q.1.args.all (· < d.inputs + q.2)

/-! ## The choices -/

/-- For each register: 0 if it is dead, and otherwise 1 + the place of the last instruction that reads it. Outputs are read past the end. -/
def lastUses (d : Draft) (outputs : List Reg) : Array ℕ := Id.run do
  let n := d.code.size
  let mut last := outputs.foldl (·.setIfInBounds · (n + 1)) (Array.replicate (d.inputs + n) 0)
  for j in [0:n] do
    let k := n - 1 - j
    if last[d.inputs + k]! ≠ 0 then
      for r in d.code[k]!.args do
        if last.getD r 1 = 0 then last := last.set! r (k + 1)
  return last

/-- The tasks, the number of shared slots, and the outputs' slots. A task's own slots are used again, the lowest first.
A long instruction leaves it to the next to empty them, since their number is part of its form.
Tasks without steps empty the shared slots, those with small values only now and then. -/
def allot (d : Draft) (outputs : List Reg) : Array (Array Task) × ℕ × List ℕ := Id.run do
  let (used, n) := (lastUses d outputs, d.inputs + d.code.size)
  let (tasks, stage) := staged d ((Array.range d.code.size).filter (used[d.inputs + ·]! ≠ 0)) outputs
  let stages := stage.foldl max 0 + 1
  -- A register's task, its last reader there, and 1 + the last stage in which another task reads it.
  let mut (home, last, till) := (Array.replicate n n, Array.replicate n 0, Array.replicate n 0)
  for (members, t) in tasks.zipIdx do
    for k in members do
      home := home.set! (d.inputs + k) t
      for a in d.code[k]!.args do
        if home[a]! = t then last := last.set! a k else till := till.modify a (max (stage[t]! + 1))
  for r in outputs do till := till.set! r (stages + 1)
  let mut (own, slot, count, all) := (Array.replicate n 0, Array.range n, d.inputs, Array.replicate stages (#[] : Array Task))
  let mut ending := (List.range d.inputs).foldl (fun e r => e.modify (till[r]! - 1) (·.push r)) (Array.replicate stages #[])
  for (members, t) in tasks.zipIdx do
    let mut (first, free, base, dead, frees) := (0, ({} : Std.TreeSet ℕ), count, ([] : List ℕ), (#[] : Array (List ℕ)))
    for k in members do
      for a in d.code[k]!.args do
        if home[a]! = t ∧ last[a]! = k ∧ till[a]! = 0 then (dead, last) := (own[a]! :: dead, last.set! a n)
      let mut now := []
      if d.code[k]!.words.length < 256 then (now, dead, free) := (dead, [], free.insertMany dead)
      let r := d.inputs + k
      if till[r]! = 0 then
        if let some x := free.min? then (own, free) := (own.set! r x, free.erase x) else (own, first) := (own.set! r first, first + 1)
        now := now.erase own[r]!
      else
        ending := ending.modify (if size d.code[k]! < 32 then (till[r]! - 1) / 8 * 8 + 7 else till[r]! - 1) (·.push count)
        (slot, count) := (slot.set! r count, count + 1)
      frees := frees.push now
    let size := first + count - base
    let number (r : Reg) := if home[r]! ≠ t then size + slot[r]! else if till[r]! = 0 then own[r]! else first + slot[r]! - base
    let steps : Array Step := members.zipWith (fun k now => ⟨k, { d.code[k]! with args := d.code[k]!.args.map number }, number (d.inputs + k), now, 0, []⟩) frees
    all := all.modify stage[t]! (·.push { size, slotsRoom := 0, formRoom := 0, first, onto := .range' base (count - base), parts := [(0, 0, steps.toList)] })
  let work (t : Task) := (t.steps.map (cost ·.instr)).sum
  let ordered (l : Array Task) := ((l.map fun t => (work t, t)).toList.mergeSort fun a b => b.1 ≤ a.1).toArray.map (·.2)
  let emptied (l : Array Task) (e : Array ℕ) := if e.isEmpty then l else l.push { size := e.size, slotsRoom := 0, formRoom := 0, first := 0, onto := e.toList, parts := [] }
  return ((all.map ordered).zipWith emptied ending, count, outputs.map (slot.getD · 0))

/-- Runs for these pairs of a base's place and a distance. -/
def runs (l : Array (ℕ × ℕ)) : List ℕ := Array.toList <| l.foldl (init := #[]) fun (a : Array ℕ) q => let n := a.size
  if 0 < n ∧ a[n - 3]! = q.1 ∧ a[n - 2]! + a[n - 1]! = q.2 then a.modify (n - 1) (· + 1) else a ++ #[q.1, q.2, 1]

/-- Shared slots that lie close together get one base. The most used come first in the table, since small numbers take fewer bytes.
Parts end where a hash says, so that tasks with a small difference share the others. -/
def named (inputs : ℕ) (t : Task) : Task := Id.run do
  let slots := t.steps.flatMap (·.slots)
  let uses := (slots.foldl (fun (m : Std.HashMap ℕ ℕ) k => m.alter k fun x => some (x.getD 0 + 1)) {}).toArray.qsort (·.1 < ·.1)
  let mut (base, place, call, from', before) := (({} : Std.HashMap ℕ ℕ), ({(0, 1)} : Std.HashMap ℕ ℕ), #[0, 0, t.onto.headD 0], 0, 0)
  for (k, _) in uses do
    if t.size + inputs ≤ k ∧ (from' = 0 ∨ before + 64 < k) then from' := k
    (base, before) := (base.insert k from', k)
  for k in slots do
    if base[k]! ∉ place then (place, call) := (place.insert base[k]! call.size, call.push base[k]!)
  let least := max 2 (((uses.map (·.2)).qsort (· > ·)).getD 160 0)
  let table := (uses.map fun (k, n) => (if least < n then 0 else 1, place[base[k]!]!, k - base[k]!)).qsort fun a b => [a.1, a.2.1, a.2.2] < [b.1, b.2.1, b.2.2]
  let name := table.zipIdx.foldl (fun (m : Std.HashMap ℕ ℕ) q => m.insert (call[q.1.2.1]! + q.1.2.2) q.2) {}
  return { t with call := call.toList, gives := runs (t.onto.toArray.map fun k => (2, k - call[2]!)), table := runs (table.map (·.2))
                  parts := ((t.steps.map fun s => { s with names := s.slots.map (name[·]!) }).splitBy fun a b => hash (a.names, b.names) % 128 ≠ 0).map ((0, 0, ·)) }

/-- The first of each text, and the texts' numbers. -/
def distinct {α : Type} (text : α → List ℕ) (l : List α) : List α × Std.HashMap (List ℕ) ℕ :=
  let q := l.foldl (fun (q : Array α × Std.HashMap (List ℕ) ℕ) a => let x := text a; if x ∈ q.2 then q else let n := q.1.size; (q.1.push a, q.2.insert x n)) (#[], {})
  (q.1.toList, q.2)

/-- A form that comes twice in the texts is shared. The forms with the most uses for their length come first. -/
def listing (d : Draft) (outputs : List Reg) : Listing := Id.run do
  let (stages, count, outs) := allot d outputs
  let stages := stages.toList.map (·.toList.map (named d.inputs))
  let (parts, number) := distinct text (stages.flatten.flatMap (·.parts.map (·.2.2)))
  let mut met : Std.HashMap (List ℕ) (ℕ × ℕ) := {}
  for s in parts.flatten do met := met.alter s.form fun x => some (x.elim (1, s.origin) fun q => (q.1 + 1, q.2))
  let common := (met.toList.filter (1 < ·.2.1)).map fun q => (q.1, 2 ^ 16 * q.2.1 / (q.1.length + 1), q.2.2)
  let mut forms : Array ℕ := #[]
  let mut place : Std.HashMap (List ℕ) ℕ := {}
  for q in common.mergeSort fun a b => b.2.1 < a.2.1 ∨ b.2.1 = a.2.1 ∧ a.2.2 ≤ b.2.2 do
    place := place.insert q.1 (forms.size + 1)
    forms := forms.appendList (counted q.1)
  let shared := List.map fun s : Step => { s with shared := place.getD s.form 0 }
  let texts := parts.map (text <| shared ·)
  let starts := (places texts).toArray
  let stages := stages.map <| List.map fun t : Task =>
    let parts := t.parts.map fun p => let k := number[text p.2.2]!; (k, starts[k]!, shared p.2.2)
    let t := { t with parts }
    let most (f : Step → ℕ) := t.steps.foldl (fun n s => max n (f s)) 0
    { t with slotsRoom := most (·.slots.length), formRoom := most fun s => if s.shared = 0 then s.form.length else 0 }
  let (heads, number) := distinct id (stages.flatten.map Task.text)
  let (first, starts) := (texts.length, (places (texts ++ heads)).toArray)
  return ⟨d.inputs, count - d.inputs, outs, forms, texts ++ heads, stages.map <| List.map fun t : Task => let k := first + number[t.text]!; { t with number := k, call := t.call.set 0 starts[k]! }⟩
end Encode

/-- Runs m. An error names the last mark. -/
def draft {α : Type} (inputs : ℕ) (m : M α) : Except String (Draft × α) := match m { inputs } with
  | .ok a d _ => .ok (d, a)
  | .error e d _ => .error (d.marks.back?.elim e fun q => s!"{e} (after the mark {q.2})")

/-- The bytes that machine.rs runs to get these registers of the draft. -/
def encode (inputs : ℕ) (d : Draft) (outputs : List Reg) : Except String ByteArray :=
  let l := Encode.listing d outputs
  if ¬(d.inputs = inputs ∧ l.inputs = inputs ∧ Encode.ordered d) then .error "encode: an instruction reads a later register"
  else if ¬(l.follows d outputs ∧ l.told) then .error "encode: the listing isn't the draft's"
  else match l.steps.find? (·.form.any (18446744073709551616 ≤ ·)) with
    | some s => .error s!"encode: a word of instruction {s.instr.code} of {repr s.instr.group} has over 64 bits"
    | none => .ok (l.numbers.flatMap Encode.digits).toByteArray

/-- Runs m, which names the outputs. It drops the instructions that they don't depend on, and encodes the rest for machine.rs. -/
def compile {α : Type} (inputs : ℕ) (m : M (List Reg × α)) : Except String (ByteArray × α) := do
  let (d, outputs, a) ← draft inputs m
  pure (← encode inputs d outputs, a)

/-- For counts: the instructions that encode keeps, renumbered, with the marks at their new places. -/
def pruned (d : Draft) (outputs : List Reg) : Prog × Array (ℕ × String) := Id.run do
  let last := Encode.lastUses d outputs
  let mut new := Array.range (last.size + 1)
  let mut code : Array Instr := #[]
  for k in [0:d.code.size + 1] do
    new := new.set! (d.inputs + k) (d.inputs + code.size)
    if last.getD (d.inputs + k) 0 ≠ 0 then code := code.push { d.code[k]! with args := d.code[k]!.args.map (new.getD · 0) }
  return (⟨d.inputs, code, outputs.map (new.getD · 0)⟩, d.marks.map fun q => (new[d.inputs + q.1]! - d.inputs, q.2))
end FV.Low
