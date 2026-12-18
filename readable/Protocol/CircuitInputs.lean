-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The order of the random strings in a toss, and the circuit's inputs (spec/MACHINE.md, section 17). -/
import Protocol.Program
import Protocol.Matrix
namespace Readable
open KL List

/-- The arrays and coins that these terms read, through the definitions of all arrays but the given ones. -/
def reachable (steps : Array Step) (given : Std.HashSet ℕ) (arrays : List ℕ) (coins : List Name) :
    Std.HashSet ℕ × Std.HashSet Name :=
  steps.foldr (init := (.ofList arrays, .ofList coins)) fun step (arrays, coins) => match step with
    | .define id _ body =>
      if id ∈ arrays ∧ id ∉ given then (arrays.insertMany (ids body), coins.insertMany (names body)) else (arrays, coins)
    | .ghost id g => if id ∈ arrays ∧ id ∉ given then (arrays.insertMany g.ids, coins) else (arrays, coins)
    | _ => (arrays, coins)

/-- The runs in their final order, by their numbers so far: the step's own; the lines of coins that the verifier itself reads;
the other lines, the longest first; the rest. -/
def Toss.order (t : Toss) (read : ℕ → Bool) : List ℕ :=
  let runs := t.runs.toList.zipIdx
  let runsOf (use : Use) := runs.filter (·.1.2 = use)
  let lines := (runs.filterMap fun q => if q.1.2 matches .coins _ then some q.1.2 else none).eraseDups.map runsOf
  let (common, others) := lines.partition (·.any (read ·.2))
  let length (line : List ((ℕ × Use) × ℕ)) := (line.map (·.1.1)).sum
  let rest := runs.filterMap fun q => match q.1.2 with | .strings rank => some (rank, q.2) | _ => none
  (runsOf .own ++ common.flatten ++ (others.mergeSort (length · ≥ length ·)).flatten).map (·.2) ++
    (rest.mergeSort (·.1 ≤ ·.1)).map (·.2)
/-- Each toss has a run that is read as elements of the field. -/
def Toss.padded (t : Toss) : Toss := if t.runs.all (·.2 matches .strings _) then { t with runs := t.runs.push (1, .own) } else t
def placeIn (order : List ℕ) (run : ℕ) : ℕ := if run < order.length then order.idxOf run else run
def Toss.arranged (t : Toss) (order : List ℕ) : Toss :=
  let made := t.made.toList.map fun (id, run, how) => (id, placeIn order run, how)
  { t with runs := (order.map (t.runs[·]!)).toArray
           made := (made.mergeSort (·.2.1 ≤ ·.2.1)).toArray }
def renamed (f : Name → Name) (body : List KL.Term) : List KL.Term := body.map fun t => { t with fs := t.fs.map fun (h, args) =>
  (match h with | .vec k => .vec (f k) | .pow k e => .pow (f k) e | .bit k b => .bit (f k) b | h => h, args) }
def Step.renamed (f : Name → Name) : Step → Step | define id vs body => define id vs (Readable.renamed f body) | x => x
/-- The same program with the runs of each toss in these orders. -/
def Program.arranged (P : Program) (orders : Array (List ℕ)) : Program :=
  let places := orders.map fun order => (range order.length).toArray.map (placeIn order)
  let f (k : Name) : Name := (k.1, (places.getD k.1 #[]).getD k.2 k.2)
  { P with steps := P.steps.map (·.renamed f), checks := P.checks.map fun c => { c with terms := renamed f c.terms }
           tosses := P.tosses.zipWith (·.arranged) orders.toList, index := P.index.map fun q => (q.1, q.2.map (·.renamed f)) }

/-- A piece of the inputs: the highest indices, and a number times perhaps an array. -/
abbrev Piece := List ℕ × ℤ × Option Head
/-- What toss number r adds to the inputs: the inverse of its first coin, and its elements.
Points stand for the coins that make them. -/
def Toss.inputs (t : Toss) (r : ℕ) (order : List ℕ) : List Piece :=
  ([], 1, some (.pow (r, order.head!) (prime - 2))) :: (order.filter (!t.runs[·]!.2 matches .strings _)).map fun k =>
    ([t.runs[k]!.1 - 1], 1, some ((t.made.find? (·.2 = (k, .points))).elim (.vec (r, k)) (.leaf ·.1)))
/-- From step i and toss r on, in their order: the elements of the prime field sent, coins and fed arrays. -/
def pieces (drawn : ℕ → List Piece) : List Step → (i r : ℕ) → (fed : List (ℕ × Leaf)) → List Piece
  | [], _, _, _ => []
  | step :: steps, i, r, fed => let array (id : ℕ) (shape : List ℕ) : Piece := (shape, 1, some (.leaf id))
    (match step with | .send id shape => if id < 2 ^ 32 then [array id shape] else [] | .draw => drawn r | _ => []) ++
    (fed.takeWhile (·.1 ≤ i)).map (fun q => array q.2.id (tops q.2.shape)) ++
    pieces drawn steps (i + 1) (if step matches .draw then r + 1 else r) (fed.dropWhile (·.1 ≤ i))
/-- The inputs begin with 0 and these constants. -/
def firstInputs : List Piece :=
  map (α := ℤ) ([], ·, none) ((range' 1 255).map (↑) ++ (range 16).map (256 ^ ·) ++ (range 16).map (-256 ^ ·))
/-- Entry j of the pieces laid end to end. -/
def inputTerms (xs : List Piece) (j : Var) : List KL.Term := xs.zipWith (fun (shape, c, x) (first : ℕ) =>
  let vs := shape.mapIdx fun i n => ⟨n, i + 1⟩
  ⟨c, vs, (.tie 0, [var j, first + radix vs]) :: x.toList.map (·, vs.map var)⟩) (starts (xs.map (volume ·.1)) 1)

namespace Transcript
variable (s : Transcript)
/-- The arrays that the circuit is fed. -/
def inputArrays : Array (ℕ × Leaf) :=
  let byCircuit := (reachable s.steps (.ofArray (s.fed.map (·.2.2))) (s.delegated.toList.map (·.2.outputs)) []).1
  (s.fed.filter (·.2.2 ∈ byCircuit)).map fun q => (q.1, q.2.1)
def orders (fed : Array (ℕ × Leaf)) : Array (List ℕ) :=
  let checked := s.checks.toList.flatMap (·.terms)
  let byVerifier := (reachable s.steps {} (ids checked ++ fed.toList.map (·.2.id)) (KL.names checked)).2
  let before := (s.steps.take (s.delegated.elim 0 (·.1))).countP (· matches .draw)
  s.tosses.mapIdx fun r t => t.padded.order fun k => before ≤ r ∨ (r, k) ∈ byVerifier
/-- The steps with the definition of the inputs at the delegation point. -/
def program (fed : Array (ℕ × Leaf)) (orders : Array (List ℕ)) : Program :=
  let (early, late) := s.steps.toList.splitAt (s.delegated.elim 0 (·.1))
  let drawn r := s.tosses[r]!.padded.inputs r orders[r]!
  let inputs := s.delegated.toList.map fun (_, x) => let j : Var := ⟨x.cards * x.fed - 1, 0⟩
    Step.define x.inputs[0]! [j] (inputTerms (firstInputs ++ pieces drawn early 1 0 fed.toList) j)
  { s with steps := early ++ inputs ++ late, tosses := s.tosses.toList.map (·.padded), checks := s.checks.toList
           data := s.data.toList, drawn := s.drawn.toList, circuit := s.delegated.map (·.2)
           index := if s.indexSteps.isEmpty then none else some (s.positions, s.indexSteps.toList) }
end Transcript
/-- The program that a run of the text leaves. It only defines the inputs, and pads and permutes the runs within each toss. -/
def finish : P Program := do
  let s ← get
  require (s.cards = 8 ∧ 20 ≤ s.queryWork ∧ s.queryWork ≤ 28 ∧ s.delegates = (s.positions != 0) ∧ s.counts.numbers ≤ 2 ^ 22)
    "parameters"
  let fed := s.inputArrays; let orders := s.orders fed
  pure ((s.program fed orders).arranged orders)
end Readable
