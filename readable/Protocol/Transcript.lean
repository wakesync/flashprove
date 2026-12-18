-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The verifier's steps, and its running claim (spec/PROTOCOL.md, section 3). -/
import Protocol.ForProofs.Records
namespace Readable
open KL

/-- What a run writes down. For the fastest no size or choice depends on it up to finish, and no require but the index's. -/
structure Written where
  steps : Array Step := #[]
  tosses : Array Toss := #[]
  /-- Names are for the reader of an expansion. -/
  names : Array (ℕ × String) := #[]
  data : Array (ℕ × List ℕ × Main.Given) := #[]
  defined : Std.HashMap (ℕ × List Var × List KL.Term) ℕ := {}
  /-- The public terms of the running claim. -/
  known : Array Ex := #[]
  checks : Array Claim := #[]
  /-- What hides each message and oracle, for proofs and for the tests on advice and words. No page writes notes. -/
  (covers : Array (ℕ × Covered) := #[]) (notes : Array (List ℕ) := #[])
  /-- Arrays that the verifier computes itself and may feed to the circuit, each after so many steps and in place of an array. -/
  fed : Array (ℕ × Leaf × ℕ) := #[]
  /-- The delegation point: the steps before it, and the circuit. -/
  delegated : Option (ℕ × Circuit) := none
  /-- Arrays made of the fixed random string, their kinds, and the definitions of the index's rows (Protocol/Planes). -/
  (drawn : Array (ℕ × ℕ × Made) := #[]) (kinds : Run.Kinds := []) (indexSteps : Array Step := #[])
  /-- Whether masks are read (unmasked). -/
  classed : Bool := false
  /-- The prime of a late claim, and the definitions of advised arrays. -/
  (modulus : Option Leaf := none) (advised : Array (Option Arr) := #[])
/-- Steps that only write. They can't fail. -/
def W (α : Type) := Written → α × Written
instance : Monad W where
  pure a s := (a, s)
  bind x f s := let r := x s; f r.1 r.2
instance : MonadStateOf Written W := ⟨fun s => (s, s), fun s _ => ((), s), id⟩
instance {α : Type} [Inhabited α] : Inhabited (W α) := ⟨pure default⟩
structure Transcript extends Parameters, Written where
  classed := share != 0
  /-- The author's choices, in lists by name. -/
  choices : Assoc String (List (List ℕ))
  /-- The bits of the last toss, if later steps may share it; whether the prover has sent, or opened columns, since. -/
  (unread : Option ℕ := none) (answered : Bool := true) (opened : Bool := false)
  /-- The line that the small vectors of coins of the last toss share, and its number of runs. -/
  (sharedLine : Option ℕ := none) (runs : ℕ := 0)
  /-- **The running claim** says that the public terms, these terms on secrets (by secret and power) and the terms in higher
  states (Protocol/Overview) add up to 0. -/
  terms : Terms := {}
  /-- By secret, a bound on the last index that terms on its squares read. -/
  reached : Assoc ℕ ℕ := {}
  /-- Whether this claim is a late one. -/
  (late : Option Late := none)
  /-- For proofs: lists that passed requireRising. -/
  tested : List {all // rising all} := []
  /-- Whether the delegation point is passed; the positions of the index's code, once it is defined. -/
  (handed : Bool := false) (positions : ℕ := 0)
  (count : ℕ := 0) (foretold : Assoc (List ℕ) (List ℕ) := {})
  /-- Secrets that are still to be committed. -/
  pending : List ℕ := []
  /-- The last toss's work, strings and risk. -/
  (bits : ℕ := 0) (drawnHere : ℕ := 0) (riskHere : ℕ := 0) (counts : Counts := {})
  (record : Record := {}) (revealed : List ℕ := [])
  (indexOpened : Bool := false) (picked : List ℕ := []) (laid : List (List ℕ × Main.Given) := [])
abbrev P := EStateM String Transcript
instance : MonadLift W P := ⟨fun x s => let r := x s.toWritten; .ok r.1 { s with toWritten := r.2 }⟩

def cards : P ℕ := return (← get).cards
def parameters : P Parameters := return (← get).toParameters
/-- The author's next choice under this name. -/
def choice (name : String) : P (List ℕ) := do
  let some (x :: rest) := (← get).choices[name]? | throw s!"no choice of {name}"
  modify fun s => { s with choices := s.choices.insert name rest }; pure x
def choicesOf (name : String) : P (List (List ℕ)) := return (← get).choices.getD name []
def setChoices (name : String) (x : List (List ℕ)) : P Unit := modify fun s => { s with choices := s.choices.insert name x }
/-- All that are still to come. -/
def choicesAhead (name : String) : P (List ℕ) := return ((← get).choices.getD name []).flatten
def require (b : Bool) (why : String) : P Unit := if b then pure () else throw why
def hasAdvice : P Bool := return (← get).advice && (← get).late.isNone
/-- Of a move: 64 n + i + 1 names operand i of summand n. With 0, the public terms are gathered afterwards. -/
def advisedOperands : P (List ℕ) := do if ← hasAdvice then choice "advised" else pure []
def inClass : P Bool := return (← get).share != 0
/-- Steps that only the programs of a class have (Protocol/Hiding). -/
def classOnly {α : Type} (x : P α) : P α := do if ← inClass then x else throw "no class"
/-- Runs x with one more state, in which terms of the running claim may rest, but none at the end. -/
def runToEnd {σ α : Type} {m} [Monad m] [MonadLiftT P m] (x : StateT σ m α) (start : σ) (empty : σ → Bool) : m α := do
  let (y, s) ← x.run start; require (empty s) "terms are left"; pure y
/-- So many bits spell only numbers far under the prime. -/
def underPrime (bits : ℕ) : P Unit := require (bits ≤ 120) "too many bits"
def fresh : P ℕ := do
  require ((← get).count < 2 ^ 40) "too many names"
  modifyGet fun s => (s.count, { s with count := s.count + 1 })
/-- Entry constraints can't cancel (Protocol/ForProofs/Signs). Each list is tested once. -/
def requireRising (all : List FormPairs) : P Unit := fun s => if s.tested.any (·.1 == all) then .ok () s
  else if h : rising all then .ok () { s with tested := ⟨all, h⟩ :: s.tested } else .error "constraints may cancel" s
/-- Numbers under 2 ^ 25 are fixed by the compiler. Entries of narrow arrays have 8 bytes, which numbers from 2 ^ 32 on say. -/
def newLeaf (name : String) (shape : List ℕ) (narrow := false) : P Leaf := do
  modifyGet fun s => let id := 2 ^ 25 + s.counts.numbers % 2 ^ 31 + if narrow then 2 ^ 32 else 0
    (⟨id, shape⟩, { s with names := s.names.push (id, name), counts.numbers := s.counts.numbers + 1 })
/-- What the verifier computes has numbers from 2 ^ 44 on. -/
def computed (name : String) (shape : List ℕ) : W Leaf :=
  modifyGet fun s => let id := 2 ^ 44 + 16 * s.names.size; (⟨id, shape⟩, { s with names := s.names.push (id, name) })
def emit (x : Step) : W Unit := modify fun s => { s with steps := s.steps.push x }
/-- A step that is hashed. -/
def say (x : Step) (work := 0) : P Unit := modify fun s =>
  { s with steps := s.steps.push x, counts := s.counts.after work x, record := s.record.after x }
def tops (shape : List ℕ) : List ℕ := shape.map (· - 1)
/-- The points of the Reed-Solomon codes. -/
def domain : Leaf := ⟨0, [2 ^ 32]⟩

/-! ## Messages -/
/-- The prover has spoken, so coins need a new toss. -/
def spoken : P Unit := modify fun s => { s with unread := none, answered := true }
def covered (x : Leaf) (by' : Covered) : P Unit := modify fun s =>
  { s with covers := s.covers.push (x.id, by'), record := s.record.cover x.id by' }
def send (name : String) (shape : List ℕ) (narrow := false) (cover := Cover.masked) : P Leaf := do
  require (0 ∉ shape) "an empty message"
  let pairs := (← get).late.any (·.third)
  let x ← newLeaf name shape (narrow || pairs); say (.send x.id (tops (shape ++ if pairs then [2] else [])))
  covered x (cover.modulo ((← get).late.map (·.q))).record; spoken; pure x
/-- Leaves are hashed by the compiler's rule 0 (with salts), 1 (without) or 16 (of a binary root). -/
def commit (name : String) (n rows : ℕ) (veil : Veil) (narrow := false) : P Codeword := do
  require (0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows) "oracle"
  let f ← newLeaf name [n, rows] narrow
  say (.commit f.id n rows (if (← get).salted then 0 else if narrow ∧ veil.skip = 0 then 16 else 1))
  covered f (.oracle veil); spoken; pure { id := f.id, n, rows }
/-- The columns of an oracle at the places that the rows of a one-hot array mark. -/
def query (oracle : Codeword) (positions : Positions) : P Leaf := do
  let ⟨_, n, rows, index⟩ := oracle; let t := positions.shape.headD 0; let s ← get
  require (positions.shape = [t, n] ∧ 0 < t ∧ 0 < n ∧ 0 < rows ∧ positions.among = (n, t) ∧
    (index → !s.indexOpened ∧ !s.answered ∧ positions.cell = none)) "positions"
  let x ← newLeaf "columns" [t, rows]
  say (.query x.id oracle.id positions.id (t - 1) (n - 1) (rows - 1))
  modify fun s => { s with opened := true, indexOpened := s.indexOpened || index }; pure x
def sendSealed (name : String) (shape : List ℕ) (cover : Cover) : P Sealed := .mk <$> send name shape false cover
def querySealed (oracle : Codeword) (positions : Positions) : P Sealed := .mk <$> query oracle positions
/-- For the last checks: no message follows. -/
def Sealed.reveal (x : Sealed) : P Leaf := do
  require (x.leaf.shape ≠ []) "sealed"; modifyGet fun s => (x.leaf, { s with revealed := x.leaf.id :: s.revealed })

/-! ## Notes for proofs -/
/-- Things with the same tag are the same. -/
structure Tag where
  number : Option ℕ := none
deriving DecidableEq, Inhabited
def newTag : P Tag := return ⟨some (← fresh)⟩
/-- Notes numbers that no message or coin changes, so that proofs may name them beforehand. -/
def foretell (key x : List ℕ) : P Unit := do
  require (!(← get).foretold.contains key) "noted twice"; modify fun s => { s with foretold := s.foretold.insert key x }
/-- The honest prover acts here on these values (Prover/, under this name). The verifier does nothing. -/
def hint {α : Type} (_name : String) (_values : α) : P Unit := pure ()
/-- An array that only proofs name. The verifier skips this step (Program.run). -/
structure Picked where id : ℕ
deriving Inhabited
def hide (id : ℕ) (shape : List ℕ) : P Picked := do
  let s ← get; require (s.answered ∧ 13 ≤ id ∧ id ≠ 14 ∧ id < 2 ^ 23 ∧ id ∉ s.picked) "hidden"
  emit (.ghost id (.such 0 (tops shape) [])); modify fun s => { s with picked := id :: s.picked }; pure ⟨id⟩
def vouch (numbers : List (List (List ℕ))) (read : List (List Leaf)) (said : List Leaf) : P Unit := do
  if (← get).advice then throw "advice" else
  modify fun s => { s with record.vouched := ⟨numbers, read, said⟩ :: s.record.vouched }
def note (numbers : List ℕ) : W Unit := modify fun s => { s with notes := s.notes.push numbers }

/-! ## Coins -/
/-- A new toss, behind so many bits of proof of work. -/
def toss (bits : ℕ) : P Unit := do
  require (bits ≤ 32) "work"
  say .draw bits
  modify fun s => { s with tosses := s.tosses.push { work := bits }, bits, drawnHere := 0, riskHere := 0
                           unread := none, answered := false, opened := false, sharedLine := none, runs := 0 }
/-- The same, and later steps may share it. -/
def newWork (bits : ℕ) : P Unit := do toss bits; modify fun s => { s with unread := some bits }
/-- At least so many bits. The last toss serves on if nothing was sent since and it has enough work. Columns don't change the
chain, so it may also serve past openings, but coins over the prime take a new one. -/
def work (bits : ℕ) (pastOpenings := true) : P Unit := do
  let s ← get
  unless s.unread.any (bits ≤ ·) && (pastOpenings || !s.opened) do newWork bits
/-- A polynomial of degree d that isn't 0 vanishes at fresh coins with at most this chance. -/
def degreeRisk (d : ℕ) : ℚ≥0 := slack * d / prime
/-- n strings of the last toss, since which nothing was sent. Its risks add up to under 2 ^ -128 after its work. -/
def newRun (n : ℕ) (use : Use) (risk := degreeRisk 1) : P Coin := do
  modify fun s => { s with drawnHere := s.drawnHere + n, riskHere := s.riskHere + inUnits risk
                           counts := s.counts.run s.bits n risk }
  let s ← get
  require (0 < n ∧ s.drawnHere < 2 ^ 60 ∧ !s.answered ∧ s.riskHere + 2 ^ 40 ≤ 2 ^ (72 + s.bits))
    "no fresh strings, or too little work"
  modifyGet fun s => let t := s.tosses.size - 1
    (⟨(t, s.tosses[t]!.runs.size), n⟩, { s with runs := s.runs + 1, tosses := s.tosses.modify t fun x =>
      { x with runs := x.runs.push (n, use), risks := x.risks.push risk } })
/-- An array that is made of these strings (KL.Made). -/
def made (name : String) (k : Coin) (how : Made) : P Leaf := do
  require (0 < k.size ∧ how.fits k.size ∧ !how matches .matrix .. ∧ (how.two matches .far _ → how.two = .far 3)) "strings"
  let x ← newLeaf name (how.shape.map (· + 1))
  modify fun s => { s with tosses := s.tosses.modify k.name.1 fun t => { t with made := t.made.push (x.id, k.name.2, how) }
                           record := s.record.make (x.id, how) }
  pure x
def drawPositions (k : Coin) (n t : ℕ) (cell : Option ℕ := none) :
    P Positions := return ⟨← made "positions" k (placing n t cell), (n, t), cell⟩
structure CopyRows
/-- The rows of a copy are fixed, and then two points are drawn. -/
def copyPoints (shape : List ℕ) (risk := degreeRisk 1) : P (CopyRows × TiedLeaf) := do
  require (!(← get).handed) "copy"
  discard (hide 13 shape)
  newWork (← parameters).work
  pure ({}, ⟨← made "points of the copy" (← newRun 2 (.coins (← fresh)) risk) .points⟩)
/-- So many unused random strings of the last toss. A late claim reads them as numbers of 125 bits, at 8 times the risk,
or as elements of G, at twice the risk. -/
def strings (n : ℕ) (use := Use.own) (risk := degreeRisk 1) : P Coin := do
  let some x := (← get).late | newRun n use risk
  let (times, how, view) := if x.third then (2, Made.third n, 2) else (8, .late n, 0)
  let k ← newRun n (if let .coins line := use then .strings line else use) (times * risk)
  pure ⟨(k.name.1, 8 * (← made "late coins" k how).id + view), n⟩
/-- Fresh coins over the prime, drawn after all that was sent or opened. apart only changes their place in the toss. -/
def coins (n := 1) (apart := false) (risk := degreeRisk 1) : P Coin := do
  -- The author may end a toss that has many runs.
  if ((← get).choices.getD "pause" []).head? = some [(← get).runs] then discard (choice "pause"); newWork (← get).work
  work (← get).work (pastOpenings := false)
  if apart then return ← strings n (.coins (← fresh)) risk
  let line ← (← get).sharedLine.getDM fresh
  modify fun s => { s with sharedLine := line }; strings n (.coins line) risk
def coinArray (shape : List ℕ) (apart := false) : P Arr := return (← coins shape.prod apart).shaped shape
/-- Each card has its own; the card is the first index. -/
def coinsByCard (shape : List ℕ) : P Arr := do coinArray ((← cards) :: shape) (apart := true)
/-- A point with n coordinates. -/
def point (n : ℕ) (apart := false) (risk := degreeRisk 1) : P (List Coin) := do
  unless apart do return ← (List.range n).mapM fun _ => coins (risk := risk)
  work (← get).work (pastOpenings := false)
  let line ← fresh; (List.range n).mapM fun _ => strings 1 (.coins line) risk
/-- Runs whose risk is joint. -/
def runs (n : ℕ) (more : List ℕ) (use : Use) (risk : ℚ≥0) : P (List Coin) :=
  ((n, risk) :: more.map (·, 0)).mapM fun q => strings q.1 use q.2
/-- Strings of the last toss that aren't read as coins over the prime. -/
def rawStrings (n : ℕ) (risk := degreeRisk 1) : P Coin := do strings n (.strings (← fresh)) risk

/-! ## What the verifier computes -/
def Arr.body (a : Arr) : List Var × List KL.Term :=
  let vs := a.shape.mapIdx fun i n => (⟨n - 1, i⟩ : Var)
  (vs, (a.entry (vs.map fun v => if v.top = 0 then 0 else var v)).run' vs.length)
def advise (definition : Option Arr) : W ℕ :=
  modifyGet fun s => (2 ^ 41 + 8 * s.advised.size, { s with advised := s.advised.push definition })
/-- Only a verifier without a circuit follows the definition. -/
def adviseOr (lazy : Bool) (definition : W Leaf) : W ℕ := do
  if lazy ∧ (← get).advised.size < 2 ^ 32 then advise none else return (← definition).id
def newAdvised (shape : List ℕ) (definition : W Leaf) : P Leaf := return ⟨← adviseOr (← parameters).lazy definition, shape⟩
/-- The terms with advised arrays, or the others. -/
def Arr.only (a : Arr) (advised : Bool) : Arr :=
  ⟨a.shape, Ex.ofTerms (a.body.2.filter fun t => (advisedIn [t]).isEmpty != advised) a.body.1⟩
/-- The array that has this definition already. Those of the index aren't looked up, but a class's masks are. -/
def Written.old (s : Written) (key : ℕ × List Var × List KL.Term) : Option ℕ :=
  if s.tosses.isEmpty ∧ s.indexSteps.isEmpty then none else s.defined[key]?
/-- Defines an array, unless it is there. field is 0 over the prime, 1 over the binary field, 2 in G, 3 for exp (Chain/Third),
else the late prime's array. -/
def remember (field : ℕ) (name : String) (a : Arr) (step : ℕ → List Var → List KL.Term → Step) : W ℕ := do
  let (vs, ts) := a.body; let ts := unmasked (← get).classed ts
  if let some id := (← get).old (field, vs, ts) then return id
  if field = 0 ∧ advisedIn ts ≠ [] ∧ 0 ∉ a.shape ∧ (← get).advised.size < 2 ^ 32 then return ← advise a
  let x ← computed name a.shape
  emit (step x.id vs ts); modify fun s => { s with defined := s.defined.insert (field, vs, ts) x.id }; pure x.id
/-- A sum in G (field 2), T to the power of a sum modulo 2 ^ 127 - 1 (3), or a sum modulo the prime in that array. -/
def sumIn (field : ℕ) (vs : List Var) (ts : List KL.Term) : Ghost := match field with
  | 2 => .sumG vs (ts.map (·.reid (viewOf 2))) | 3 => .exp vs (ts.map (·.reid (viewOf 0)))
  | q => .residue q vs (ts.map asIntegers)
def define (name : String) (a : Arr) : W Leaf := (⟨·, a.shape⟩) <$> do
  let some q := (← get).modulus | remember 0 name a fun id vs ts => .define id vs (ts.map overPrime)
  remember q.id name a fun id vs ts => .ghost id (sumIn q.id vs ts)
/-- The part without advice is defined by itself. -/
def defineApart (name : String) (a : Arr) : W Arr := do
  if (← get).advised.isEmpty ∨ advisedIn a.body.2 = [] then return ← define name a
  let known ← define name (a.only false); let rest ← define name (a.only true); pure ⟨a.shape, fun is => known is + rest is⟩
/-- The verifier computes this array itself. If the circuit reads it, or the array that it lays out anew, it is an input,
at this place among the messages. -/
def feed (x : Leaf) (source := x) : W Leaf := modifyGet fun s =>
  (x, { s with fed := if s.delegated.isSome then s.fed else s.fed.push (s.steps.size, x, source.id) })
/-- The 64 bits (first index) of each word. -/
def bitsOf (name : String) (a : Leaf) : W Leaf := do
  let x ← computed name (64 :: a.shape); emit (.ghost x.id (.bits a.id (tops a.shape))); pure x
/-- Links list nothing, and only batches have a layout. -/
def Parameters.lists (p : Parameters) (x : Main.Given) : Bool :=
  p.delegates && match x with | .first _ | .depth _ => !p.salted | .digit _ _ width => width < 8 | _ => true
/-- A link runs beside the arrays of its commit proof, so its numbers differ. -/
def listedNumber (delegates : Bool) (k : ℕ) : ℕ := 2 ^ 44 + 16 * (2 * k + if delegates then 0 else 1) + 8
def isLayout (x : Main.Given) : Bool := x matches .first _ | .depth _
def listNew (delegates : Bool) (name : String) (shape : List ℕ) (x : Main.Given) : W ℕ :=
  modifyGet fun s => let id := listedNumber delegates s.data.size
    (id, { s with data := s.data.push (id, shape, x), names := s.names.push (id, name) })
def listData (delegates : Bool) (name : String) (shape : List ℕ) (x : Main.Given) : W ℕ := do
  if let some a := (← get).data.find? (·.2 == (shape, x)) then pure a.1 else listNew delegates name shape x
/-- A public array that the key lists. -/
def given (name : String) (shape : List ℕ) (x : Main.Given) : P Leaf := do
  let p ← parameters; require (p.lists x ∧ !isLayout x) "listed"; return ⟨← listData p.delegates name shape x, shape⟩
/-- Where requests begin in the batch's layout. How far back that is, is listed as well. -/
def givenLayout (shape : List ℕ) (least : Array ℕ) : P Leaf := do
  let p ← parameters; require (p.lists (.first least)) "layout"
  modify fun s => { s with laid := s.laid ++ [(shape, .first least)] ++ [(shape, .depth least)] }
  let id ← listNew p.delegates "first" shape (.first least)
  discard (listNew p.delegates "depth" shape (.depth least) : P ℕ); pure ⟨id, shape⟩
def constants (xs : List ℤ) : W Leaf := define "constants" (arr i < xs.length; total (xs.mapIdx fun j x => x * same i j))
def eqArray (r : List Coin) (n : ℕ) : W Arr := if n = 1 then pure (arr _i < 1; 1) else do
  pure (← define "eq" (arr i < n; eqAt r i))
/-- n weights for a constraint that has another fresh coin as a factor: coins, or eq(r, .) if they are many. Returns r too. -/
def eqCoins (n : ℕ) (least := 64) : P (Arr × List Coin) := if n ≤ least then return (← coinArray [n], []) else do
  let r ← point (log2 n); pure (← eqArray r n, r)
/-- The verifier rejects unless every entry is 0. -/
def check (a : Arr) : W Unit :=
  modify fun s => { s with checks := s.checks.push ⟨[], (unmasked s.classed a.body.2).map overPrime⟩ }
/-- A check that each reader makes with its own arrays. -/
def checkOwn (a : (Own → Leaf) → Arr) : P Unit := do
  let n := (← get).owns + 1; require (1 < n) "no readers"; check (a fun x => { x with number := x.number % n }.leaf)

/-! ## The running claim -/
/-- A virtual secret, which other secrets define. -/
def newSecret (shape : List ℕ) : P Secret := return { key := 2 * (← fresh) + 1, shape }
/-- A secret that is still to be committed. It takes no term until fix. -/
def newPending (shape : List ℕ) : P Secret := do
  require (← get).late.isNone "a late claim commits nothing"
  let key := 2 * (← fresh); modify fun s => { s with pending := key :: s.pending }; pure { key, shape }
def fix (x : Secret) : P Unit := do
  require (x.key ∈ (← get).pending) "committed twice"; modify fun s => { s with pending := s.pending.filter (· ≠ x.key) }
def fixed (x : Secret) : P Unit := do
  let s ← get; require (x.key ∉ s.pending ∧ x.key < 2 * s.count) "not yet committed"
def addKnown (e : Ex) : W Unit := modify fun s => { s with known := s.known.push e }
/-- Adds w(x), where w is linear. With power 2, w reads the squares of entries, all ahead of the entry upTo of the whole. -/
def claim (x : Secret) (w : (List Ix → Ex) → Ex) (power := 1) (upTo := x.stop) : P Unit := fixed x *> modify fun s =>
  { s with terms := s.terms.alter (x.key, power) fun l => some ((l.getD #[]).push fun whole => w (x.entry whole))
           reached := if power = 2 then s.reached.insert x.key (max upTo (s.reached.getD x.key 0)) else s.reached }
def noTermsLeft : P Unit := do require (← get).terms.isEmpty "terms are left"
def hasTerms (x : Secret) (power := 1) : P Bool := return (← get).terms.contains (x.key, power)
def reach (x : Secret) : P ℕ := return (← get).reached.getD x.key 0
/-- Takes all terms on a whole secret off the claim. The caller owes their sum, the inner product of secret and result. -/
def weightsOn (x : Secret) (shape := x.shape) (power := 1) : P Arr := modifyGet fun s =>
  let ws := (s.terms.getD (x.key, power) #[]).toList
  (⟨shape, fun at' => total (ws.map (· (sameAll at')))⟩, { s with terms := s.terms.erase (x.key, power) })
/-- The public terms as one number. -/
def absorb : P Leaf := do
  let x ← define "public" (arr ; total (← get).known.toList)
  modify fun s => { s with known := #[x []] }; pure x
def takeTermsOf (p : KL.Term → Bool) : W (List KL.Term) := modifyGet fun s =>
  let (these, others) := (total s.known.toList 0).1.partition p; (these, { s with known := #[.ofTerms others [] []] })
/-- The same, but terms on advised arrays wait. -/
def absorbAside : W Unit := do
  let waiting ← takeTermsOf (advisedIn [·] ≠ []); let x ← define "public" (arr ; total (← get).known.toList)
  modify fun s => { s with known := #[x [], .ofTerms waiting [] []] }
def absorbKnown : P Unit := do if ← hasAdvice then absorbAside else discard absorb
/-- Takes the terms on an advised array off the claim, like weightsOn. -/
def adviceWeights (name : String) (x : Leaf) : W Leaf := do
  define name (weightsAmong (← takeTermsOf (·.fs.countP (·.1 = .leaf x.id) = 1)) x.id x.shape)
/-- Of a late claim, the factors since each of its sum-checks. -/
def lateFactors : P (Option (List Leaf)) := return (← get).late.map (·.older.map (·.1))
def inverse (x : Ex) (size : ℕ) : P Ex := return (← define "inverse" (arr ; (← define "coins" (arr ; x)).power ↑(size - 2) [])) []
/-- A sum-check has multiplied all other terms by its coins. In a field the claim is divided by them: returns the inverse. -/
def divideBy (coins : Ex) : P Ex := do
  let some x := (← get).late | inverse coins prime
  if x.third then return ← inverse coins (2 ^ 127)
  let scale ← define "scale" (arr ; coins)
  let older ← x.older.mapM fun (since, terms) => return (← define "since" (arr ; scale [] * since []), terms)
  modify fun s => { s with late := some { x with older := older ++ [(scale, s.terms)] }, terms := {}
                           known := #[scale [] * total s.known.toList] }
  pure 1
end Readable
