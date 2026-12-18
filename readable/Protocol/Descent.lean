-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How the function's constraints come down to claims on tables and weights (spec/PROTOCOL.md, sections 3, 7 and 11).
Terms on secret tensors wait until a stage needs them. The author's script then says which step each takes, and when.
Begin at followLine. again, switched, confined, under and unmasked serve classes, and else change nothing. -/
import Protocol.Readers
import Protocol.Copies
import Protocol.Stage
import Protocol.Hiding.Tiles
import Protocol.Floats.Field
namespace Readable
open List

/-- A kept oracle, perhaps with its tensors' shapes; words that are read like weights; or tiles (Protocol/Hiding). -/
abbrev Registered := Kept × List Model.Shape ⊕ List Words ⊕ Tree
def Registered.tree : Registered → Option Tree | .inr (.inr T) => T | _ => none
def Registered.kept : Registered → Option Kept | .inl x => x.1 | .inr (.inl _) => none | .inr (.inr T) => T.kept
structure Descent where
  /-- Terms of the running claim on secret tensors, the newest first. -/
  waiting : List Term := []
  /-- Public terms that hold a constant of at least so many entries (Protocol/Large). -/
  (large : List Term := []) (least : ℕ := 0)
  /-- The vectors of this descent: coins, and weights at a sum-check's point; how many draws and moves made vectors. -/
  (vectors : Array Atom := #[]) (sources : ℕ := 0)
  /-- The constants of varying forms, which join behind root C. -/
  constants : List Ex := []
  copies : List Ruled := []
  /-- The row values that this script has made, with their tables and weights. -/
  shared : List (Grid × Term × Term × Secret) := []
  /-- Late claims on matrices (Protocol/Floats): how many axes are rows, and how many sum-checks went before. -/
  (matrices : List (Term × ℕ × ℕ) := []) (gains : List Atom := [])
  /-- If set, all that moves may read. -/
  reads : Option (List ℕ) := none
  commitments : Assoc ℕ Registered := {}
  /-- Ways to rewrite claims that hold from now on. -/
  ways : List Term → P (List Term) := pure
def Descent.empty (s : Descent) : Bool :=
  s.waiting.isEmpty ∧ s.large.isEmpty ∧ s.constants.isEmpty ∧ s.copies.isEmpty ∧ s.matrices.isEmpty
abbrev F := StateT Descent S
/-- Runs the upper states, up to the delegation. -/
def toDelegation {α : Type} (x : F α) (least spare : ℕ) : I α :=
  runToEnd (runToEnd (runToEnd (runToEnd x { least } (·.empty)) { spare } (·.empty)) {} (·.empty)) {} (·.empty)
def registerRows (commitment : ℕ) (x : Registered) : F Unit :=
  modify fun s => { s with commitments := s.commitments.insert commitment x }
def Tree.register (T : Tree) (commitment : ℕ) : F Unit := registerRows commitment (.inr (.inr T))
/-- Adds a x b x (the tensor of that number). 2 ^ 32 (unit + 1) + i numbers tensor i of bf16 numbers, in units of 2 ^ -unit. -/
def takeRows (x : Registered) (part : ℕ) (a b : Arr) (onLimb : Option Arr) : O Unit := do match x with
  | .inl (kept, shapes) =>
    if shapes.isEmpty then kept.claim part a b onLimb
    else if part < shapes.length ∨ onLimb.isSome then kept.take shapes part a b onLimb
    else kept.take shapes (part % 2 ^ 32) a b (some (← dense [4] (limbWorth (part / 2 ^ 32 - 1))))
  | .inr (.inr _) => throw "tiles"
  | .inr (.inl words) =>
    require (part < words.length ∧ a.shape[1]! = words[part]!.places ∧ b.size = words[part]!.width ∧ onLimb.isNone)
      "no such words"
    words[part]!.claim (← define "weights on rows" a) none (← define "weights on columns" b)
def claimRows (commitment part : ℕ) (a b : Arr) (onLimb : Option Arr) : F Unit := do
  let some x := (← get).commitments[commitment]? | throw "no such commitment"
  takeRows x part a b onLimb
def closeRows (commitment : ℕ) : F Unit := do
  let some kept := (← get).commitments[commitment]?.bind (·.kept) | throw "no such commitment"
  kept.close

def isLarge (least : ℕ) (fs : List Factor) : Bool := least > 0 && fs.any (·.1.bulk ≥ least)
/-- Whether the verifier can't evaluate these public factors yet. -/
def heldBack (least : ℕ) (fs : List Factor) : Bool := fs.any (·.1.hasLink) || isLarge least fs
def unevaluated (fs : List Factor) : F Bool := return heldBack (← get).least fs
/-- A term with a secret waits. A public one is known, or deferred in parts. -/
def addTerms (ts : List Term) : F Unit := do
  for t in (ts.flatMap (·.expanded)).map (·.unmasked.canonical) do
    let least := (← get).least
    if !t.isPublic then modify fun s => { s with waiting := t :: s.waiting }
    else for part in if ← unevaluated t.factors then unmade t least else [t] do
      if isLarge least part.factors then modify fun s => { s with large := s.large ++ [part] }
      else if ← unevaluated part.factors then deferTerm part
      else
        evaluable part.factors
        addKnown ((← if isLarge 8192 part.factors then part.again "again/constants" else pure part).value [])
/-- Takes the waiting terms at these places. -/
def takeTerms (places : List ℕ) : F (List Term) := do
  require (places.Nodup ∧ places.all (· < (← get).waiting.length)) "no such term"
  modifyGet fun s => (places.map (s.waiting[·]!), { s with waiting := (s.waiting.zipIdx.filter (·.2 ∉ places)).map (·.1) })
def newDraw : F ℕ := modifyGet fun s => (s.sources, { s with sources := s.sources + 1 })

/-- No single entry has a mask. -/
def Atom.plural (a : Atom) : Bool := a.sized.all fun v => v.size > 1 ∨ v.masks = []

/-! ## Batching in -/
/-- The ring's test of whole numbers. Two numbers cut a tensor's axes into runs, rows of a run and columns: how many are runs,
and how many are rows + 1. With 0 in its place, the first axes are cut into runs of 1024 rows.
With 64 more, the axis behind the rows counts runs too. -/
def batchInWholes (wholes : List (Atom × ℕ)) (cuts : List ℕ) : F Unit := do
  let c ← notLate cards
  require (cuts.length = 2 * wholes.length ∧ cuts ≠ [] ∧ wholes.all fun (a, _) => sizes (a.axes.take 1) = [c] ∧ a.plural) "cuts"
  let parts := wholes.mapIdx fun i (a, _) =>
    let (high, rest) := a.sized.tail.splitAt cuts[2 * i]!; let (low, rest) := rest.splitAt (cuts[2 * i + 1]! % 64 - 1)
    let (more, columns) := rest.splitAt (cuts[2 * i + 1]! / 64); (high ++ more, (low, columns), cuts[2 * i + 1]! == 0)
  hint "wholes" (wholes.zip parts)
  let (onCard, onRuns, onRow, onColumn) ← ringTest <| wholes.zipWith (ys := parts) fun (a, bits) (high, (low, columns), short) =>
    ⟨ceilDiv (volume high) (if short then 1024 else 1), if short then 1024 else volume low, volume columns, bits, a.reach⟩
  for ((a, _), (high, (low, columns), short), onRun) in wholes.zip (parts.zip onRuns) do
    let inRuns (row : Ix) := sum run < ceilDiv (volume high) 1024, i < 1024; same row (1024 * run + i) * onRun run * onRow [i]
    let weights ← [(a.axes.take 1, onCard.entry), (high, if short then inRuns else onRun),
      (low, fun i => if short then 1 else onRow [i]), (columns, (onColumn [·]))].mapM fun (axes, w) => vectorOn axes w
    addTerms [⟨1, (a :: weights).map fun x => (x, x.axes)⟩]
/-- A constraint, weighed by a new coin and a vector for each axis: a new one (0), or one that this descent has,
such as weights on lanes. No two of them share a coin. -/
def batchIn (rule : Tensor) (picks key : List ℕ) : F Unit := do
  let axes := rule.axes.filter (·.size > 1)
  require (picks.length = axes.length) "a constraint needs a vector on each axis"
  let vectors ← (axes.zip picks).mapM fun
    | (a, 0) => do
      let v := { ← knownOn [a] (← eqCoins a.size).1 with origin := (← newDraw, 0, 0) }
      modifyGet fun s => ((v, [a]), { s with vectors := s.vectors.push v })
    | (a, i + 1) => do let v := (← get).vectors[i]!; require (sizes v.axes = [a.size]) "no such vector"; pure (v, [a])
  let origins := vectors.map (·.1.origin); foretell key (origins.flatMap fun (draw, first, lanes) => [draw, first, lanes])
  require (origins.zipWith (fun (draw, first, _) a => (Dim.mk a.size first).rounds.map (draw, ·)) axes).flatten.Nodup
    "shared coins"
  let coin ← vectorOn [] (← coins 1).entry
  addTerms (rule.terms.map fun t => { t with factors := t.factors ++ (coin, []) :: vectors })
/-- Sends the tensor plus committed masks on these axes, the card first, and batches that in under coins on each axis.
The caller owes the tensor's term. -/
def tellUnder (a : Tensor) (axes : Axes) (masks : Secret) : P (Leaf × List Coin) := do
  require (within a.axes axes) "told"; hint "told" (a, axes, masks)
  let sent ← send "told" [← cards, volume axes.tail]; let k ← axes.mapM (coins ·.size)
  let weighed (x : List Ix → Ex) : Ex := .overAll (sizes axes) fun is => product (k.zipWith Coin.entry is) * x is
  claim masks weighed; addKnown (-weighed fun is => sent [is.head!, flat axes.tail is.tail]); pure (sent, k)
def tell (a : Tensor) (axes : Axes) (masks : Secret) : F Leaf := do
  let (sent, k) ← tellUnder a axes masks; let vectors ← (axes.zip k).mapM fun (x, k) => vectorOn [x] k.entry
  addTerms ((vectors.foldl (fun a v => a * (v : Tensor)) a).summed axes).terms; pure sent

/-! ## Steps without a message -/
/-- The sum of public terms as one array, which is live where one of them is. -/
def summedUp (parts : List Term) (axes : Axes) : F Atom := do
  publicSum parts (least := (← get).least) <| axes.map fun v =>
    { v with masks := (sizedBy parts.head!.factors v).masks.filter fun m => parts.all fun x => m ∈ (sizedBy x.factors v).masks }
/-- Terms on the same secrets become one, in which the sum of their unlike weights is one array. It may take more weights. -/
def addAlike (ts : List Term) (more : List ℕ := []) : F Unit := do
  let first := ts.head!
  let common := first.weights.filter fun w => ts.all (·.weights.countP (·.isPerm w) = 1)
  let common := (common.zipIdx.filter (·.2 ∉ more)).map (·.1)
  let parts ← ts.mapM fun t => do
    let own := (t.weights.filter fun w => !common.any (·.isPerm w)).flatten
    require (splits t.factors [([], first.secrets ++ common.flatten), ([], own)] (variablesOf first.secrets)) "unlike terms"
    TermOf.again ⟨t.coef, own⟩
  let both ← summedUp parts ((live (variablesOf first.secrets)).filter (· ∈ variablesOf (parts.flatMap (·.factors))))
  modify fun s => { s with waiting := TermOf.canonical ⟨1, first.secrets ++ common.flatten ++ [(both, both.axes)]⟩ :: s.waiting }
/-- The weights on these axes, as a vector. -/
def TermOf.vector (t : Term) (axes : Axes) (i : Ix) (tidy := false) : Ex :=
  let order (f : Factor) := (f.2.map axes.idxOf).foldl min axes.length * 2 ^ 64 + f.1.id
  let sorted : Term := ⟨t.coef, t.factors.sortBy (order · ≤ order ·)⟩
  if let [a] := live axes then sorted.value [(a, i)] tidy
  else .overAll (sizes axes) fun is => same i (flat axes is) * sorted.value (axes.zip is) tidy
/-- A claim as a product of weights, one for each of these groups of axes. Numbers go with the first.
Each weighs only what is live of the tensor. -/
def TermOf.parted (t : Term) (groups : List Axes) : F (List Term) := do
  let has (axes : Axes) (w : List Factor) := meets (live axes) (variablesOf w); let weights := t.weights
  let parts := groups.mapIdx fun i axes =>
    (axes, (weights.filter (if i = 0 then (!has groups.tail.flatten ·) else has axes)).flatten)
  require (!(← unevaluated t.factors) ∧ splits t.factors.tail parts) "a weight ties axes"; evaluable weights.flatten
  let (a, vs) := t.factors.head!; require (vs = a.axes ∨ a.masks.flatten = []) "the variables of a tensor"
  pure <| parts.mapIdx fun i (axes, fs) => TermOf.under ⟨if i = 0 then t.coef else 1, fs⟩ (among a.sized axes)
/-- Claims with the same weights on places and lanes share their row values. -/
def sharedRowValues (t : Grid) (onPlace onLane : Term) : F Secret := do
  let alike (a b : Term) := a.coef = b.coef ∧ a.factors.isPerm b.factors
  let frame (u : Grid) := (u.table.A :: u.cut, u.along, u.lanes)
  if let some x := (← get).shared.find? fun (u, a, b, _) => frame u = frame t ∧ alike a onPlace ∧ alike b onLane then
    return x.2.2.2
  let z ← rowValues t.table (onPlace.vector t.along) (onLane.vector t.lanes)
  modifyGet fun s => (z, { s with shared := (t, onPlace, onLane, z) :: s.shared })
/-- A claim on a form, whose coefficients may go by the chunk, becomes one on row values. Returns the constant's term. -/
def claimForm (x : Term) (t : Grid) (planes : ℕ) (coef : Ix → Ix → Ex) (const : Ix → Ex) : F Ex := do
  let rows := t.card :: t.j1 ++ t.j2 ++ t.slots; let n := t.j1.length
  require (x.factors.head!.2 = t.axes ∧ t.fits (← cards) ∧ planes ≤ t.table.width) "the variables of a table"
  let parts ← x.parted [rows, t.along, t.lanes]
  let [onBits, onRow, onPlace, onLane] ← (parts.head! :: parts).mapM (·.again) | throw "form"
  let z ← sharedRowValues t onPlace onLane
  let byRow (w : Term) (tidy : Bool) (e : Ix → Ix → List Ix → Ex) : Ex := .overAll (sizes rows) fun is =>
    w.value (rows.zip is) tidy * e is.head! (flat t.j1 is.tail) (is.drop (n + 1))
  claim z fun z => byRow onBits true fun card j1 is => sum plane < planes; coef j1 plane *
    if t.table.slots = volume t.slots then z [card, j1, flat t.j2 is, t.table.width * flat t.slots (is.drop t.j2.length) + plane]
    else if t.table.J1 < volume t.j1 then sum slot < t.table.slots, run < t.table.J1; -- Each slot counts as a place.
      same j1 (t.table.J1 * slot + run) * z [card, run, 0, t.table.width * slot + plane]
    else sum j2 < t.table.J2, slot < t.table.slots;
      same (flat (t.j2 ++ t.slots) is) (t.table.slots * j2 + slot) * z [card, j1, j2, t.table.width * slot + plane]
  pure (byRow onRow false (fun _ j1 _ => const j1) * (onPlace.spread t.along).value [] * (onLane.spread t.lanes).value [])
def Form.weights (f : Form) (planes : ℕ) : P Leaf := do
  if (← lateFactors).isSome then f.exactWeights planes else dense [planes] ((range planes).map (residue <| f.coef ·))
/-- A stored tensor gives way to its definition. A claim on weights or on a table leaves the descent. -/
def handOn (x : Term) : F Unit := do
  let (a, axes) := x.factors.head!
  require (a.secret ∧ x.secrets.length = 1 ∧ axes.Nodup) "a product can only move"
  match a.kind with
  | .weight commitment part rows line =>
    if let some T := (← get).commitments[commitment]?.bind (·.tree) then return ← T.claim x
    let (others, line) := axes.splitAt (axes.length - line); let (rows, lines) := others.splitAt rows
    let [onRow, onLine] ← (← x.parted [others, line]).mapM (·.again) | throw "weights"
    let c ← cards; let n := volume rows / c; require (c ∣ volume rows) "rows"
    -- The cards have equal shares of the rows, and a row has whole lines.
    claimRows commitment part (onLimb := none) (b := arr i < volume line; onLine.vector line i true) <|
      arr card < c, i < n * volume lines; sum row < n; .overAll (sizes others) fun is => same (n * card + row) (flat rows is) *
        same i (volume lines * row + flat lines (is.drop rows.length)) * onRow.value (others.zip is) true
  | .form t f =>
    let planes := largest (f.coefs.map (·.1 + 1))
    let coefs ← f.weights planes
    addKnown (← claimForm x t planes (fun _ plane => coefs [plane]) fun _ => .rational f.const)
  | .varying t i coefs =>
    let chunk (j1 : Ix) := if coefs.shape[1]! = 1 then 0 else j1
    let const ← claimForm x t (coefs.shape[2]! - 1) (fun j1 plane => coefs [i, chunk j1, 1 + plane]) (coefs [i, chunk ·, 0])
    let [words] := a.beside | modify fun s => { s with constants := const :: s.constants }
    -- The coefficients are words on (form, chunk, plane), and their constant may have to wait.
    require (a.plural ∧ axes.all (·.copy = 0)) "the axes of a table"
    let const := ((Tensor.mk words.axes words.parts).fix (words.sized.take 1) i).fix [words.sized.getLast!] 0
    addTerms (const.terms.map fun c =>
      ((TermOf.times ⟨x.coef, x.factors.tail⟩ c (axes.zip axes)).spread a.sized).confined a.sized)
  | .named _ => addTerms (x.substitute 0)
  | _ => throw "no secret"

/-! ## Moves -/
/-- A term as a summand: the variables that rounds bind (its cut), and the unknown operands with their part of the cut. -/
structure Move where
  (summand : Summand) (cut : Axes) (masked : List (Term × Axes))
/-- The plan says whether the first rounds take lanes, and lists the cut: a variable, its first round + 1 (0 for the card),
and an operand that has it, be it constant along it. Then it gives the number and each factor an operand.
All other variables are summed within their operand. -/
def planMove (t : Term) : List ℕ → F Move
  | lanes :: n :: plan => do
    let (rest, number :: labels) := plan.splitAt (3 * n) | throw "move"
    let rounds := rest.toChunks 3; let cut := rounds.map fun r => t.vars[r[0]!]!
    let dims := cut.zipWith (fun v r => Dim.mk v.size (r[1]! - 1)) rounds; let byCard := rest[1]? == some 0
    let t ← t.switched cut
    let operands : List (Term × Axes) := (range (largest (number :: labels) + 1)).map fun n =>
      let x : Term := ⟨if n = number then t.coef else 1, ((t.factors.zip labels).filter (·.2 = n)).map (·.1)⟩
      (x, ((cut.zip rounds).filter fun (v, r) => v ∈ x.vars ∨ r[2]! = n).map (·.1))
    require (labels.length = t.factors.length ∧ largest plan < 64 ∧ (byCard → cut.head!.isCard) ∧ within cut t.vars ∧
      (cut ++ operands.flatMap fun x => (live x.1.vars).filter (· ∉ cut)).Nodup ∧
      ((dims.drop byCard.toNat).flatMap (·.rounds)).Nodup) "move"
    let least := (← get).least; let (masked, known) := operands.partition fun (x, _) => !x.isPublic || heldBack least x.factors
    evaluable (known.flatMap (·.1.factors))
    -- Operands are 0 where the term is. A product of secrets also takes the first entry of each mask that no known one has.
    let narrow (x : Term × Axes) : P (Term × Axes) := do
      let y := if x.1.isPublic ∨ masked.length > 1 then x.1.confined (x.2.map (sizedBy t.factors)) else x.1
      let y := y.renamed fun v => if v ∈ cut then v else { v with copy := t.unused + y.vars.idxOf v }
      pure (← if y.isPublic then y.again else pure y, x.2)
    let masked ← masked.mapM (narrow ·); let known ← known.mapM (narrow ·)
    let others := masked.flatMap fun (x, vs) => (masksOf x.factors).filter fun (_, v) =>
      masked.length > 1 && v.elim (!x.isPublic) fun v => v ∈ vs ∧ known.all (v ∉ ·.2)
    let known := ([], fun _ => product ((others.map (·.1)).eraseDups.map (·.entry 0))) ::
      known.map fun (x, vs) => (vs.map cut.idxOf, fun is => x.value (vs.zip is))
    let unknown := masked.eraseDups.map fun x => (x.2.map cut.idxOf, masked.count x)
    let lanes := rounds.findIdx? (·[1]! = 1 ∧ lanes = 1)
    require (lanes.all (cut[·]!.size = 32) ∧ !masked.isEmpty ∧ others.all (·.1 ∈ gates t.factors) ∧
      masked.isPerm (masked.eraseDups.flatMap fun x => replicate (masked.count x) x)) "operands"
    pure ⟨{ dims, byCard, known, unknown, lanes }, cut, masked.eraseDups⟩
  | _ => throw "move"
/-- In a late claim each waiting term has as its last factor what it has gained from sum-checks since it joined. -/
def age : F Unit := do
  let some older ← lateFactors | return
  require ((← get).large.isEmpty ∧ (← get).constants.isEmpty) "terms that don't age"
  let gains ← older.mapM (knownOn [] · "since")
  modify fun s => { s with gains, waiting := s.waiting.map fun t =>
    let i := t.factors.findIdx fun f => s.gains.any (· == f.1)
    ⟨t.coef, t.factors.eraseIdx i ++ [(t.factors[i]?.elim gains.getLast! (fun f => gains[s.gains.findIdx (· == f.1)]!), [])]⟩ }
/-- One sum-check. Each unknown operand leaves a term, with its coefficient and eq on its variables of the cut. -/
def moveAll (moves : List Move) : F Unit := do
  let mut made := []
  hint "moves" moves
  let moved ← move (moves.map (·.summand)); age; let draw ← newDraw
  for (m, left) in moves.zip moved.left do
    let mut point := []
    for ((v, i), d, w, r) in m.cut.zipIdx.zip ((m.summand.placed moved.point.length).dims.zip (left.weights.zip left.points)) do
      let origin := (draw, if v.size = 1 then 0 else d.first, (m.summand.lanes == some i).toNat)
      let key := (v.name, v.size, origin)
      if (made.lookup key).isNone then
        let x := { ← knownOn [{ v with copy := 0 }] w with point := r, origin } -- Vectors that differ by name share a tag.
        made := made ++ [(key, (made.find? (·.1.2 = key.2)).elim x fun y =>
          { x with kind := y.2.kind, tag := y.2.tag, parts := [] })]
      point := point ++ [((made.lookup key).get!, [v])]
    for ((x, vs), coef) in m.masked.zip left.coefs do
      addTerms [{ x with factors := x.factors ++ (← knownOn [] fun _ => coef, []) :: point.filter (within ·.2 vs) }]
  modify fun s => { s with vectors := s.vectors ++ made.map (·.2) }

/-- The next coins take a new toss. -/
def endToss : P Unit := modify ({ · with unread := none })
/-- A function's own ways to rewrite claims. -/
abbrev Ways := List Term → P (List Term)
/-- A line names a step, and the constraint or the waiting terms that take it. Moves gather for their sum-check. -/
def followLine (ways : Ways) (rules : List Tensor) (wholes : List (Atom × ℕ)) (key : ℕ) (moves : List Move) (line : List ℕ) :
    F (List Move) := do
  let first := line.getD 1 0; let rest := line.drop 2
  match line.head! with
  | 0 => batchInWholes wholes line.tail
  | 1 => batchIn rules[first]! rest [key, first]
  | 2 => addAlike (← takeTerms line.tail)
  | 3 => line.tail.forM fun i => do (← takeTerms [i]).forM handOn
  | 4 => return moves ++ (← (← takeTerms [first]).mapM (planMove · rest))
  | 5 =>
    let read := moves.flatMap (·.masked.flatMap (·.1.factors.flatMap (·.1.reads)))
    require (!moves.isEmpty ∧ (← get).reads.all (read ⊆ ·)) "a sum-check is empty or reads too much"; moveAll moves; return []
  | 6 =>
    let some older ← lateFactors | throw "no late claim"
    for t in ← takeTerms [first] do modify fun s => { s with matrices := s.matrices ++ [(t, rest.head!, older.length)] }
  | 7 => addTerms (← ways (← (← get).ways (← takeTerms line.tail)))
  | 8 => notLate endToss
  | 9 => setChoices "again" [line.tail]
  | 10 => addAlike (← takeTerms (rest.drop first)) (rest.take first)
  | _ => throw "no such step"
  pure moves
/-- Follows one of the author's scripts, in which each of these constraints joins once. Stages that are alike share a script. -/
def follow (ways : Ways) (script : List (List ℕ)) (rules : List Tensor) (wholes : List (Atom × ℕ)) : F Unit := do
  let joins := (script.filter (·.head! = 1)).map (·.getD 1 0)
  require (script.length ≤ 2 ^ 15 ∧ joins.isPerm (range rules.length) ∧ script.countP (·.head! = 0) = min 1 wholes.length)
    "script"
  require (← script.foldlM (followLine ways rules wholes (← scriptKey)) []).isEmpty "a move without its sum-check"
def followChosen (rules : List Tensor) (wholes : List (Atom × ℕ)) (ways : Ways := pure) : F Unit := do
  follow ways (← choicesOf s!"script{(← choice "descent").head!}") rules wholes
def descend (rules : List Tensor) (wholes : List (Atom × ℕ)) (vectors : Array Atom := #[]) (ways : Ways := pure) : F Unit := do
  modify ({ · with vectors }); followChosen rules wholes ways; modify ({ · with shared := [] })

def openOn (p : ℕ → Bool) : S Unit := do require ((← get).rowValues.keys.all p) "row values of a table that isn't open"
/-- Steps 4 to 7. Returns the copies with their constraints. -/
def endStage (stage : Stage) (closing : List Ruled) (constants : List Ex) : S (List Ruled) := do
  let read ← stage.rootC (← beginRootC).1
  constants.forM (addKnown ·)
  (← stage.query (← stage.fold read).1).mapM fun c => do
    let some source := closing.find? (some ·.table.id = c.source.map (·.id)) | throw "no source"
    copyOf source c
def lastRiders : S Unit := do let riders := (← get).syndromes.map (·.id); openOn (· ∈ riders); ridersAlone
/-- A stage closes these tables, the copies of the stage before and these commitments. Root A takes the tables in laid.
Behind it join the closing tables' constraints and those that are due. Afterwards terms may read only what stays. -/
def runStage (closing : List Ruled) (due : List Tensor) (laid : List Table) (opens : List ℕ)
    (afterRootA : F (List OwnCheck) := pure []) (wholes : List (Atom × ℕ) := []) (stays : ℕ → Bool := fun _ => true)
    (ways : Ways := pure) : F (List OwnCheck) := do
  let stage ← beginStage (closing.map (·.table)) laid
  let checks ← afterRootA
  let tables := closing ++ (← get).copies; let closed := opens ++ tables.map (·.table.id)
  require (tables.all (·.exact.isEmpty)) "exact constraints"
  descend ((tables.flatMap fun t => t.rules.map (·.on t.sized)) ++ due) (tables.flatMap (·.wholes) ++ wholes) #[] ways
  let s ← get
  require ((s.waiting ++ s.large).all (·.factors.all (·.1.reads.all fun i => i ∉ closed ∧ stays i)))
    "a term reads what has closed"
  opens.forM closeRows
  openOn fun i => stays i ∨ i ∈ stage.tables.map (·.id) ++ stage.regions.flatMap (·.members.map (·.id))
  set { s with constants := [], copies := ← endStage stage closing s.constants }; pure checks
end Readable
