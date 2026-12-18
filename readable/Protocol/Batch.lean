-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Private outputs (spec/ENDS.md, sections 4 and 6) and the proof of a batch (spec/PROTOCOL.md, section 11). -/
import Protocol.ForProofs.Order
import Protocol.Large
import Protocol.Layout
import Protocol.Circuit
import Protocol.Packed.Sharing
namespace Readable
open List Model
section
variable [M : Outline]
def verdicts : ℕ := 2 ^ shown.length
section
variable [Q : Seating]
def requests : ℕ := M.slots * volume Q.names / Q.parts
/-- The arrays that a client or a reader of bits makes of what it knows (KL.Ends.Request.own). number and reveal are one-hots of
the request that it checks, and of the one whose bits it reads. -/
def ownArrays : List (String × Own) := M.terms.keys.mapIdx fun i name => (name, Own.mk (i + 1) (match name with
  | "number" | "reveal" => [requests] | "G" | "K" | "verdict" => [] | "D" => [volume Q.rows, volume embeddingLines]
  | _ => [volume Q.rows]))

/-- f at the slot and names of the request that the reader holds, or 0 if it isn't in these slots. -/
def Model.Output.atHolder (x : Output) (own : String → Leaf) (f : Ix → List Ix → Ex) : Ex :=
  sum s < x.slots.size; .overAll (sizes Q.names) fun is =>
    own x.holder [volume Q.names * (x.first + s) + flat Q.names is] * f s is
def Model.Output.told (x : Output) : Axes := card :: x.slots :: Q.apart
/-- Coins on the parts, and a vector on each axis. Risk and work count each request's 42 grades and values of the bits. -/
def Model.Output.draw (x : Output) : P (Coin × List (List Coin)) := do
  let readers := requests * (42 + verdicts); let coins (n : ℕ) := coins n (risk := degreeRisk readers)
  work (max (← parameters).bitsWork (log2 (readers * (1 + x.groups.flatten.length) * 101 / 100)))
  pure (← coins x.parts.length, ← x.groups.mapM (·.mapM (coins ·.size)))
/-- They combine a request's tensors into one value. -/
def Model.Output.combined (x : Output) (k : Coin) (vectors : List (List Coin)) : P Tensor := do
  let weights ← (x.groups.zipWith zip vectors).mapM (·.foldlM (fun (w : Tensor) (a, v) => return w * (← vectorOn [a] v.entry)) 1)
  let parts ← x.parts.zipIdx.mapM fun ((_, depth, a), (i : ℕ)) => return (← knownOn [] fun _ => k i) *
    if depth = 0 then a else weights[0]! * if depth = 1 then a else (weights[1]! * a).summed x.groups[1]!
  pure ((added parts).summed ((x.groups.headD []).diff x.told))
def weighedBy : List (Axes × List Coin) → (List Ix → Ex) → Ex := foldr (init := (· [])) fun (axes, vectors) inner a =>
  .overAll (sizes axes) fun is => product (vectors.zipWith (·.entry) is) * inner fun rest => a (flat axes is :: rest)
/-- The holder checks that value less mask is the same combination of its own arrays. -/
def Model.Output.check (x : Output) (own : String → Own) (k : Coin) (vectors : List (List Coin)) (sent : Leaf) : OwnCheck :=
  let bits := x.holder = "reveal"
  .mk (own x.holder) (volume Q.names * x.first) (volume Q.names * x.slots.size) (if bits then k else default) fun read =>
    let mine := total (x.parts.zipIdx.map fun ((name, depth, _), (i : ℕ)) =>
      k i * weighedBy ((x.groups.zip vectors).take depth) (read (own name)))
    x.atHolder (read <| own ·) fun s names => (if bits then 0 else mine) -
      Q.received (x.groups ≠ []) (x.first + s) names fun c i => sent [c, volume Q.apart * s + i]
/-- Masks for the values. For proofs: where they lie in their pool. -/
def Model.Output.seal (x : Output) (holder : ℕ) : O Secret := do
  let sealed ← masks (sizes x.told); fixed sealed
  let s ← get; let n := volume Q.apart
  let used := ((s.pool.toList ++ s.spare.toList).find? (·.masks.key = sealed.key)).elim 0 (·.used)
  (range x.slots.size).forM fun i =>
    foretell [holder, x.first + i, 0] [sealed.key, used - volume x.told + n * i, n * x.slots.size, x.groups.length]
  pure sealed
/-- Tensors and arrays have the output's axes. -/
def Model.Output.fits (x : Output) (own : String → Own) : Bool :=
  proper x.told ∧ (card ∈ Q.names ∨ x.groups.head?.all (card ∈ ·)) ∧ (own x.holder).shape = [requests] ∧
  (own x.holder).number > 0 ∧
    x.parts.all fun (name, depth, a) => within a.axes (x.told ++ (x.groups.take (max depth 1)).flatten) ∧
      (own name).shape = (x.groups.take depth).map volume ∧ (own name).number > 0
/-- Only a reader of bits has these, and nothing else. -/
def Model.Output.apart (x : Output) (own : String → Own) : Bool :=
  if x.holder = "reveal" then x.parts.map (fun (name, depth, _) => (name, depth)) = [("verdict", 0)]
  else x.parts.all fun (name, _) => (own name).number < (own "verdict").number
/-- The prover sends value plus mask. The mask is in an oracle, and the holder has its own copy (in the request commitment).
No check ties the two: each is older than the coins, so a gap between them can't cancel a wrong value.
Gives the holder's check. -/
def Model.Output.send (x : Output) (own : String → Own) : F OwnCheck := do
  require (x.fits own ∧ x.apart own) "the axes of an output"
  let sealed ← x.seal (own x.holder).number
  let (k, vectors) ← x.draw
  return x.check own k vectors (← tell (← x.combined k vectors) x.told sealed)
/-- Behind the function's stages come the large factors and the stages of riders. Each slot has had its outputs once. -/
def endBatch (outputs : List Output) (riders : F Unit := lastRiders) : F Unit := do
  closeLarge
  riders; endStages
  let seats := outputs.flatMap fun x => (range x.slots.size).map fun i => (x.holder, x.first + i)
  require (seats.isPerm ((range clientSlots).map ("number", ·) ++ (range M.slots).map ("reveal", ·)) ∧
    (outputs.map (·.holder)).count "reveal" = 1) "seats"
end
/-- More work on positions buys fewer of them. -/
def batchParameters (cards queryWork : ℕ) (work := 10) (lanesWork := 18) : Parameters :=
  { cards, work, lanesWork, bitsWork := 21, queryWork, foldWork := 19, folds := 1, pool := 4096, lastLength := 1024
    salted := false, delegates := true }
/-- **The proof of a batch**, on the copies of both commitments and the index. Returns the readers' arrays and checks. -/
def proveBatch (first second : P Stack) (index : P (Stack × IndexState)) (seating : P Seating)
    (stages : [Seating] → (String → Own) → F (List OwnCheck)) (file : ℕ) (words : Option (Leaf × Kept)) (limbs : ℕ) :
    P (List Own × List OwnCheck) := do
  let stack := #[{ ← first with limbs }, ← second]
  let (index, held) ← index
  let Q ← seating; let own := ownArrays; let spare := 2 * volume (card :: slot :: Q.apart)
  let proof : I (List Own × List OwnCheck) := do
    let checks ← toDelegation (stages (own.lookup · |>.get!)) (least := 4096) spare
    delegate file words; openAll; pure (own.map (·.2), checks)
  proof.run' held |>.run' { stack := stack.push index }
def checkedByReaders (proof : P (List Own × List OwnCheck)) : P (List Own) := do
  let (own, checks) ← proof; checkReaders own.getLast! checks
  let n := (← parameters).owns; require (own.map (·.number) = range' 1 n ∧ n < 2 ^ 20) "own arrays"; pure own
def finishBatch (own : List Own) : P Program := do
  pure { ← finish with own := own.map (·.leaf), told := own.getLast!.leaf.id }
/-- The weights lie in places of width words. -/
def batchOf (weights : Frame) (width : ℕ) (seating : P Seating) (stages : [Seating] → (String → Own) → F (List OwnCheck))
    (queryWork file : ℕ) (work := 10) (lanesWork := 18) (words : Option (Leaf × Kept) := none) (limbs := 1)
    (guard := guardFrame) (index := startIndex file) : Text :=
    .mk { batchParameters M.cards queryWork work lanesWork with owns := M.terms.keys.length } <| checkedByReaders (proveBatch
  (weights.copy.stack 1 width) (guard.copy.stack 8 guardWidth)
  index seating @stages file words limbs) >>= finishBatch
end

variable [M : Model]
/-- The tables that are open behind each stage, as in inOrder. -/
def staying (hashed : List ℕ) : List (List ℕ × List Reader × List ℕ) → List (List ℕ)
  | [] => []
  | (new, closing, _) :: later => let hashed := new ++ hashed; let newest := (hashed ++ closing.map (·.id)).foldl max 0
    ((later.flatMap (·.2.1)).filter (·.id ≤ newest)).map (·.id) :: staying (hashed.removeAll (closing.map (·.id))) later
/-- Section 11 leaves out: lasting tables get a root ahead of the signs, and private outputs follow root A. -/
def Model.Planned.run [Outline] [Seating] (x : Planned) (last : Bool) (stays : ℕ → Bool) (own : String → Own)
    (ways : Ways := pure) : F (List OwnCheck) := do
  if last then narrowRiders
  if !x.lasting.isEmpty then hashTables (← inRegions x.lasting true)
  runStage x.closing x.due x.hashed x.opened (x.outputs.mapM (·.send own)) (stays := stays) (ways := ways)
def stages [Q : Seating] (schedule : R (List Planned)) (own : String → Own) : F (List OwnCheck) := do
  let shapes := modelOracles.map (·.2) ++ [guardOracle]
  let (oracles, plans) ← (do pure (← shapes.mapM (declare ·), ← schedule) : R _).run' {}
  let first := largest oracles + 1; let numbers := plans.map (·.numbers)
  require (inOrder first [] numbers) "the order of stages"
  hint "tables" (Q, oracles, plans)
  for (oracle, tensors, kept) in oracles.zip (shapes.zip (modelLayout ++ [guardLayout])) do
    registerRows oracle (.inl (kept, tensors))
  let checks ← ((plans.zip (staying [] numbers)).zipIdx 1).flatMapM fun ((x, stays), i) =>
    x.run (i = plans.length) (fun n => n < first ∨ n ∈ stays) own
  endBatch (plans.flatMap (·.outputs)); pure checks
/-- A turn of the head takes at most 23 x 1024 rows of a card. -/
def batchText (queryWork file : ℕ) : Text :=
  batchOf modelFrame 512 (if M.packed then (·.seating) <$> sharing else pure alone) (queryWork := queryWork) (file := file) <|
    stages do
      require (M.settings.ok ∧ 32 ≤ M.spans ∧ counted) "the settings"; let attend ← attention
      schedule (fun _ => attend) (max (23 * 1024 / positions) 1)
end Readable
