-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One function for all models of a class, and its stages (functions/menu/FUNCTION.md). Every layer has all kinds of blocks. -/
import Protocol.Hiding.Hybrid
import Protocol.Hiding.Integer
import Protocol.Hiding.Broad
import Protocol.Schedule
namespace Readable.Menu
open List Model

structure Timetable where
  (stages : List Planned := []) (oracles : List ℕ)
  /-- What no constraint reads yet, and the layers' hashed tables by root, which lie in common regions and so close together. -/
  (unused : List ℕ) (roots : List (List ℕ) := [])
def sources (t : Ruled) : List ℕ := (t.rules.flatMap (·.reads) ++ t.wholes.flatMap (·.1.reads)).filter (· ≠ t.table.id)
def ofLayers (tables : List Table) : List Table := tables.filter fun t => t.name.startsWith "start" ∨ t.name.startsWith "layer"
/-- Scores on earlier chunks (Protocol/Hiding/Far). -/
def isFar (t : Ruled) : Bool := !t.table.hashed ∧ t.table.name.contains "/far"
/-- A table waits until all that read it have closed, and so do weights. All new hashed tables go under root A. -/
def Timetable.stage (T : Timetable) (kept : List Grid) (coming : List ℕ := []) (outputs : List Output := []) : R Timetable := do
  let hashed := (← takeUnhashed).sortBy (·.id ≤ ·.id); let root := (ofLayers hashed).map (·.id)
  let s ← get; let prescribed := s.tables.filter (!·.table.hashed); let far := (s.tables.filter isFar).map (·.table.id)
  let needed := T.unused ++ kept.map (·.table.id) ++ far ++ prescribed.flatMap sources
  let later := (prescribed.map (·.table.id)).filter (· ∈ needed)
  let beside (ids : List ℕ) := ((s.rules.toList.map (·.1.reads)).filter (·.any (· ∈ ids))).flatten
  let needed := needed ++ coming ++ beside (later.removeAll far) ++ (beside far).removeAll T.oracles
  let needed := needed ++ root ++ (T.roots.filter (·.any (· ∈ needed))).flatten
  let (oracles, opened) := T.oracles.partition (· ∈ needed)
  let now := s.tables.filter fun t => if t.table.hashed then t.table.id ∉ needed else t.table.id ∉ later
  let (closing, due) ← take (now.map (·.toGrid)) opened
  pure { T with stages := T.stages ++ [⟨closing, due, hashed, [], opened, outputs⟩], oracles, roots := root :: T.roots }
/-- Far scores wait for stages of their own, each with so many pieces. The last also takes what else is due, but for scores. -/
def Timetable.farStages (T : Timetable) (far : List Ruled) (counts : List ℕ) : R Timetable := do
  if far.isEmpty then return T
  let prescribed := (← get).tables.filter (!·.table.hashed); let read := prescribed.flatMap sources
  let others := prescribed.filter fun t => t.table.id ∉ read ∧ !t.table.name.endsWith "/scores"
  (counts.zip (counts.scanl (· + ·) 0)).foldlM (init := T) fun T (n, first) => do
    let own := (range' first n).flatMap fun l => far.filter (·.table.name.endsWith s!"/far{l}/scores")
    let (closing, due) ← take ((own ++ if first + n = counts.sum then others else []).map (·.toGrid)) []
    pure { T with stages := T.stages ++ [⟨closing, due, [], [], [], []⟩] }
/-- The ends' tokens. If these lie otherwise than the layers', tensors move there and back, stored or not. -/
structure Ends where
  (outline : Outline) (turns : List (ℕ × Axis)) (there : Tensor → Tensor := id) (storedThere storedBack : Atom → P Atom := pure)
  /-- The far stages behind each four layers, and a family that isn't served. -/
  (pieces : List ℕ := []) (refused : List View := [])

variable [M : Outline] [Reach] [Hybrid.Bounds] (families : List Family)
/-- The sum of each family's tensor, where it is the model's. -/
def byFamily (own : List Tensor) : Tensor := added (families.zipWith (·.owner.on * ·) own)
def newStream (name : String) : R Stream := do
  let table ← streamTable name tokens; let (xs, features) := (← families.mapM (·.forms (table "code"))).unzip
  pure { table, tables := [table], x := ← stored s!"{name}/x" (byFamily families xs) (tokens ++ channels)
         features := ← stored s!"{name}/features" (byFamily families features) (tokens ++ three :: channels) }
/-- The safeguard's lines cover all channels. -/
@[reducible] def unbounded : Outline := { M with channels := bare channels }
def headInputs : P Axes := return (← bounded "head_byte" 3) :: channels
/-- The embedding, and the head with a bit for each token that the model lacks. -/
def endOracles : P (List (String × List Shape)) := return [
  ("embedding", [⟨"embedding/lines", ownedLines.take 3, ownedLines.drop 3 ++ channels, 24⟩]),
  ("head", [⟨"head/lines", embeddingLines.take 3, embeddingLines.drop 3 ++ (← headInputs), 16⟩,
    ⟨"head/unused", embeddingLines.take 1, embeddingLines.tail, 8⟩])]
def declared (i : ℕ) : R (List Shape) := return (← Integer.declared i) ++ (← Hybrid.declared i) ++ (← Broad.declared i)
/-- So many stages after its layer's, nothing reads a matrix any more. -/
def lag (key : String) : ℕ :=
  if key ∈ ["super/q", "super/k", "super/v"] then 4
  else if key ∈ ["ints/q", "ints/k", "ints/v", "ints/o", "wide/q", "wide/k", "wide/v", "wide/o", "super/x", "super/bc",
    "super/up"] then 3
  else if key ∈ ["super/o", "super/router", "super/latent", "super/routed_out", "super/shared_down", "super/out",
    "super/wide_out", "wide/second_down", "wide/router"] then 1 else 2
/-- **The model commitment**. Vectors share an oracle, and so do the matrices that close in a pair of stages. -/
def oracles : R (List (String × List Shape)) := do
  let shapes ← (range layers).flatMapM fun i => return (← declared i).map fun x =>
    (if x.rows.isEmpty then 0 else max ((i + lag (x.name.drop s!"layer{i}/".length).toString) / 2) 1, x)
  pure ((← endOracles) ++ (range ((layers + 5) / 2)).map fun k =>
    (if k = 0 then "small" else s!"tree{k / 10}{k % 10}", (shapes.filter (·.1 = k)).map (·.2)))

/-- As Model.probed, on the live channels. -/
def probe (E : Ends) (live : Tensor) (i : ℕ) (x caps : Tensor) (before : Option Grid) : R Grid := do
  let share := (x * ((← weight "safeguard/words" : Tensor).fix guardLines i * live)).summed channels
  let caps := E.there (caps.named "caps" tokens); let _ := E.outline
  lay s!"sums{i}" (tokensWith [Model.probe]) [("level", before.elim ((2 : Tensor) ^ levelBits) (· "level") + E.there share,
    levelBits + 1), ("caps", before.elim 0 (· "caps") + caps, 7 + log2 (layers + 1))]
/-- **The function**, on declared oracles: the tables of the first two binary roots, and the stages. There is one for each layer,
one more, one for each turn of the head but at least two, and a last one for all that is left. -/
def schedule [Seating] (E : Ends) (oracles : List ℕ) : R (List (List Table) × List Planned) := do
  let X ← markRows (M := E.outline); let lasting ← takeUnhashed
  let head ← weight "head/lines"; let probe := probe E (← marking (channels.take 1) fun _ => true)
  let embedded ← E.storedBack (← lines (M := E.outline) "embedded" X.hot (← weight "embedding/lines"))
  let mut stream ← families.foldlM (fun s m => m.start embedded s) (← newStream families "start")
  -- A constraint that can't hold where a refused family is on.
  for m in E.refused do rule (((stream.table "code").plane 0).summed channels - 2 ^ 20) m.tokens
  let first ← takeUnhashed
  let mut sums ← probe 0 stream.x stream.caps none
  let unused := lasting.map (·.id) ++ head.reads ++ (← weight "safeguard/words").reads
  let mut T : Timetable := { oracles, unused, roots := [first.map (·.id)] }
  let read ← (range layers).mapM fun i => do (← declared i).flatMapM fun x => return (← weight x.name).reads
  for i in range (layers + 1) do
    let far := (← get).tables.filter (4 ∣ i ∧ isFar ·)
    if i < layers then
      let next ← families.foldlM (fun s m => m.block i stream s) (← newStream families s!"layer{i}")
      rule (next.table "code" - stream.table "code") (← view s!"layer{i}" "all" "identity").tokens
      sums ← probe (i + 1) next.x (stream.capsLater + next.caps) sums; stream := next
    T ← (← T.stage (sums :: stream.tables) (read.drop (i + 1)).flatten).farStages far E.pieces
  let inputs ← headInputs; let V := embeddingLines
  let input ← E.storedThere
    (← store "head/input" (byFamily families (← families.mapM (·.headForm (stream.table "code") inputs.head!))) inputs)
  let _ := E.outline; let (next, hot) ← oneHot "next" V
  -- A nat is 2 ^ 21, by a gain. Tokens that the model lacks lose 2 ^ 31.
  let gain : Tensor ← told "model/gain" []; let lacking := 2 ^ 31 * (← weight "head/unused" : Tensor)
  let logits (w : Tensor) := gain * (input * w).summed inputs
  let chosen := logits (← lines "own_line" hot head) - (hot * lacking).summed V; let logit := logits head - lacking
  let (allClear, excess) ← report X V 11 next chosen logit sums
  let mut outputs := [⟨"reveal", 0, slot, [], [("verdict", 0, ← spellBits excess wide)]⟩]
  let ends := (← get).tables.filter (ofLayers [·.table] = []); let real ← marking V fun _ => true
  for (first, few) in E.turns do
    let (_, _, scores) ← judge X V 32 11 next chosen logit allClear real first few
    T ← T.stage (ends.map (·.toGrid) ++ stream.tables) [] (outputs ++ scores); outputs := []
  if E.turns.length = 1 then T ← { T with unused := [] }.stage []
  let (closing, due) ← take ((← get).tables.map (·.toGrid)) T.oracles
  require ((← get).rules.isEmpty ∧ closing.all (·.table.hashed)) "a constraint is never batched in"
  pure ([lasting, first], T.stages ++ [⟨closing, due, [], [], T.oracles, []⟩])
end Readable.Menu
