-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Advice: the residues that a stage spells, as a hashed table of the next (spec/PROTOCOL.md, section 9). -/
import Protocol.Floats.Field
import Protocol.Descent
namespace Readable
open KL List

/-- How the cards hold an array: each its own rows of length n, a run of the entries, or the entries in turns. -/
inductive Held | own (n : ℕ) | runs | turns
deriving Inhabited
/-- Each card has rows x n entries of x, from place first on. -/
structure Run where
  (x : Leaf) (held : Held) (first rows n : ℕ) (key : Option ℕ := none)
deriving Inhabited
def pitch (rows n : ℕ) : ℕ := if rows > 1 then 2 ^ log2 n else n
def Run.place (r : Run) (row i : Ix) : Ix := r.first + pitch r.rows r.n * row + i
def Run.number (r : Run) (c : ℕ) (card row i : Ix) : Ix :=
  if r.held matches .turns then c * i + card else r.n * (r.rows * card + row) + i
/-- The entry with the number j. -/
def Leaf.numbered (x : Leaf) (j : Ix) : Ex := .overAll x.shape fun is => same j (digits (is.zip x.shape)) * x is
/-- Residues on (card, i), in four words of 32 bits or in sixteen bytes.
spelled is the advised array of their polynomials' values. -/
structure Section where
  (digits : ℕ) (signed : Bool) (powers : Leaf) (size : ℕ := 0) (runs : List Run := []) (spelled : Leaf := default)
deriving Inhabited
/-- Added to a residue, it makes all bytes but the top one count from -128. -/
def byteOffset : ℤ := 2 ^ 120 / 255 * 128
/-- A chunk of the table has 1024 places of 32 lanes. -/
def chunk : ℕ := 32 * 1024
namespace Section
variable (s : Section)
def chunks : ℕ := ceilDiv s.size chunk
/-- The weight of digit d. -/
def w (d : Ix) : Ex := s.powers [16 / s.digits * d]
def residue (c : ℕ) (card j : Ix) : Ex :=
  total (s.runs.map fun r => sum row < r.rows, i < r.n; same j (r.place row i) * r.x.numbered (r.number c card row i))
/-- Lays arrays one after the other, aligned. Returns the number of the first run. -/
def lay (xs : List Leaf) (held : Held) (rows n : ℕ) (key : Option ℕ := none) : ℕ × Section :=
  let size := rows * pitch rows n; let first := roundUp s.size (min (2 ^ log2 (xs.length * size)) 1024)
  (s.runs.length, { s with size := first + xs.length * size
                           runs := s.runs ++ xs.mapIdx fun k x => ⟨x, held, first + k * size, rows, n, key⟩ })
/-- Arrays with the same key are the same, and laid once. -/
def take (x : Leaf) (held : Held) (key : Option ℕ) : P (ℕ × Section) := do
  let c ← cards; let n := ceilDiv x.shape.prod c; let (rows, n) := if let .own m := held then (n / m, m) else (1, n)
  require (x.shape.prod ≤ c * rows * n) "room"
  return (s.runs.findIdx? (key.isSome ∧ ·.key = key)).elim (s.lay [x] held rows n key) (·, s)
def spelling (c : ℕ) : W Leaf := do
  let x ← define "residues" (arr card < c, j < s.chunks * chunk;
    s.residue c card j + .number (if s.signed then byteOffset else 0))
  let digits ← digitsOf x (128 / s.digits) s.digits
  define "spelled" <| arr card < c, j < s.chunks * chunk;
    (sum d < s.digits; s.w d * digits [card, j, d]) - sum d < (if s.signed then 15 else 0); 128 * s.w d
def advise : P Section := return { s with spelled := ← newAdvised [← cards, s.chunks * chunk] (s.spelling (← cards)) }
/-- The spelled form of each run's array, which is read by its entries' numbers. -/
def parts : P (List (Ix → Ex)) := do
  let c ← cards
  s.runs.mapM fun r => Leaf.numbered <$> define "part of the advice" (if r.held matches .own _
    then arr card < c, row < r.rows, i < r.n; s.spelled [card, r.place row i]
    else arr j < c * r.n; sum card < c, i < r.n; same j (r.number c card 0 i) * s.spelled [card, r.place 0 i])
end Section

/-- One stage's advice. Each residue has 256 planes in two places: its 126 bits, and from plane 128 on a second form. -/
structure Page where
  (q : Leaf) (sections : List Section) (table : Table)
  /-- The tables and commitments through which terms reach it, and the stage from which on it hurries them. -/
  (weighed awaited : List ℕ) (due : ℕ)
  /-- The test's message, the powers of its point, and its spelled weights on (card, chunk), places and lanes. -/
  (sent powers : Leaf := default) (weights : List Leaf := [])
deriving Inhabited
def Page.firsts (x : Page) : List (Section × ℕ) := x.sections.zip ((x.sections.map (·.chunks)).scanl (· + ·) 0)
def Page.offset (x : Page) (j1 : Ix) : Ex :=
  total ((x.firsts.filter (·.1.signed)).map fun (s, first) => sum j < s.chunks; byteOffset * same j1 (first + j))
/-- A new point, and eq on (card, chunk), on places and on lanes. -/
def Page.point (x : Page) (draw : ℕ → P (List Coin)) : P (Arr × Leaf × Leaf) := do
  let c ← cards; let J1 := x.table.J1; let r ← draw (log2 c + 15 + log2 J1); let (card, r) := r.splitAt (log2 c)
  let card ← eqArray card c; let j1 ← eqArray (r.drop 15) J1
  pure (arr i < c, j < J1; card [i] * j1 [j], ← define "eq" (arr a < 1024; eqAt (r.extract 5 15) a),
    ← define "eq" (arr lane < 32; eqAt (r.take 5) lane))
def Page.over (x : Page) (w : Arr × Leaf × Leaf) (e : (card j1 a lane : Ix) → Ex) : Ex :=
  sum card < w.1.shape[0]!, j1 < x.table.J1, a < 1024, lane < 32; w.1 [card, j1] * w.2.1 [a] * w.2.2 [lane] * e card j1 a lane
/-- The test's steps modulo q. Returns the weights, S, and what has to be 0. -/
def Page.lateTest (x : Page) : P (List Leaf × Leaf × Leaf) := do
  let c ← cards; work ((← parameters).work + 4)
  let (onChunk, onPlace, onLane) ← x.point fun n => (range n).mapM fun _ => strings 1 (.strings 0)
  let onChunk ← define "weights of the test" onChunk; let w := [onChunk, onPlace, onLane]
  hint "advice test" (x, w); let sent ← send "advice test" [29] (cover := .bare)
  let X ← define "advice" <| arr card < c, i < chunk * x.table.J1; total (x.firsts.map fun (s, first) =>
    sum j < s.size; same i (↑(chunk * first) + j) * s.residue c card j)
  return (w, sent, ← define "rest of the test" <| arr ; x.over (onChunk, onPlace, onLane) (fun card j1 a lane =>
    X [card, chunk * j1 + 32 * a + lane] + x.offset j1) - sum k < 29; sent [k] * twoPower (16 * k))
/-- Spells the weights at a point mod p. -/
def Page.atPoint (x : Page) (w : List Leaf) (sent : Leaf) : P Page := do
  work ((← parameters).work + 4)
  let Y ← made "point" (← strings 2 (risk := degreeRisk 28)) .points
  let weights ← w.mapM fun e : Leaf => do
    let E ← digitsOf e 16; feed (← define "spelled weights" ⟨e.shape, fun is => sum d < 8; Y.power d [0] * E (is ++ [d])⟩)
  pure { x with sent, weights, powers := ← define "powers" (arr k < 29; Y.power k [0]) }
/-- **The test**, once the table is committed. Under eq at a late point, in digits of 16 bits, the table's sum is an integer
polynomial S, which the prover sends. The verifier checks S(2 ^ 16) modulo q on its own residues, and draws a point mod p. -/
def Page.test (x : Page) : P Page := do
  require ((← cards) * x.table.J1 ≤ 2 ^ 33) "a coefficient could wrap"
  let (w, sent, rest) ← modulo x.q x.lateTest
  check rest; x.atPoint w sent

/-- The form that weighs the digits of a residue. -/
def digitForm (digits : ℕ) (w : Ix → Ex) : P Leaf := do
  let width := 128 / digits; let powers ← constants ((range width).map (2 ^ ·))
  define "on planes" <| arr plane < 256;
    sum b < 126, d < digits, k < width; same plane b * same b (width * d + k) * w d * powers [k]
def Page.claim (x : Page) (θ : (card j1 plane : Ix) → Ex) (onPlace onLane : Arr) : S Unit := do
  let z ← rowValues x.table (onPlace [·]) (onLane [·])
  let c ← cards; Readable.claim z fun z => sum card < c, j1 < x.table.J1, half < 2, row < 128;
    θ card j1 (128 * half + row) * z [card, j1, half, row]
/-- Terms on advised arrays move through the definitions, the newest first, down to the sections. -/
def pushFrom : (fuel : ℕ) → W Unit
  | 0 => pure ()
  | fuel + 1 => do
    let s ← get; let defined (id : ℕ) := (s.advised[(id - 2 ^ 41) / 8]?.join).map (id, ·)
    let some (id, a) := ((advisedIn (total s.known.toList 0).1).filterMap defined).argmax (·.1) | pure ()
    let w ← adviceWeights "weights on" ⟨id, a.shape⟩
    addKnown (.overAll a.shape fun is => w is * a is); pushFrom fuel
def pushAdvised : W Unit := do pushFrom (← get).advised.size
/-- All weights have come. Batches in that S is right at the point, and that both forms agree: the second spells only numbers
under q, as its top bit weighs q - 2 ^ 125. Returns the summands that weigh the spelled residues. -/
def Page.join (x : Page) : S (List Summand) := do
  let [onChunk, onPlace, onLane] := x.weights | throw "the advice isn't tested"
  let summands ← x.sections.mapM (m := P) fun s => do
    let w ← adviceWeights "weights on spelled" s.spelled
    pure (Summand.dense (arr card < w.shape[0]!, j < s.chunks, i < chunk; w [card, chunk * j + i]))
  let coin ← coins; let form ← digitForm 8 (x.powers [·])
  addKnown (-sum k < 29; coin * x.powers [k] * x.sent [k])
  x.claim (fun card j1 plane => coin * onChunk [card, j1] * form [plane]) onPlace onLane
  let w ← x.point (Readable.point · (apart := true)); let coin ← coins; let q ← feed (← define "q" (arr ; x.q [0]))
  let powers : List ℤ := (range 126).map (2 ^ ·)
  let both ← constants (powers ++ [0, 0] ++ powers.dropLast.map (-·) ++ [2 ^ 125, 0, 0])
  let form ← define "on planes" (arr plane < 256; both [plane] - same plane 253 * q [])
  addKnown (-(coin * x.over w fun _ j1 _ _ => x.offset j1))
  x.claim (fun card j1 plane => coin * w.1 [card, j1] * form [plane]) w.2.1 w.2.2
  pure summands
/-- What the sum-check left is one claim on the table. -/
def Page.claimSpelled (x : Page) (left : List Reduced) : S Unit := do
  let c ← cards; let (onLane, onPlace) := left.head!.points[2]!.splitAt 5
  let parts ← (x.firsts.zip left).mapM fun ((s, first), r) => do
    if s.signed then addKnown (sum card < c, j < s.chunks, i < chunk;
      r.coef * r.eq 0 card * r.eq 1 j * r.eq 2 i * (128 * s.w 15 - sum d < 16; 128 * s.w d))
    let form ← digitForm s.digits s.w
    pure fun card j1 plane : Ix => sum j < s.chunks; same j1 (first + j) * r.coef * r.eq 0 card * r.eq 1 j * form [plane]
  let θ ← define "theta" (arr card < c, j1 < x.table.J1, plane < 256; total (parts.map (· card j1 plane)))
  x.claim (θ [·, ·, ·]) (← eqArray onPlace 1024) (← eqArray onLane 32)
end Readable
