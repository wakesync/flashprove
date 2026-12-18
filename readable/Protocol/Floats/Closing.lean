-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constraint over p that closes a late claim (spec/PROTOCOL.md, section 8, steps 4 and 5). -/
import Protocol.Floats.Advice
namespace Readable
open KL List

/-- A committed integer has 8 words of 72 bits on each card. key is its sheet's. -/
structure Number where (sheet : Sheet) (key place : ℕ)
def Number.words (x : Number) (c : ℕ) : Secret :=
  { Secret.part { key := x.key / 2 * 2, shape := [c, 0] } (8 * x.place) [8] with stop := 8 * x.place + 8 }
/-- An empty range holds its sheet, until it returns and its range is claimed. -/
def Number.wait (x : Number) (c : ℕ) : O Unit := bound x.sheet { x.words c with shape := [c, 0] } 73
def Number.wake (x : Number) (c : ℕ) : O Unit := do
  let y := x.words c
  let ([z], others) := (← get).bounded.partition fun z =>
    z.bits.isNone ∧ (z.numbers.key, z.numbers.stop, z.numbers.shape) = (y.key, y.stop, [c, 0]) | throw "no such number"
  modify ({ · with bounded := others ++ [{ z with numbers := y.part 0 [8, 1], width := 73 }] })
/-- A tensor of a commitment, the bits of its entries (0 for bf16 numbers), and whether its first axis is the card. -/
structure Weighed where (commitment part bits : ℕ) (byCard : Bool)
/-- What a late claim comes down to: the sum of these terms with residues a and b is phi modulo q. -/
structure LateSum where
  (q phi : Leaf) (sheet : Sheet)
  /-- a(card, j1, j2, row) b(place, lane) x bits, by b; a b x weights; a(0, (card, word)) x words. -/
  (tables : List (Leaf × List (Table × Leaf))) (weights : List (Weighed × Leaf × Leaf)) (numbers : List (Leaf × Number))
  returned : List Number
  /-- Of the chain (Protocol/Chain): a(card, row, i) b(place) x integers up to this size, which the caller of close takes;
  and the tables whose weights get a second page, as they stay open for long. -/
  (cells : List (Leaf × Leaf × ℕ) := []) (held : List ℕ := [])
  /-- The integers on cells, or the words of the chain's numbers. -/
  unseen : Unseen := {}
/-- A claim with advised weights on something small that stays open rides the next opening's sum-check, which unmasks it.
It is on a table, on weights, on numbers, or on an array that the cards share. -/
structure Rider where
  (summand : Summand) (onto : Table ⊕ Weighed × Option Arr ⊕ List Number ⊕ Secret)
/-- Claims what the sum-check left. -/
def Rider.rest (x : Rider) (r : Reduced) : F Unit := do
  let c ← cards; let n := x.summand.dims[1]!.size
  match x.onto with
  | .inl t =>
    claim (← rowValues t (r.eq 2) (r.eq 5)) fun y =>
      .overAll [c, t.J1, t.J2, t.rows] fun i => r.coef * product ([0, 1, 3, 4].zipWith r.eq i) * y i
  | .inr (.inl (w, onLimb)) =>
    claimRows w.commitment w.part (arr card < c, i < n; r.coef * r.eq 0 card * r.eq 1 i)
      (arr j < x.summand.dims[2]!.size; r.eq 2 j) onLimb
  | .inr (.inr (.inl numbers)) =>
    numbers.zipIdx.forM fun (y, k) => claim (y.words c) fun y =>
      sum card < c, word < 8; r.coef * r.eq 0 card * r.eq 1 (↑(8 * k) + word) * y [card, word]
  | .inr (.inr (.inr U)) => claim U fun u => sum card < c, i < n; r.coef * r.eq 0 card * r.eq 1 i * u [n * card + i]
def Rider.frame (x : Rider) : List ℕ := match x.onto with | .inl t => [t.id, t.J1, t.A, t.J2, t.rows] | .inr _ => []
/-- Riders on one table end at one point, so their claims become one. -/
def joinRider (x : Rider × Reduced) (later : List (Rider × Reduced)) : List (Rider × Reduced) :=
  let (alike, others) := later.partition (x.1.frame ≠ [] ∧ ·.1.frame = x.1.frame)
  (x.1, { x.2 with coefs := [total ((x :: alike).map (·.2.coef))] }) :: others
def restAll (riders : List Rider) (left : List Reduced) : F Unit :=
  ((riders.zip left).foldr joinRider []).forM fun x => x.1.rest x.2
def small (entries : ℕ) : Bool := entries ≤ 2 ^ 21
def lateRows (t : Table) (weight : Ix → Ix → Ex) : S Secret := do
  let x := { ← t.newRowValues 1 1 with weight, late := true }; keep t x; pure x.z
def claimTable (t : Table) (a b : Ix → Ex) (rides : Bool) : F (List Rider) := do
  let c ← cards; let shape := [c, t.J1, t.J2, t.rows]; let θ (i : List Ix) := a (digits (i.zip shape))
  unless rides do
    claim (← lateRows t fun place lane => b (32 * place + lane)) fun z => .overAll shape fun i => θ i * z i
    return []
  pure [⟨{ dims := stacked [c, t.J1, t.A, t.J2, t.rows, 32], byCard := true, unknown := [(range 6, 1)]
           known := [([0, 1, 3, 4], θ), ([2, 5], fun i => b (32 * i[0]! + i[1]!))] }, .inl t⟩]
def claimWeights (x : Weighed) (a b : Arr) (onLimb : Option Arr) (rides : Bool) : F (List Rider) := do
  unless rides do claimRows x.commitment x.part a b onLimb; return []
  let a ← define "weights on rows" a; let b ← define "weights on columns" b
  pure [⟨{ dims := stacked (a.shape ++ b.shape), byCard := true, known := [([0, 1], a), ([2], b)], unknown := [(range 3, 1)] },
    .inr (.inl (x, onLimb))⟩]
/-- A section and one of its runs. The sections: words of the b and of the a, signed and then plain bytes of the a and of the b,
and the second page's words. -/
abbrev RunAt := ℕ × ℕ
def layIn (k : ℕ) (x : Leaf) (held : Held) (key : Option ℕ := none) : StateT (List Section) P RunAt := do
  let (i, s) ← (← get)[k]!.take x held key; modify (·.set k s); pure (k, i)
/-- Where the a and b of tables, weights and cells lie, the first number's run, and phi. -/
structure Spots where (tables weights cells : List (RunAt × RunAt)) (numbers : ℕ) (phi : RunAt)
def primeDigits (q : Leaf) : W Leaf := digitsOf (arr ; q.reading 1 [0]) 32

namespace LateSum
variable (x : LateSum) (c : ℕ) (lasting : List ℕ)
def claims : List (Table × Leaf × Leaf) := x.tables.flatMap fun (b, l) => l.map fun (t, a) => (t, a, b)
def entries (w : Weighed × Leaf × Leaf) : ℕ := w.2.1.shape.prod / c * w.2.2.shape.prod
def tableRides (t : Table) : Bool := t.id ∈ lasting && small (32 * t.places * t.rows)
def weightRides (w : Weighed × Leaf × Leaf) : Bool := w.1.commitment ∈ lasting && small (entries c w)
/-- A bound on the coefficients: limbs are under 2 ^ 71, and integer weights are the safeguards' words. -/
def most : ℕ :=
  c * ((x.claims.map fun t : Table × _ => 4 * 2 ^ 64 * (32 * t.1.places * t.1.rows)) ++ x.weights.map fun w : Weighed × _ =>
    (if w.1.bits = 0 then 32 * 128 ^ 2 * 2 ^ 71 else 4 * 2 ^ 64 * (128 * 257)) * entries c w).sum +
    2 ^ 32 * (8 * c * x.numbers.length + 16) * 256 ^ 9 +
    (x.cells.map fun (a, b, size) => 16 * 255 ^ 2 * size * a.shape.prod * b.shape.prod).sum
def width : ℕ := (x.most c / 255).size + 1
def lay : StateT (List Section) P Spots := do
  let tables ← x.tables.zipIdx.flatMapM fun ((b, l), key) => l.mapM fun (t, a) => do
    let k := if t.id ∈ x.held then 6 else 0; let b ← layIn k b .turns key; return (← layIn (k + 1) a (.own t.rows), b)
  let weights ← x.weights.mapM fun (y, a, b) => return (
    ← layIn (if y.bits = 0 then 2 else 1) a (if y.byCard then .own (a.shape.prod / c) else .runs),
    ← layIn (if y.bits = 0 then 3 else 0) b .turns)
  let (numbers, s) := (← get)[1]!.lay (x.numbers.map (·.1)) .runs 1 8; modify (·.set 1 s)
  let phi ← layIn 1 x.phi .turns
  return ⟨tables, weights, ← x.cells.mapM fun (a, b, _) =>
    return (← layIn 4 a (.own a.shape.getLast!), ← layIn 5 b .turns (some 0)), numbers, phi⟩
def onNumbers (s : Section) (first : Run) : Rider :=
  ⟨.dense (arr card < c, i < 8 * x.numbers.length; s.spelled [card, first.place 0 i]), .inr (.inr (.inl (x.numbers.map (·.2))))⟩
/-- All terms, and minus phi, with spelled residues. Returns also the weights on cells. -/
def spell (onB : Leaf) (spots : Spots) (sections : List Section) : F (List Rider × List ((Ix → Ex) × (Ix → Ex))) := do
  let all ← sections.mapM (m := P) (·.parts); let at' (p : RunAt) := (all[p.1]!)[p.2]!
  let onTables ← (x.claims.zip spots.tables).flatMapM fun ((t, _), a, b) =>
    claimTable t (at' a) (at' b) (tableRides lasting t)
  let onWeights ← (x.weights.zip spots.weights).flatMapM fun (w, a, b) => let n := w.2.1.shape.prod / c
    claimWeights w.1 (arr card < c, i < n; at' a (n * card + i)) (arr i < w.2.2.shape.prod; at' b i)
      (if w.1.bits = 0 then some (arr limb < 4; onB [8 * limb]) else none) (weightRides c lasting w)
  addKnown (-at' spots.phi 0)
  pure (onTables ++ onWeights ++ (x.numbers.take 1).map fun _ => x.onNumbers c sections[1]! sections[1]!.runs[spots.numbers]!,
    spots.cells.map (.map at' at'))
/-- Room for k and the carries. -/
def room : O (Secret × Secret) := do
  require (x.most c + 257 * 2 ^ (x.width c - 1) < 2 ^ 127 ∧ x.weights.all (·.1.bits ≤ 16) ∧ c ∣ 8)
    "a coefficient could wrap"
  let k ← x.sheet.add [8 / c, 1]; hint "quotient" (x, k)
  let carries ← x.sheet.add [80 / c, 1]; hint "carries" (x, carries); pure (k, carries)
/-- Draws X, adds -q k - (256 - X) carries, and returns the powers of X with and without the coin, which goes with each
term's first factor. -/
def atPoint (k carries : Secret) : P (Leaf × Leaf) := do
  let X ← drawPoint; newWork (← parameters).work
  let coin ← coins 1 (apart := true)
  let onA ← define "powers" (arr j < 81; coin * X.power j [1]); let onB ← define "powers" (arr j < 81; X.power j [1])
  let digits ← primeDigits x.q
  let q ← feed (← define "spelled q" (arr ; sum d < 4; onA [4 * d] * digits [d]))
  claim k fun k => -sum card < c, i < 8 / c; q [] * onB [9 * (8 / c * card + i)] * k [card, i, 0]
  claim carries fun y => sum card < c, i < 80 / c; (onA [1 + 80 / c * card + i] - 256 * onA [80 / c * card + i]) * y [card, i, 0]
  pure (onA, onB)
/-- Root B is committed with k and the carries. -/
def identity (k carries : Secret) : O (Leaf × Leaf) := do
  if (← get).pool.isNone then x.sheet.addPool (← parameters).pool
  x.sheet.commit
  for y in k :: carries :: (x.numbers.map (·.2) ++ x.returned).map (·.words c) do fixed y
  for y in x.returned do y.wake c
  for (_, y) in x.numbers do if y.sheet == x.sheet then y.wait c
  bound x.sheet k 73; bound x.sheet carries (x.width c)
  x.atPoint c k carries
/-- Lays the residues, adds the terms, and makes the pages. -/
def advise (onA onB : Leaf) (ids : ℕ × ℕ) : F (List Page × List Rider × List ((Ix → Ex) × (Ix → Ex))) := do
  let words := [(4, onB), (4, onA)]; let bytes := [(16, onA), (16, onB)]
  let (spots, sections) ← (x.lay c).run <| (words ++ bytes ++ bytes ++ words).mapIdx fun i (digits, powers) =>
    { digits, signed := i / 2 = 1, powers }
  let sections ← sections.mapM (m := P) (·.advise); let left ← x.spell c lasting onB spots sections
  let page (sections : List Section) (id due : ℕ) (weighed awaited : List ℕ) : Page :=
    let sections := sections.filter (·.size > 0); let J1 := (sections.map (·.chunks)).sum
    let table := { id, name := "late advice", J1, A := 1024, J2 := 2, slots := 1, width := 128, hashed := true }
    { q := x.q, sections, due, weighed, awaited, table }
  let (held, weighed) := (((x.tables.flatMap (·.2)).filter (!tableRides lasting ·.1)).map (·.1.id)).partition (· ∈ x.held)
  let awaited := (x.weights.filter (!weightRides c lasting ·)).map (·.1.commitment)
  pure (page (sections.take 6) ids.1 ((← getThe Stages).begun + 3) weighed awaited ::
    (held.take 1).map fun _ => page (sections.drop 6) ids.2 (2 ^ 64) held [], left)
/-- **Steps 4 and 5.** The claim reads: the sum is phi + q k in the integers. Spelled in digits, both sides are polynomials that
differ by (256 - X) times the carries. All words get ranges so short that no coefficient wraps, and the identity is batched in
at a point X. Its spelled residues are advice. meanwhile runs ahead of root B. -/
def close (meanwhile : F Unit) : F (List Page × List Rider × List ((Ix → Ex) × (Ix → Ex))) := do
  let c ← cards; let (k, carries) ← x.room c
  meanwhile
  let (onA, onB) ← x.identity c k carries
  x.advise c lasting onA onB (← fresh, ← fresh)
end LateSum

/-- One sum-check for these pages. -/
def joinPages (pages : List Page) (riders : List (F Unit)) : F Unit := do
  unless pages.isEmpty do pushAdvised
  let summands ← pages.mapM (·.join)
  let left ← if pages.isEmpty then pure [] else do hint "pages" pages; (·.left) <$> move summands.flatten
  for step in riders do step
  for (x, own) in pages.zip ((summands.map length).splitLengths left) do x.claimSpelled own
/-- An old page doesn't wait for the sheet of u: a sum-check over (card, block, i) unmasks its weights at once. -/
def hurry (f : Folded) (t : Placed) (w : LeftOnU) : O Unit := do
  let c ← cards; let run := block / c; let early ← define "weights on a" w.early
  hint "hurry" (f, t, w)
  let [r] := (← move [.dense (arr card < c, b < t.blocks, i < run;
    sum a < t.A; same a (block * b + run * card + i) * early [a])]).left | throw "hurry"
  claim f.u fun u => sum side < f.sides, j1 < t.J1, j2 < t.J2, card < c, b < t.blocks, i < run;
    r.coef * r.eq 0 card * r.eq 1 b * r.eq 2 i * w.onChunk side j1 j2 * u [card, side, t.blockAt j1 j2 b, i]
end Readable
