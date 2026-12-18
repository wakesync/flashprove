-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What open oracles add to the running claim, what they owe, and what is known of them. -/
import Direct.Logic
import Direct.Twins.Last
import KL.FoldLuck
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open KL hiding State
open Finset Direct
variable [Setting] (μ : Meanings)
abbrev Direct.cardCount := Setting.parameters.cards
local notation "c" => cardCount
local notation "pt" => Setting.ground.pt
/-- Its entries are entries of the whole. Then terms on it are linear, and squares are squares. -/
def Direct.SecretV.Picks (x : SecretV) : Prop := ∃ ι : List ℕ → List ℕ, ∀ y l, x.entry y l = y (ι l)
/-- On each card, the entries of this shape lie ahead of the stop. -/
def Direct.SecretV.Stops (x : SecretV) (shape : List ℕ) : Prop := ∀ card l, InBox l shape → Under x.stop (x.entry · (card :: l))
def Direct.SecretV.Linear (x : SecretV) : Prop := IsLinearMap F x.entry

namespace Oracle.V
variable (o : Oracle.V)
def rowsWord : Values := o.word.word
/-- What oracles mean: for soundness what is decoded, and then luck counts; for completeness the prover's rows. -/
class _root_.Readable.Direct.Decoding where
  (value : Oracle.V → Values) (good : Oracle.V → ℕ → Prop) (lucky : Prop)
instance (priority := low) _root_.Readable.Direct.decoded : Decoding :=
  ⟨fun o => valueF pt o.rowsWord o.answers o.points o.rows o.code.decoded,
   fun o row => ∃ u, rowF pt u o.rowsWord o.answers o.points row o.code.decoded, True⟩
end Oracle.V
variable [Decoding]
open Decoding (lucky)
namespace Oracle.V
variable (o : Oracle.V)
/-- The committed rows on (column, row). -/
abbrev value : Values := Decoding.value o
abbrev Good (row : ℕ) : Prop := Decoding.good o row
structure Fine : Prop where
  word : o.word.n = o.code.n ∧ o.word.rows = o.rows ∧ o.answers.shape = [o.code.points, o.rows]
  code : o.code.decoded.johnson ∧ o.code.padStart ≤ o.code.randomness ∧ 2 ≤ o.code.points
  outside : lucky → outsideF pt o.rowsWord o.points o.rows o.code.decoded
  ready : lucky → 2 < o.code.points → lapsF pt o.points o.code.points o.code.decoded [] [(o.code.lap o.rows, o.rowsWord)]
variable (blocks : List Block.V) (folds : ℕ)
/-- Fold f of numbers by row. -/
def _root_.Readable.Direct.foldOf (blocks : List Block.V) (f : ℕ) (x : ℕ → F) : F :=
  (blocks.map fun b => ∑ j ∈ range b.count, b.coins (b.count * f + j) * x (b.first + j)).sum
/-- w on (column, fold) agrees with the folded word at position i. -/
def Agrees (w : Values) (i : ℕ) : Prop :=
  ∀ f < folds, evalF (w [·, f]) o.code.decoded.len (pt i) = foldOf blocks f (o.rowsWord [i, ·])
def Near (w : Values) : Prop := ∃ B : Finset ℕ, #B ≤ o.code.tested ∧ ∀ i < o.code.n, i ∉ B → o.Agrees blocks folds w i
def Answers (rest : Option Values) (w : Values) : Prop := ∀ z < o.code.points, ∀ f < folds,
  pastF (w [·, f]) o.code.padStart o.code.decoded.len (o.points [z]) = foldOf blocks f (o.answers [z, ·]) ∧
  ∀ a ∈ rest, evalF (w [·, f]) o.code.padStart (o.points [z]) = foldOf blocks f (a [z, ·])
/-- The luck of the row weights: what passes the test is the fold of the values, and the rows are good. -/
def Unfolds (rest : Option Values) : Prop := ∀ w, o.Near blocks folds w → o.Answers blocks folds rest w →
  (∀ b ∈ blocks, ∀ j < b.count, o.Good (b.first + j)) ∧
  ∀ f < folds, ∀ e < o.code.decoded.len, o.code.padStart ≤ e → w [e, f] = foldOf blocks f (o.value [e, ·])
/-- The columns are those at places q ↦ place q. -/
def Opened (x : Columns.V) (place : ℕ → ℕ) : Prop := x.values.shape = [o.code.t, o.rows] ∧ ∀ q < o.code.t, place q < o.code.n ∧
  (∀ i, x.positions [q, i] = if i = place q then 1 else 0) ∧ (∀ row < o.rows, x.values [q, row] = o.rowsWord [place q, row]) ∧
  ∀ e, x.power e q = pt (place q) ^ e
/-- Entry i of a card's share of a row, where the shares are interleaved. -/
def share (card row i : ℕ) : F := o.value [o.code.randomness + c * i + card, row]
end Oracle.V

/-- With the answers of a last oracle. -/
def SheetState.V.answered (y : SheetState.V) : Oracle.V := if y.last then { y.oracle with answers := { toArrV := y.answers.toArrV } } else y.oracle
def SheetState.V.value (y : SheetState.V) : Values := fun l => let card := l[0]!; let i := l[1]!
  if l.Forall₂ (· < ·) [c, y.size] then
    if y.last then y.answered.value [y.oracle.code.randomness + i, card] else y.oracle.share card (i / y.columns) (i % y.columns) else 0
structure SheetState.V.Fine (y : SheetState.V) (s : State) : Prop where
  all : y.all.entry = id ∧ y.all.shape = [c, 0] ∧ Even y.all.key ∧ y.all.key < 2 * s.count
  dealt : ∀ q ∈ y.dealt, q.1.Picks ∧ q.1.key = y.all.key ∧ q.2.entry = id ∧ Even q.2.key ∧ q.2.key < 2 * s.count ∧
    ∃ n, q.1.shape = [c, n] ∧ q.2.shape = [c * n] ∧ (s.Fixed y.all.key → s.Fixed q.2.key ∧
      μ q.2.key = fun l => if l.Forall₂ (· < ·) [c * n] then q.1.at μ 1 [l[0]! / n, l[0]! % n] else 0)
  last : y.last → s.Fixed y.all.key
  committed : s.Fixed y.all.key → y.answered.Fine ∧ y.oracle.rows ≠ 0 ∧ μ y.all.key = y.value ∧ if y.last
    then y.oracle.code.length = y.size ∧ 3 * c ≤ y.oracle.rows ∧ y.oracle.code.points = 2
    else y.oracle.code.length = c * y.columns ∧ y.size = y.oracle.rows * y.columns
/-- Words mean μ w.key, on (card, place, word). -/
def Words.value (w : Words) (o : Oracle.V) : Values := fun l =>
  o.share l[0]! (l[1]! / w.run) (w.first + w.width * (l[1]! % w.run) + l[2]!)
def WordTerm.V.worth (t : WordTerm.V) (w : Words) : F := ∑ card ∈ range c, ∑ p ∈ range (w.rows * w.run), ∑ j ∈ range w.width,
  t.onPlace ([card].take (t.onPlace.shape.length - 1) ++ [p]) * t.onCard.elim 1 (· [card]) * t.onWord [j] * μ w.key [card, p, j]

namespace Opening.V
variable (x : Opening.V)
def rowValue (row : ℕ) : F := ∑ card ∈ range c, x.onCard card * x.b (x.oracle.share card row)
def worth : F := (x.onRows.map fun q => ∑ row ∈ range q.1, q.2 row * x.rowValue row).sum
def gap (row : ℕ) : F := x.rowValue row - ∑ card ∈ range c, x.onCard card * x.values.at μ 1 [card, row]
def Valued : Prop := ∀ row < x.oracle.rows, x.gap μ row = 0
def blocks : List Block.V := [⟨0, x.oracle.rows, x.mix⟩]
/-- b is a weighted sum over a card's share. -/
structure Fine : Prop where
  oracle : x.oracle.Fine ∧ c ∣ x.oracle.code.length ∧ (2 < x.oracle.code.points ↔ Setting.parameters.folds = 1)
  values : x.values.Picks ∧ Even x.values.key ∧ (∀ a ∈ x.rest, a.Linear ∧ a.key = x.values.key) ∧ (x.rest.isNone ↔ Setting.parameters.folds = 2)
  b : ∃ g : ℕ → F, ∀ e, x.b e = ∑ i ∈ range (x.oracle.code.length / c), g i * e i
  rows : ∀ q ∈ x.onRows, q.1 ≤ x.oracle.rows
structure Mixed : Prop where
  folded : x.folded.Linear ∧ Even x.folded.key
  unfolds : lucky → x.oracle.Unfolds x.blocks Setting.parameters.folds (x.rest.map (·.at μ))
  batched : lucky → (∀ f < Setting.parameters.folds, foldOf x.blocks f (x.gap μ) = 0) → x.Valued μ
end Opening.V

def Tie.V.gap (x : Tie.V) (o : Oracle.V) (z row : ℕ) : F := x.answers [z, row] -
  (∑ e ∈ range x.pads.width, x.points [z] ^ (o.code.padStart + e) * μ x.pads.key [row % c, row / c, e] +
   ∑ i ∈ range o.code.length, x.points [z] ^ (o.code.randomness + i) * o.value [o.code.randomness + i, row])
namespace Stack.V
variable (z : Stack.V)
/-- Entry i of limb l in a card's run of a row. -/
def entry (card l i row : ℕ) : F := let n := z.oracle.code.length / c; z.oracle.value [z.oracle.code.randomness + n * card + n / z.limbs * l + i, row]
def rowValue (row : ℕ) : F := ∑ card ∈ range c, ∑ l ∈ range z.limbs, ∑ j ∈ range (z.oracle.code.length / (c * z.limbs * z.width)),
  ∑ e ∈ range z.width, z.onRun card j * z.onLimb l * z.onWord e * z.entry card l (z.width * j + e) row
def worth : F := z.onFold.elim 0 (fun onFold => ∑ f ∈ range 2, onFold f * foldOf z.blocks f z.rowValue) +
  (z.promised.map fun q => ∑ card ∈ range c, ∑ row ∈ range q.1.rows, q.2.2 [q.1.rows * card + row] * z.rowValue (q.1.first + c * row + card)).sum
/-- Entry e of a part on a card, in limb l. -/
def read (place : ℕ × ℕ × ℕ × List (ℕ × ℕ)) (part card l e : ℕ) : F :=
  let columns := place.2.2.2[part]!.2; let r := ((place.2.2.2.take part).map (·.1)).sum + e / columns
  z.entry card l (e % columns) (place.2.1 + c * (r % place.2.2.1) + r / place.2.2.1)
/-- The row is near the code, and the copy's answers are right. -/
def Right (tie : Option Tie.V) (row : ℕ) : Prop :=
  z.oracle.Good row ∧ (0 < z.oracle.code.randomness → ∀ x ∈ tie, ∀ p < 2, x.gap μ z.oracle p row = 0)
def Owes (tie : Option Tie.V) : Prop :=
  (∀ q ∈ z.valued, ∀ card < c, ∀ row < q.1.rows, q.2.at μ 1 [card, row] = z.rowValue (q.1.first + c * row + card)) ∧
  (∀ a ∈ z.share, ∀ f < 2, ∑ card ∈ range a.shape[0]!, a.at μ 1 [card, f] = foldOf z.blocks f z.rowValue) ∧
  (!z.tested → ∀ row < z.oracle.rows, z.Right μ tie row)
structure Fine (tie : Option Tie.V) (s : State) : Prop where
  oracle : z.oracle.rows ≠ 0 → z.oracle.Fine ∧ z.oracle.code.points = 2 ∧ c * z.limbs * z.width ∣ z.oracle.code.length ∧
    c ∣ z.oracle.code.randomness ∧ z.width = 2 ^ log2 z.width
  values : (∀ x ∈ z.valued.map (·.2) ++ z.share.toList, x.Picks ∧ Even x.key ∧ s.Fixed x.key) ∧ ∀ q ∈ z.promised, q.2.1.Picks ∧ Even q.2.1.key
  blocks : (∀ b ∈ z.blocks, b.first + b.count ≤ z.oracle.rows) ∧ (z.blocks ≠ [] → (lucky → z.oracle.Unfolds z.blocks 2 none) ∧ z.onFold.isSome)
  tied : lucky → ∀ x ∈ tie, (∀ p < 2, foldOf z.blocks 0 (x.gap μ z.oracle p) = 0) → ∀ b ∈ z.blocks, ∀ j < b.count, ∀ p < 2, x.gap μ z.oracle p (b.first + j) = 0
  live : lucky → (∀ g ∈ z.onFold, z.share.isNone → ∃ f < 2, g f ≠ 0) ∧ (z.onFold.isSome ∨ z.valued.length + z.promised.length ≠ 0 →
    (∃ l < z.limbs, z.onLimb l ≠ 0) ∧ (∃ e < z.width, z.onWord e ≠ 0) ∧
    ∃ card < c, ∃ j < z.oracle.code.length / (c * z.limbs * z.width), z.onRun card j ≠ 0)
  shared : z.share.isSome → z.onFold = some 0
  laid : ∀ q ∈ z.laid, q.2.Picks ∧ Even q.2.key ∧ q.2.shape = [c, 2, z.oracle.code.length / c] ∧
    ∃ a : SecretV, a.Picks ∧ a.shape = [c, 2, z.oracle.code.randomness / c] ∧ q.1 = foldedRows.V z.oracle.code q.2 a false
end Stack.V
def RowClaim.V.worth (x : RowClaim.V) (z : Stack.V) : F := ∑ card ∈ range c, ∑ line ∈ range x.a.shape[1]!, ∑ i ∈ range (Arr.size.V x.b),
  ∑ l ∈ range z.limbs, x.a [card, line] * x.b [i] * x.onLimb l * z.read x.place x.tensor.part card l (x.tensor.first + Arr.size.V x.b * line + i)
/-- The committed matrix, on (column behind the randomness, row). -/
def Direct.stackRows (z : Stack.V) (l : List ℕ) : F := z.oracle.value ((z.oracle.code.randomness + l.headD 0) :: l.tail)
/-- Its tiles can be opened. -/
def Kept.V.Tame (k : Kept.V) : Prop := Tiles.Fits (Kept.tiles.V k) ∧ ∀ x ∈ k.tiling.getD [], x.Padded
theorem Kept.V.tame {k : Kept.V} (h : k.tiling.isNone) : k.Tame := by simp [Tame, Tiles.Fits, Kept.tiles.V, Option.isNone_iff_eq_none.1 h]
def Bounded.V.Holds (z : Bounded.V) : Prop := ∀ l : List ℕ, l.Forall₂ (· < ·) z.numbers.shape →
  ∃ n : ℤ, -2 ^ (z.width - 1) ≤ n ∧ n < 2 ^ z.width - 2 ^ (z.width - 1) ∧ z.numbers.at μ 1 l = n

namespace Oracles.V
variable (o : Oracles.V) (s : State)
def worth : F := (o.openWords.map fun q => (q.2.map fun w => (o.words[w.number]!.1.toList.map (·.worth μ w)).sum).sum).sum +
  (o.promised.map (·.worth)).sum + (o.stack.toList.map (·.worth)).sum + (o.rowClaims.map fun x => x.worth o.stack[x.place.1]!).sum +
  (o.tileClaims.map fun x => x.worth (stackRows o.stack[x.place.1]!)).sum
structure Owes : Prop where
  valued : ∀ x ∈ o.valued ++ o.folded, x.Valued μ
  stack : ∀ z ∈ o.stack, z.Owes μ o.tie
  bounded : ∀ z ∈ o.bounded, s.Fixed z.numbers.key → z.Holds μ
/-- **The claim of this layer**, with a rider r for the layers above. -/
def Holds (r : F) : Prop := s.worth μ + o.worth μ + r = 0 ∧ o.Owes μ s
structure Fine : Prop where
  state : s.Fine ∧ 0 < c ∧ Setting.parameters.folds ∈ [1, 2]
  pending : ∀ k ∈ s.pending, Even k ∧ k < 2 * s.count
  sheets : (∀ y ∈ o.sheets, y.Fine μ s) ∧ ∀ x ∈ o.openSheets, ∃ y ∈ o.sheets[x.number]?, s.Fixed y.all.key ∧ !y.last ∧
    (2 < y.oracle.code.points ↔ Setting.parameters.folds = 1)
  apart : (o.sheets.toList.flatMap fun y => y.all.key :: y.dealt.map (·.2.key)).Nodup
  pools : ∀ x ∈ o.pool.toList ++ o.spare.toList, x.masks.Picks ∧ Even x.masks.key ∧ x.masks.shape.length = 1
  words : (o.openWords.flatMap (·.2.map (·.number))).Nodup ∧ ∀ q ∈ o.openWords, q.1.Fine ∧ c ∣ q.1.code.length ∧
    (2 < q.1.code.points ↔ Setting.parameters.folds = 1) ∧ ∀ w ∈ q.2, w.number < o.words.size ∧ w.rows = q.1.rows ∧ Even w.key ∧
      s.Fixed w.key ∧ μ w.key = w.value q.1 ∧ c * (w.first + w.width * w.run) ≤ q.1.code.length ∧
      ∀ t ∈ o.words[w.number]!.1, t.onPlace.shape.length ∈ [1, 2]
  openings : (∀ x ∈ o.promised ++ o.valued ++ o.folded, x.Fine) ∧ (∀ x ∈ o.promised ++ o.valued, x.columns.isNone) ∧
    (∀ x ∈ o.valued ++ o.folded, s.Fixed x.values.key) ∧ ∀ x ∈ o.folded, x.Mixed μ
  /-- The luck of the positions, for all opened oracles together. -/
  opened : lucky → ∃ place : Opening.V → ℕ → ℕ, let all := o.folded.filter (·.columns.isSome); let folds := Setting.parameters.folds
    (∀ x ∈ all, s.Fixed x.folded.key ∧ ∀ y ∈ x.columns, x.oracle.Opened y (place x)) ∧
    ((∀ x ∈ all, ∀ q < x.oracle.code.t, x.oracle.Agrees x.blocks folds (x.folded.at μ) (place x q)) →
      ∀ x ∈ all, x.oracle.Near x.blocks folds (x.folded.at μ))
  stack : (∀ z ∈ o.stack, z.Fine μ o.tie s ∧ (z.tested → o.ending)) ∧ ∀ x ∈ o.tie, Even x.pads.key ∧ s.Fixed x.pads.key
  named : (∀ x ∈ o.promised, x.values.key < 2 * s.count) ∧ ∀ z ∈ o.stack, ∀ q ∈ z.promised, q.2.1.key < 2 * s.count
  claims : (∀ k ∈ o.closing, k.Tame) ∧ ∀ x ∈ o.tileClaims, x.Fits
  bounded : ∀ z ∈ o.bounded, z.numbers.Linear ∧ Even z.numbers.key ∧ z.numbers.key < 2 * s.count ∧ 2 ^ z.width < prime ∧ ∀ b ∈ z.bits, b.Picks ∧ Even b.key ∧ b.Stops (z.numbers.shape.tail ++ [z.width])
/-- A later state: what was fixed stays, and so do the stacks' oracles, the tie and the sheets' keys. -/
structure Later (μ' : Meanings) (o' : Oracles.V) (s' : State) : Prop where
  keeps : Keeps μ s μ' s'
  odd : ∀ key, Odd key → μ' key = μ key
  stack : o'.stack.map (fun z => (z.oracle, z.width, z.limbs)) = o.stack.map fun z => (z.oracle, z.width, z.limbs)
  tie : o.tie.isSome → o'.tie = o.tie
  sheets : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∃ y' ∈ o'.sheets[i]?, y'.all = y.all ∧ y'.maskedWeights = y.maskedWeights ∧ y'.grain = y.grain
end Oracles.V

/-- **The form of a lemma on O.** The claim had the rider r + taken and now has r + left; gained follows from the new claim. -/
def Direct.Spec {β} (m : StateT Oracles.V V β) (μ : Meanings) (o : Oracles.V) (s : State) (taken : F)
    (left : β → Meanings → F) (facts : β → Meanings → Oracles.V → State → Prop) (gained : β → Meanings → Prop := fun _ _ => True) : Prop :=
  ∀ r, o.Fine μ s → wpS m o s fun b o' s' => ∃ μ', o.Later μ s μ' o' s' ∧ o'.Fine μ' s' ∧ facts b μ' o' s' ∧
    (o'.Holds μ' s' (r + left b μ') → o.Holds μ s (r + taken) ∧ gained b μ')
/-- The same for steps without messages and luck, in both directions. -/
def Direct.Exact [Judge] {β} (m : StateT Oracles.V V β) (o : Oracles.V) (s : State) (taken : [Decoding] → Meanings → F)
    (left : [Decoding] → β → Meanings → F) (facts : β → Oracles.V → State → Prop) : Prop :=
  ∀ [Decoding] μ₀, o.Fine μ₀ s → wpS m o s fun b o' s' => ∀ [Decoding] μ, o.Fine μ s → o.Later μ s μ o' s' ∧ o'.Fine μ s' ∧ facts b o' s' ∧
    ∀ r, (o'.Holds μ s' (r + left b μ) ↔ o.Holds μ s (r + taken μ))
theorem Direct.Exact.spec {β} {m : StateT Oracles.V V β} {o s} {taken : [Decoding] → _} {left : [Decoding] → _} {facts} (h : Exact m o s @taken @left facts) :
    Spec m μ o s (taken μ) left fun b μ' o' s' => μ' = μ ∧ facts b o' s' :=
  fun r fine => wp_mono (h μ fine) fun _ _ q => let ⟨a, b, d, e⟩ := q μ fine; ⟨μ, a, b, ⟨rfl, d⟩, fun g => ⟨(e r).1 g, trivial⟩⟩
namespace Direct
variable {μ μ' μ'' : Meanings} {o o' o'' : Oracles.V} {s s' s'' : State}
theorem later_refl : o.Later μ s μ o s := ⟨.refl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ y h => ⟨y, h, rfl, rfl, rfl⟩⟩
theorem later_trans (a : o.Later μ s μ' o' s') (b : o'.Later μ' s' μ'' o'' s'') : o.Later μ s μ'' o'' s'' :=
  ⟨a.keeps.trans b.keeps, fun k h => (b.odd k h).trans (a.odd k h), b.stack.trans a.stack,
    fun h => (b.tie (a.tie h ▸ h)).trans (a.tie h), fun i y h =>
      let ⟨y', h', u⟩ := a.sheets i y h; let ⟨y'', h'', v⟩ := b.sheets i y' h'; ⟨y'', h'', v.1.trans u.1, v.2.1.trans u.2.1, v.2.2.trans u.2.2⟩⟩
/-- Only fields that Later doesn't read have changed. -/
theorem later_of (k : Keeps μ s μ s') (a : o'.stack = o.stack := by rfl) (b : o'.tie = o.tie := by rfl) (d : o'.sheets = o.sheets := by rfl) :
    o.Later μ s μ o' s' := ⟨k, fun _ _ => rfl, a ▸ rfl, fun _ => b, fun _ y h => ⟨y, d ▸ h, rfl, rfl, rfl⟩⟩

/-! Frames. For the same μ and s, «{ h with field := .. }» gives Fine and Owes of a state in which few fields differ. -/
/-- What this layer reads of meanings and state stays. -/
structure Stays (μ : Meanings) (s : State) (μ' : Meanings) (s' : State) : Prop where
  count : s.count ≤ s'.count
  keeps : ∀ key, Even key → s.Fixed key → s'.Fixed key ∧ μ' key = μ key
variable (K : Stays μ s μ' s')
include K
theorem Stays.at {x : SecretV} (e : Even x.key) (m : s.Fixed x.key) (n) : x.at μ' n = x.at μ n := by rw [SecretV.at, (K.keeps _ e m).2]; rfl
theorem Stays.named {k} (h : k < 2 * s.count) : k < 2 * s'.count := by have := K.count; omega
theorem Stays.sheet {y : SheetState.V} (h : y.Fine μ s) (back : s'.Fixed y.all.key → s.Fixed y.all.key) : y.Fine μ' s' := by
  refine ⟨⟨h.all.1, h.all.2.1, h.all.2.2.1, K.named h.all.2.2.2⟩, fun q m => ?_, fun m => (K.keeps _ h.all.2.2.1 (h.last m)).1,
    fun m => (K.keeps _ h.all.2.2.1 (back m)).2 ▸ h.committed (back m)⟩
  obtain ⟨a, b, d, e, f, n, g, i, j⟩ := h.dealt q m
  refine ⟨a, b, d, e, K.named f, n, g, i, fun m => ?_⟩
  rw [(K.keeps _ e (j (back m)).1).2, K.at (b ▸ h.all.2.2.1) (b ▸ back m)]
  exact ⟨(K.keeps _ e (j (back m)).1).1, (j (back m)).2⟩
theorem Stays.gap {x : Opening.V} (h : x.Fine) (m : s.Fixed x.values.key) : x.gap μ' = x.gap μ := by
  funext row; simp only [Opening.V.gap, K.at h.values.2.1 m]
theorem Stays.valued {x : Opening.V} (h : x.Fine) (m : s.Fixed x.values.key) : x.Valued μ' ↔ x.Valued μ := by
  simp only [Opening.V.Valued, K.gap h m]
theorem Stays.mixed {x : Opening.V} (h : x.Fine) (m : s.Fixed x.values.key) (g : x.Mixed μ) : x.Mixed μ' := by
  refine ⟨g.folded, ?_, by rw [K.gap h m, K.valued h m]; exact g.batched⟩
  rw [Option.map_congr (g := (·.at μ)) fun a n => let e := (h.values.2.2.1 a n).2; K.at (e ▸ h.values.2.1) (e ▸ m) _]; exact g.unfolds
theorem Stays.tie {x : Tie.V} (h : Even x.pads.key ∧ s.Fixed x.pads.key) : x.gap μ' = x.gap μ := by
  funext o p row; simp only [Tie.V.gap, (K.keeps _ h.1 h.2).2]
variable {z : Stack.V} {tie : Option Tie.V} (t : ∀ x ∈ tie, Even x.pads.key ∧ s.Fixed x.pads.key)
include t
theorem Stays.stack (h : z.Fine μ tie s) : z.Fine μ' tie s' :=
  { h with values := ⟨fun x m => let ⟨a, b, d⟩ := h.values.1 x m; ⟨a, b, (K.keeps _ b d).1⟩, h.values.2⟩
           tied := fun l x m => K.tie (t x m) ▸ h.tied l x m }
theorem Stays.right (row) : z.Right μ' tie row ↔ z.Right μ tie row :=
  and_congr_right' (imp_congr_right fun _ => forall₂_congr fun x m => by rw [K.tie (t x m)])
theorem Stays.stackOwes (h : z.Fine μ tie s) : z.Owes μ' tie ↔ z.Owes μ tie := by
  have e x m := K.at (h.values.1 x m).2.1 (h.values.1 x m).2.2 1
  refine and_congr (forall₂_congr fun q m => ?_) (and_congr (forall₂_congr fun a m => ?_) (by simp only [K.right t]))
  · rw [e _ (List.mem_append_left _ (List.mem_map_of_mem m))]
  · rw [e _ (List.mem_append_right _ (by simpa using m))]
omit t
variable (h : o.Fine μ s)
include h
theorem Stays.worth : o.worth μ' = o.worth μ := by
  unfold Oracles.V.worth; congr 5
  refine List.map_congr_left fun q m => congrArg _ (List.map_congr_left fun w n => ?_)
  obtain ⟨-, -, a, b, -⟩ := (h.words.2 q m).2.2.2 w n
  simp only [WordTerm.V.worth, (K.keeps _ a b).2]
theorem Stays.valuedAll : (∀ x ∈ o.valued ++ o.folded, x.Valued μ') ↔ ∀ x ∈ o.valued ++ o.folded, x.Valued μ := forall₂_congr fun x m =>
  K.valued (h.openings.1 x (by rw [List.append_assoc]; exact List.mem_append_right _ m)) (h.openings.2.2.1 x m)
theorem Stays.owes (g : o.Owes μ' s') : o.Owes μ s :=
  ⟨(K.valuedAll h).1 g.valued, fun z m => (K.stackOwes h.stack.2 (h.stack.1 z m).1).1 (g.stack z m), fun z m f => by
    have := g.bounded z m (K.keeps _ (h.bounded z m).2.1 f).1; rwa [Bounded.V.Holds, K.at (h.bounded z m).2.1 f] at this⟩
theorem Stays.owes_on (back : ∀ k < 2 * s.count, s'.Fixed k → s.Fixed k) (g : o.Owes μ s) : o.Owes μ' s' :=
  ⟨(K.valuedAll h).2 g.valued, fun z m => (K.stackOwes h.stack.2 (h.stack.1 z m).1).2 (g.stack z m), fun z m f => by
    have f := back _ (h.bounded z m).2.2.1 f; rw [Bounded.V.Holds, K.at (h.bounded z m).2.1 f]; exact g.bounded z m f⟩
/-- With other sheets. -/
theorem Stays.fine (fine : s'.Fine) (pending : ∀ k ∈ s'.pending, Even k ∧ k < 2 * s'.count) {sheets : Array SheetState.V}
    (each : ∀ y ∈ sheets, y.Fine μ' s') (same : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, s.Fixed y.all.key →
      ∃ y' ∈ sheets[i]?, y'.all = y.all ∧ y'.last = y.last ∧ y'.oracle = y.oracle)
    (apart : (sheets.toList.flatMap fun y => y.all.key :: y.dealt.map (·.2.key)).Nodup) : Oracles.V.Fine μ' { o with sheets } s' := by
  refine { h with state := ⟨fine, h.state.2⟩, pending, apart, sheets := ⟨each, fun x m => ?_⟩, words := ⟨h.words.1, fun q m => ?_⟩
                  openings := ⟨h.openings.1, h.openings.2.1, fun x m => ?_, fun x m => ?_⟩, opened := fun l => ?_
                  stack := ⟨fun z m => (h.stack.1 z m).imp_left (K.stack h.stack.2), fun x m => (h.stack.2 x m).elim fun a b => ⟨a, (K.keeps _ a b).1⟩⟩
                  named := ⟨fun x m => K.named (h.named.1 x m), fun z m q n => K.named (h.named.2 z m q n)⟩
                  bounded := fun z m => let ⟨a, b, d, e⟩ := h.bounded z m; ⟨a, b, K.named d, e⟩ }
  · obtain ⟨y, a, b, d⟩ := h.sheets.2 x m; obtain ⟨y', e, f, g, i⟩ := same _ y a b
    exact ⟨y', e, f ▸ (K.keeps _ (h.sheets.1 y (Array.mem_of_getElem? a)).all.2.2.1 b).1, g ▸ i ▸ d⟩
  · obtain ⟨a, b, d, e⟩ := h.words.2 q m
    exact ⟨a, b, d, fun w n => let ⟨a, b, d, e, f, g⟩ := e w n; ⟨a, b, d, (K.keeps _ d e).1, (K.keeps _ d e).2.trans f, g⟩⟩
  · exact (K.keeps _ (h.openings.1 x (by rw [List.append_assoc]; exact List.mem_append_right _ m)).values.2.1 (h.openings.2.2.1 x m)).1
  · exact K.mixed (h.openings.1 x (List.mem_append_right _ m)) (h.openings.2.2.1 x (List.mem_append_right _ m)) (h.openings.2.2.2 x m)
  · obtain ⟨place, a, b⟩ := h.opened l
    have ev x (m : x ∈ o.folded.filter (·.columns.isSome)) := (h.openings.2.2.2 x (List.mem_of_mem_filter m)).folded.2
    have e x m := K.at (ev x m) (a x m).1 1
    exact ⟨place, fun x m => ⟨(K.keeps _ (ev x m) (a x m).1).1, (a x m).2⟩, fun g x m => e x m ▸ b (fun x m => e x m ▸ g x m) x m⟩
omit K
theorem stable (fine : s'.Fine) (pending : s'.pending = s.pending) (count : s.count ≤ s'.count)
    (same : ∀ key, Even key → s.Fixed key → μ' key = μ key) : o.Fine μ' s' ∧ o.worth μ' = o.worth μ ∧ (o.Owes μ' s' ↔ o.Owes μ s) :=
  have K : Stays μ s μ' s' := ⟨count, fun k e m => ⟨⟨by have := m.1; omega, pending ▸ m.2⟩, same k e m⟩⟩
  have back k (a : k < 2 * s.count) (m : s'.Fixed k) : s.Fixed k := ⟨a, pending ▸ m.2⟩
  ⟨K.fine h fine (fun k m => (h.pending k (pending ▸ m)).imp_right K.named) (fun y m => K.sheet (h.sheets.1 y m) (back _ (h.sheets.1 y m).all.2.2.2))
    (fun _ y m _ => ⟨y, m, rfl, rfl, rfl⟩) h.apart, K.worth h, K.owes h, K.owes_on h back⟩
theorem count_le (k : ∀ key, s.Fixed key → s'.Fixed key) : s.count ≤ s'.count := by
  by_contra! a
  have := (k (2 * s'.count + 1) ⟨by omega, fun m => by have := Nat.even_iff.1 (h.pending _ m).1; omega⟩).1; omega
/-- Steps of P. -/
theorem fine_gains {δ} (g : Gains s s' δ) : o.Fine μ s' ∧ o.Later μ s μ o s' :=
  ⟨(stable h g.fine g.pending (count_le h g.keeps) fun _ _ _ => rfl).1, later_of (g.toKeeps μ)⟩
theorem owes_gains {δ} (g : Gains s s' δ) : o.Owes μ s' ↔ o.Owes μ s := (stable h g.fine g.pending (count_le h g.keeps) fun _ _ _ => rfl).2.2
theorem holds_gains {δ r} (g : Gains s s' δ) : o.Holds μ s' r ↔ o.Holds μ s (r + δ μ) :=
  and_congr (by rw [g.worth]; constructor <;> intro e <;> linear_combination e) (owes_gains h g)
omit h
/-- A lemma, and what follows it: the goal moves on to the later state. -/
theorem Spec.use {β} {m : StateT Oracles.V V β} {taken left facts gained Q} (a : Spec m μ o s taken left facts gained) (r) (h : o.Fine μ s)
    (g : ∀ b μ' o' s', o.Later μ s μ' o' s' → o'.Fine μ' s' → facts b μ' o' s' →
      (o'.Holds μ' s' (r + left b μ') → o.Holds μ s (r + taken) ∧ gained b μ') → Q b (o', s')) : wp m (o, s) Q :=
  wp_mono (a r h) fun b _ ⟨μ', l, f, d, e⟩ => g b μ' _ _ l f d e
theorem Spec.mono {β} {m : StateT Oracles.V V β} {taken left facts facts' gained} (a : Spec m μ o s taken left facts gained)
    (g : ∀ b μ' o' s', o.Fine μ s → o'.Fine μ' s' → facts b μ' o' s' → facts' b μ' o' s') : Spec m μ o s taken left facts' gained :=
  fun r h => a.use r h fun b μ' _ _ l f d e => ⟨μ', l, f, g _ _ _ _ h f d, e⟩
end Direct
end Readable
