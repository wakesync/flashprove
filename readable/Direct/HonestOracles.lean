-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the honest prover knows of open oracles. -/
import Direct.Oracles
import Direct.HonestLogic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable
open KL hiding State
open Finset Direct
variable [Setting]
local notation "c" => cardCount
local notation "pt" => Setting.ground.pt
namespace Direct.Ledger
variable (L : Ledger)
/-- Meanings that have all that the state h has written, and its rows. Odd keys are free. -/
structure Allows (h : Hid) (D : Decoding) (μ : Meanings) : Prop where
  path : L.path h
  secret : ∀ key l, L.mind.written key l → μ key l = L.mind.secret key h l
  rows : ∀ x : Oracle.V, (L.words x.word.id).isSome ∨ x.word.id = indexWord → D.value x = L.mind.rows x.word.id h
  (good : ∀ x row, D.good x row) (plain : ¬D.lucky)
@[reducible] def decoding (h : Hid) : Decoding := ⟨fun x => L.mind.rows x.word.id h, fun _ _ => True, False⟩
theorem allows {h} (p : L.path h) : L.Allows h (L.decoding h) (L.mind.meanings h) := ⟨p, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial, id⟩
/-- x has the entries v from now on. -/
def Has (x : SecretV) (v : Hid → Values) : Prop := ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ i, InBox i x.shape → x.at μ 1 i = v h i
/-- The oracle is in the ledger, or is the public index. -/
def Knows (x : Oracle.V) (uniform := (0, 0)) : Prop := if x.word.id = indexWord then ∀ h, L.path h →
    (∀ h', L.path h' → L.mind.rows indexWord h = L.mind.rows indexWord h') ∧ ∀ i < x.code.n, ∀ row < x.rows, x.rowsWord [i, row] = evalF (L.mind.rows indexWord h [·, row]) x.code.decoded.len (pt i)
  else ∃ w ∈ L.words x.word.id, w.n = x.code.n ∧ w.rows = x.rows ∧ w.length = x.code.decoded.len ∧ w.skip = x.code.padStart ∧
    w.points = x.code.points ∧ w.narrow = false ∧ w.uniform = uniform ∧ w.tails ≤ x.code.randomness
def Known (x : Oracle.V) : Prop := x.rows ≠ 0 ∧ L.Knows x ∧ L.Settled (L.mind.rows x.word.id)
end Direct.Ledger
/-- x has the entries of this sheet from lo to hi on every card, each at most once. -/
def Direct.SecretV.Area (x : SecretV) (lo hi : ℕ) : Prop := ∃ ι : List ℕ → ℕ × ℕ, Set.InjOn ι {i | InBox i x.shape} ∧
  ∀ i, InBox i x.shape → (ι i).1 < c ∧ lo ≤ (ι i).2 ∧ (ι i).2 < hi ∧ ∀ y, x.entry y i = y [(ι i).1, (ι i).2]
def Direct.Mind.Blank (m : Mind) (key lo hi : ℕ) : Prop := ∀ card i, lo ≤ i → i < hi → ¬m.written key [card, i]

section
variable [Decoding] (μ : Meanings)
def Oracle.V.Answered (x : Oracle.V) : Prop := ∀ z < x.code.points, ∀ row < x.rows,
  x.answers [z, row] = pastF (x.value [·, row]) x.code.padStart x.code.decoded.len (x.points [z])
def Oracle.V.Shown (x : Oracle.V) (y : Columns.V) : Prop := ∀ q < x.code.t, ∃ z, (∀ e, y.power e q = z ^ e) ∧
  ∀ row < x.rows, y.values [q, row] = evalF (x.value [·, row]) x.code.decoded.len z
def Oracle.V.Folds (x : Oracle.V) (blocks : List Block.V) (folds : ℕ) (w : Values) : Prop :=
  ∀ f < folds, ∀ e < x.code.decoded.len, w [e, f] = foldOf blocks f (x.value [e, ·])
/-- What was sent and laid into sheets is right. -/
structure Oracles.V.Ready (o : Oracles.V) (s : State) : Prop where
  answered : (∀ y ∈ o.sheets, s.Fixed y.all.key → !y.last → y.oracle.Answered) ∧ (∀ q ∈ o.openWords, q.1.Answered) ∧
    (∀ x ∈ o.promised ++ o.valued ++ o.folded, x.oracle.Answered) ∧ ∀ z ∈ o.stack, z.oracle.Answered
  dealt : ∀ y ∈ o.sheets, ∀ q ∈ y.dealt, let n := q.1.shape[1]!
    μ q.2.key = fun l => if InBox l [c * n] then q.1.at μ 1 [l[0]! / n, l[0]! % n] else 0
  values : (∀ x ∈ o.promised, x.Valued μ) ∧ ∀ x ∈ o.promised ++ o.valued ++ o.folded, ∀ a ∈ x.rest, ∀ z < x.oracle.code.points, ∀ row < x.oracle.rows,
    a.at μ 1 [z, row] = evalF (x.oracle.value [·, row]) x.oracle.code.padStart (x.oracle.points [z])
  folded : ∀ x ∈ o.folded, x.oracle.Folds x.blocks Setting.parameters.folds (x.folded.at μ) ∧ ∀ y ∈ x.columns, x.oracle.Shown y
  stack : ∀ z ∈ o.stack, (∀ q ∈ z.promised, ∀ card < c, ∀ row < q.1.rows, q.2.1.at μ 1 [card, row] = z.rowValue (q.1.first + c * row + card)) ∧
    ∀ q ∈ z.laid, z.oracle.Folds z.blocks 2 (q.1.at μ)
  bounded : ∀ z ∈ o.bounded, z.Holds μ ∧ ∀ b ∈ z.bits, ∀ l, InBox l z.numbers.shape → ∀ k < z.width,
    b.at μ 1 (l ++ [k]) = if (z.numbers.at μ 1 l + 2 ^ (z.width - 1)).val.testBit k then 1 else 0
end
namespace Oracles.V
variable (o : Oracles.V) (s : State) (L : Ledger)
def pools : List Pool.V := o.pool.toList ++ o.spare.toList
def _root_.Readable.Lasting.has (k : Lasting) (key i : ℕ) : Prop := key = k.key ∧ k.first ≤ i ∧ i < k.first + k.size
def Lasts (key i : ℕ) : Prop := ∃ k ∈ o.lasting, k.has key i
/-- Cells that masks may still be taken from. -/
def Unused (x : Cell) : Prop := ∃ key i, x = maskCell false key i ∧
  (2 * s.count ≤ key ∨ (∃ p ∈ o.pools, key = p.masks.key ∧ p.used ≤ i) ∨ o.Lasts key i)
def sources : List ℕ := o.pools.map (·.sheet.number) ++ o.lasting.map (·.sheet)
def bounds (i : ℕ) : ℕ := o.bounded.countP (·.sheet.number = i)
/-- The keys of a sheet's masks. A last oracle's uniform rows lie under the next key. -/
def _root_.Readable.SheetState.V.keys (y : SheetState.V) (key : ℕ) : Prop := key ∈ y.all.key :: y.dealt.map (·.2.key)
structure _root_.Readable.SheetState.V.Sure (y : SheetState.V) : Prop where
  key : y.all.key < 2 ^ 41
  settled : L.SettledBut y.keys (L.mind.secret y.all.key)
  pending : ¬s.Fixed y.all.key → y.oracle.rows = 0 ∧ ∀ l, L.mind.written y.all.key l → InBox l [c, y.size]
  fixed : s.Fixed y.all.key → (∀ l, L.mind.written y.all.key l) ∧ y.oracle.word.id ≠ indexWord ∧
    L.Knows y.oracle (if y.last then (c, 3 * c) else (0, 0)) ∧ ∀ w ∈ L.words y.oracle.word.id, w.tails = y.oracle.code.randomness ∧ if y.last then
      L.sealed y.answers.id = some ((w.answers · y.oracle.points), fun l => w.covers (l.getD 1 0) ∨ ¬In l (tops [2, w.rows])) ∧
      w.length * w.rows < 2 ^ 64 ∧ ∀ h e row,
        w.load h [e, row] = if row < c then L.mind.secret y.all.key h [row, e - w.tails] else
          if row < 3 * c then h.tape (maskCell false (y.all.key + 1) (w.length * row + e)) else 0
      else L.SettledBut y.keys w.load
/-- **The invariant.** -/
structure Sure : Prop where
  calm : L.Calm
  some : ∃ h, L.path h
  fine : ∀ h (D : Decoding) μ, L.Allows h D μ → o.Fine μ s ∧ o.Ready μ s
  rows : ∀ id, ∀ w ∈ L.words id, L.mind.rows id = w.value ∧ w.id = id
  blank : ∀ key l, ¬L.mind.written key l → ∀ h, L.mind.secret key h l = 0
  written : ∀ key l, L.mind.written key l → Even key ∧ key < 2 * s.count
  barred : ∀ b key i, L.barred (maskCell b key i) → Even key ∧ s.Fixed key
  sheets : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, o.bounds i ≤ y.held ∧ y.Sure s L
  pools : (o.pools.map (·.masks.key)).Nodup ∧ ∀ p ∈ o.pools, (∃ y ∈ o.sheets[p.sheet.number]?, ∃ q ∈ y.dealt, q.2 = p.masks) ∧
    p.masks.key < 2 ^ 41 ∧ p.masks.shape.prod < 2 ^ 64 ∧ (∀ l, L.mind.written p.masks.key l) ∧
    (∀ i < p.masks.shape.prod, ∀ h, L.mind.secret p.masks.key h [i] = h.tape (maskCell false p.masks.key i)) ∧
    ∀ i, p.used ≤ i → ¬L.barred (maskCell false p.masks.key i) ∧ ¬o.Lasts p.masks.key i
  opening : (∀ x ∈ o.openWords.map (·.1) ++ (o.promised ++ o.valued ++ o.folded).map (·.oracle), L.Known x) ∧
    ∀ z ∈ o.stack, z.oracle.rows ≠ 0 → L.Known z.oracle
  words : ∀ w ∈ o.openWords.flatMap (·.2) ++ o.tie.toList.map (·.pads), ∀ l, L.mind.written w.key l
  bounded : ∀ z ∈ o.bounded, z.sheet.number < o.sheets.size ∧ z.numbers.shape.head? = Option.some c ∧ ∃ v, L.Settled v ∧ L.Has z.numbers v
  lasting : ∀ k ∈ o.lasting, (∃ y ∈ o.sheets[k.sheet]?, ∃ q ∈ y.dealt, q.2.key = k.key) ∧ s.Fixed k.key ∧ (∀ l, L.mind.written k.key l) ∧
    ∀ i, k.has k.key i → ((maskCell false k.key i).ok ∧ ∀ j ∈ o.lasting, j.has k.key i → j = k) ∧
      (∀ h, L.mind.secret k.key h [i] = h.tape (maskCell false k.key i)) ∧ ¬L.barred (maskCell false k.key i)
/-- A later state. -/
structure After (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop where
  le : L ≤ L'
  allows : ∀ h (D : Decoding) μ, L'.Allows h D μ → L.Allows h D μ ∧ o.Later μ s μ o' s'
  registers : ∀ name ∉ ["next", "operand", "secret", "written", "rows"], L'.mind.get name = L.mind.get name
  own : L'.own = L.own
  wrote : ∀ key l, L.mind.written key l → L'.mind.written key l ∧ ∀ h, L'.mind.secret key h l = L.mind.secret key h l
  rows : ∀ id, (L.words id).isSome ∨ id = indexWord → L'.mind.rows id = L.mind.rows id
  (count : s.count ≤ s'.count) (fixed : ∀ k, s.Fixed k → s'.Fixed k)
  sheets : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∃ y' ∈ o'.sheets[i]?, y'.all = y.all ∧ y.size ≤ y'.size
  new : ∀ i : ℕ, ∀ y' ∈ o'.sheets[i]?, o.sheets[i]? = none → 2 * s.count ≤ y'.all.key
/-- Nothing is written into room that was there, and held sheets stay held and keep their own masks. -/
def Frame (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop := ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∀ y' ∈ o'.sheets[i]?,
    (¬s'.Fixed y.all.key → ∀ lo hi, hi ≤ y.size → L.mind.Blank y.all.key lo hi → L'.mind.Blank y.all.key lo hi) ∧
    y'.held + o.bounds i = y.held + o'.bounds i ∧
    (o.bounds i < y.held → ∀ b j, L'.barred (maskCell b y.all.key j) → L.barred (maskCell b y.all.key j))
/-- No sheet was opened: only unused masks are spent. -/
def Light (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop := ∀ x, L'.barred x ∨ o'.Unused s' x → L.barred x ∨ o.Unused s x
end Oracles.V
/-- **The form of an honest lemma on O.** -/
def Direct.Serves (A : Aim) {β} (m : StateT Oracles.V V β) (o : Oracles.V) (s : State) (L : Ledger)
    (taken : [Decoding] → Hid → Meanings → F) (left : [Decoding] → β → Hid → Meanings → F) (facts : β → Oracles.V → State → Ledger → Prop) : Prop :=
  o.Sure s L → hp A m (o, s) L fun b p L' => p.1.Sure p.2 L' ∧ o.After s L p.1 p.2 L' ∧ o.Frame L p.1 p.2 L' ∧ facts b p.1 p.2 L' ∧
    ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s (r + taken h μ) → p.1.Holds μ p.2 (r + left b h μ)
end Readable
