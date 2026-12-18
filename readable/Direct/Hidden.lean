-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the honest prover holds, and the ledger of what hides its messages. -/
import Protocol.Transcript
import KL.HidesSim
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function

local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
instance : Big prime := inferInstanceAs (Big HashCore.F128.p128)
/-- A place on the random tape: word or number, slot and index. -/
abbrev Cell := Bool × ℕ × ℕ
def Cell.ok (c : Cell) : Prop := c.2.1 < 2 ^ 44 ∧ c.2.2 < 2 ^ 64
/-- Masks go by the number of their secret, random coefficients by that of their oracle. -/
def maskCell (narrow : Bool) (key i : ℕ) : Cell := (narrow, 2 * key + 2, i)
def tailSlot (id : ℕ) : ℕ := if id = KL.given then 0 else if id = KL.copy then 1 else 2 * id + 3
/-- A long mask has a slot of its own. -/
def longCell (key w : ℕ) : Cell := (true, 2 ^ 36 + 2 * key + 1, w)
/-- Witness and tape. -/
structure Hid where
  leaves : Leaves F
  tape : Cell → F
  short : ∀ s i, (tape (true, s, i)).val < 2 ^ 64
/-- The second attempt, which needn't hide, is marked off the tape. -/
def Hid.second (h : Hid) : Prop := h.tape (true, 2 ^ 44, 0) ≠ 0
/-- Six words as one number. Its low 352 bits are a long mask. -/
def Hid.wide (h : Hid) (c : ℕ → Cell) : ℕ := KL.long 5 fun l => h.tape (c (l.headD 0))
def Hid.long (h : Hid) (c : ℕ → Cell) : ℕ := h.wide c % 2 ^ 352
/-- The mask may hide a residue modulo q. -/
def Hid.Fair (h : Hid) (q : ℕ) (c : ℕ → Cell) : Prop := h.second ∨ (largePrime q ∨ q = 2 ^ 127) ∧ h.long c < q * (2 ^ 352 / q)
/-- What is sent for v: v, or the mask alone if it isn't fair. -/
def Hid.residue (h : Hid) {q : ℕ} (c : ℕ → Cell) (v : ZMod q) : ℕ := if h.Fair q c then v.val else h.long c % q
/-- A mask in G. -/
def Hid.pair (h : Hid) (key : ℕ) : Gf := .ofNat (h.long (longCell key))
/-- Late messages of words are in G. -/
def lateMod (narrow : Bool) (z : Values) : ℕ := bif narrow then 2 ^ 127 else oddPart (z [0])
/-- The registers of a late claim. -/
structure Registers (R : Type) [Zero R] where
  get : String → ℕ → Hid → List ℕ → R := 0
  summand : Hid → (ℕ → R) → R := 0
  (factors further : ℕ → ℕ → Hid → (ℕ → R) → R := 0)
/-- The prover's registers: arrays by name and number, and the polynomials that the next sum-check sums. -/
structure Mind where
  get : String → ℕ → Hid → Values := 0
  summand : Hid → (ℕ → F) → F := 0
  /-- Masked operands by summand and number, and what a round sends behind its coefficients, by round and number. -/
  (factors further : ℕ → ℕ → Hid → (ℕ → F) → F := 0)
  summandE : Hid → List E → E := 0
  late : (q : ℕ) → Registers (ZMod q) := fun _ => {}
  third : Registers Gf := {}
def Mind.set (m : Mind) (name : String) (n : ℕ) (x : Hid → Values) : Mind := { m with get := update m.get name (update (m.get name) n x) }
/-- The next message, or the next oracle's rows on (column, row). -/
def Mind.next (m : Mind) : Hid → Values := m.get "next" 0
/-- A late message of n entries, each with the long mask under its key. -/
def Mind.residues (m : Mind) (q n : ℕ) (keys : ℕ → ℕ) (h : Hid) : Values :=
  clip [n - 1] fun l => (h.residue (longCell (keys (l.headD 0))) ((m.late q).get "next" 0 h l) : ℕ)
def Mind.pairs (m : Mind) (n : ℕ) (h : Hid) : Values := storeG [n - 1, 1] (m.third.get "next" 0 h)
def Mind.lately (m : Mind) (narrow : Bool) (z : Values) (n : ℕ) (keys : ℕ → ℕ) : Hid → Values :=
  bif narrow then m.pairs n else m.residues (oddPart (z [0])) n keys
def longCells (keys : ℕ → ℕ) (l : List ℕ) : Cell := longCell (keys (l.headD 0)) (l.getD 1 0)
def Mind.secret (m : Mind) : ℕ → Hid → Values := m.get "secret"

def _root_.Readable.Veil.covers (v : Veil) (r : ℕ) : Prop := r < v.uniform.1 ∨ v.uniform.2 ≤ r
/-- An oracle of the honest prover. A kept one lies in the witness with its random coefficients, and has tails = 0 here. -/
structure Rows extends Veil where
  (id n rows : ℕ) (narrow : Bool)
  load : Hid → Values
namespace Rows
variable (w : Rows) (h : Hid)
def cell (c r : ℕ) : Cell := (w.narrow, tailSlot w.id, c * w.rows + r)
/-- The rows on (column, row). -/
def value : Values := clip [w.length - 1, w.rows - 1] fun l =>
  if l.headD 0 < w.tails ∧ w.covers (l.getD 1 0) then h.tape (w.cell (l.headD 0) (l.getD 1 0)) else w.load h l
/-- A folded tree has 16 rows of words, which hold one message. It counts in sixteens. -/
def paired : Values := fun l => let c := 2 * l.headD 0 + l.getD 1 0; w.value h [c / 16, c % 16]
def word (G : Ground prime) : Values := if w.narrow then lowOf [w.n - 1, w.rows - 1] fun l =>
    if w.rows = 16 then foldE (w.paired h) (16 * w.length) (.ofB (Fold.pt (l.headD 0) (l.getD 1 0))) else
    rowE (w.value h) w.length (l.getD 1 0) (Bin.point (l.headD 0))
  else encoded w.n w.length w.rows (domLeaf G) (w.value h)
def answers (z : Values) : Values := if w.narrow then Bin.store [(if w.rows = 16 then 7 else w.points * w.rows) - 1, extTop] fun l =>
    if w.rows = 16 then foldFrom (16 * w.skip) (w.paired h) (16 * w.length) (Bin.ext z [l.headD 0]) else
    rowE (beyond w.skip (w.value h)) w.length (l.headD 0 % w.rows) (Bin.ext z [l.headD 0 / w.rows])
  else encoded w.points w.length w.rows z (beyond w.skip (w.value h))
def shape : List ℕ := if w.narrow then [if w.rows = 16 then 7 else w.rows * w.points, 2] else [w.points, w.rows]
def whole : Prop := ∀ r < w.rows, w.covers r
def ok : Prop := w.tails ≤ w.length ∧ 0 < w.length ∧ ∀ h l, w.narrow → (w.load h l).val < 2 ^ 64
end Rows

/-- Late messages with modulus, length and cells, which also mask under 2 ^ 34 + their number; keys that can't mask any more. -/
structure Lates where
  sent : ℕ → Option (ℕ × ℕ × (List ℕ → Cell)) := fun _ => none
  spent : ℕ → Prop := fun _ => False
/-- Along one path of public values. -/
structure Ledger where
  /-- The prover's states that give this path, those that are right, and the registers. -/
  (path valid : Hid → Prop)
  mind : Mind := {}
  words : ℕ → Option Rows
  /-- Masked messages with a cell for each entry; sealed arrays with the entries that random coefficients cover. -/
  masked : ℕ → Option (List ℕ × (List ℕ → Cell)) := fun _ => none
  sealed : ℕ → Option ((Hid → Values) × (List ℕ → Prop)) := fun _ => none
  /-- Cells that can't mask a message any more. -/
  barred : Cell → Prop := fun _ => False
  /-- Only late claims change it. -/
  own : Lates := {}
  /-- No message may follow. -/
  ended : Prop := False
namespace Ledger
variable (L : Ledger)
abbrev late := L.own.sent
def masksLate (c : Cell) : Prop := ∃ id, ∃ x ∈ L.late id, ∃ i < x.2.1, ∃ w < 6, x.2.2 [i, w] = c
def masks (c : Cell) : Prop := ∃ id, ∃ q ∈ L.masked id, ∃ l, In l (Readable.tops q.1) ∧ q.2 l = c
def owns (c : Cell) : Prop := L.masks c ∨ ∃ id, ∃ w ∈ L.words id, ∃ a < w.tails, ∃ r < w.rows, w.covers r ∧ w.cell a r = c
def new (id : ℕ) : Prop := 2 ^ 25 ≤ id ∧ id < 2 ^ 34 ∧ L.words id = none ∧ L.masked id = none ∧ L.sealed id = none
/-- Two states that the view doesn't tell apart, and that agree on the barred cells that hide nothing and on long masks. -/
structure Same (h h' : Hid) : Prop where
  (left : L.path h) (right : L.path h') (leaves : h.leaves = h'.leaves)
  barred : ∀ b key i, L.barred (maskCell b key i) → ¬L.masks (maskCell b key i) → h.tape (maskCell b key i) = h'.tape (maskCell b key i)
  randomness : ∀ id, ∀ w ∈ L.words id, ∀ r < w.rows, w.covers r → (∀ c, w.tails ≤ c → c < w.length →
    ∀ r', r' = r ∨ w.narrow → w.load h [c, r'] = w.load h' [c, r']) → ∀ c < w.tails, h.tape (w.cell c r) = h'.tape (w.cell c r)
  longs : ∀ key w, h.tape (longCell key w) = h'.tape (longCell key w)
/-- The same for late messages, which read no other part of the tape than long masks. These are solved first. -/
structure Near (h h' : Hid) : Prop where
  (left : L.path h) (right : L.path h') (leaves : h.leaves = h'.leaves)
  idle : ∀ key w, L.own.spent key → ¬L.masksLate (longCell key w) → h.tape (longCell key w) = h'.tape (longCell key w)
  rest : ∀ id, ∀ x ∈ L.late id, ∀ i < x.2.1, h.wide (x.2.2 [i, ·]) / 2 ^ 352 = h'.wide (x.2.2 [i, ·]) / 2 ^ 352 ∧
    h.long (x.2.2 [i, ·]) / x.1 = h'.long (x.2.2 [i, ·]) / x.1
  second : h.second ∨ h'.second → h.tape = h'.tape
/-- The value reads only the witness and cells that follow from the view and the barred ones. -/
def Settled {α : Type} (f : Hid → α) : Prop := ∀ h h', L.Same h h' → f h = f h'
/-- View and idle cells give the tape. -/
def Closed : Prop := ∀ h h', { L with own.spent := fun _ => True }.Near h h' → ((∀ key w, h.tape (longCell key w) = h'.tape (longCell key w)) →
    { L with barred := fun _ => False }.Same h h') → (∀ c, ¬L.owns c → h.tape c = h'.tape c) → h.tape = h'.tape
def good (h : Hid) : Prop := L.path h ∧ L.valid h
def think (f : Mind → Mind) : Ledger := { L with mind := f L.mind }
/-- The prover keeps the rows under the oracle's number. -/
def keep (w : Rows) : Ledger := { L with words := update L.words w.id w, mind := L.mind.set "rows" w.id w.value }
def said (m : Hid → Values) (x : Values) : Ledger := { L with path h := L.path h ∧ m h = x }
def mask (id : ℕ) (shape : List ℕ) (cells : List ℕ → Cell) : Ledger :=
  { L with masked := update L.masked id (shape, cells), barred c := L.barred c ∨ ∃ l, In l (Readable.tops shape) ∧ cells l = c }
/-- States with a mask that isn't fair needn't pass. -/
def maskLate (id q n : ℕ) (keys : ℕ → ℕ) : Ledger := { L.mask (2 ^ 34 + id) [n, 6] (longCells keys) with
  own := ⟨update L.late id (q, n, longCells keys), fun k => L.own.spent k ∨ ∃ i < n, keys i = k⟩
  valid h := L.valid h ∧ ∀ i < n, h.Fair q (longCell (keys i)) }
def spend (keys : ℕ → Prop) : Ledger := { L with own.spent k := L.own.spent k ∨ keys k }
def Unspent (n : ℕ) (keys : ℕ → ℕ) : Prop := Set.InjOn keys (Set.Iio n) ∧ ∀ i < n, ¬L.own.spent (keys i) ∧ keys i < 2 ^ 42
def «seal» (id : ℕ) (m : Hid → Values) (covered : List ℕ → Prop) : Ledger := { L with sealed := update L.sealed id (m, covered) }
def bar (cells : Cell → Prop) : Ledger := { L with barred c := L.barred c ∨ cells c }
/-- Unused mask cells, one for each entry. -/
def Free (narrow : Bool) (shape : List ℕ) (cells : List ℕ → Cell) : Prop := Set.InjOn cells {l | In l (Readable.tops shape)} ∧
  ∀ l, In l (Readable.tops shape) → ¬L.barred (cells l) ∧ (cells l).ok ∧ ∃ key i, cells l = maskCell narrow key i
end Ledger
end Readable.Direct
