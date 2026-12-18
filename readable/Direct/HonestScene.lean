-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover of one finished program, on the compiler's moves: what plans are made from. -/
import Direct.HonestSeeds
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime

/-- What the verifier holds, and the strings of each toss. -/
structure Scene where
  τ : Leaves F
  raw : ℕ → Raw
def Scene.ρ (x : Scene) : Coins F := fun k => coinsOf prime (x.raw k.1) k.2
/-- The ground that the domain's array gives. -/
def groundOf (d : Values) : Ground prime := if h : Set.InjOn (d [·]) (Set.Iio (2 ^ 35)) then ⟨(d [·]), h, 0, fun _ => True⟩
  else ⟨(↑), fun a x b y e => ((ZMod.natCast_eq_natCast_iff ..).1 e).eq_of_lt_of_lt (x.trans (by decide)) (y.trans (by decide)), 0, fun _ => True⟩
def Scene.ground (x : Scene) : Ground prime := groundOf (x.τ dom)
def rounds (ms : List Move) : ℕ := ms.countP (· matches .draw ..)
/-- The arrays that a move shows. -/
def showsOf : Move → List ℕ
  | .draw _ _ made _ => made.map (·.1) | .send id _ | .query id .. | .define id .. | .ghost (.is id _) => [id] | _ => []
/-- A kept word. In a batch it lies whole in the witness (tails = 0). -/
def keptRows (id n rows length tails skip source : ℕ) : Rows :=
  { id, n, rows, length, tails, skip, points := 2, narrow := false, load h l := h.leaves source ((l.headD 0 - tails) :: l.tail) }

/-- A finished program: moves, what is held at the start, the kept words, covers (in one-time proofs also of the first word's
answers), and the shared checks and the readers'. -/
structure Play where
  moves : List Move
  (start own : List ℕ)
  kept : List Rows
  covers : List (ℕ × Covered)
  (shared reads : List Claim)
namespace Play
variable (P : Play)
structure Fits (x : Scene) : Prop where
  domain : x.τ dom = domLeaf x.ground
  draws : ∀ a w counts made watch b, P.moves = a ++ .draw w counts made watch :: b →
    (∃ c, x.raw (rounds a) = rawOf counts c) ∧ ∀ q ∈ made, x.τ q.1 = q.2.2.val 0 (x.raw (rounds a) q.2.1)
  defined : ∀ id ps body, .define id ps body ∈ P.moves → x.τ id = bodyVal x.τ x.ρ ps [] body
  ghosts : ∀ id g, .ghost (.is id g) ∈ P.moves → x.τ id = g.val x.τ
  sent : ∀ id shape, .send id shape ∈ P.moves → clip shape (x.τ id) = x.τ id
  opened : ∀ id f M s i r, .query id f M s i r ∈ P.moves → clip [s.top, r.top] (x.τ id) = x.τ id
  hidden : ∀ i ∉ P.start ++ P.moves.flatMap showsOf, x.τ i = 0
/-- Equal up to the end of these moves. -/
def Past (a : List Move) (x y : Scene) : Prop := (∀ i ∈ P.start ++ a.flatMap showsOf, x.τ i = y.τ i) ∧ ∀ r < rounds a, x.raw r = y.raw r
/-- Random coefficients cover this row of the oracle, or the oracle is kept. -/
def veils (f r : ℕ) : Prop := ∀ v, (f, .oracle v) ∈ P.covers → v.covers r
/-- Equal in all that is drawn, given or uniform. -/
structure Alike (x y : Scene) : Prop where
  raw : x.raw = y.raw
  start : ∀ i ∈ P.start, x.τ i = y.τ i
  masked : ∀ id, (id, .masked) ∈ P.covers → x.τ id = y.τ id
  answers : ∀ id f z, (id, .answers f z) ∈ P.covers → ∀ l, P.veils f (l.getD 1 0) → x.τ id l = y.τ id l
  columns : ∀ id f M s i r, .query id f M s i r ∈ P.moves → ∀ l, P.veils f (l.getD 1 0) → x.τ id l = y.τ id l
  late : ∀ id q, (id, .late q) ∈ P.covers → x.τ id = y.τ id ∧ x.τ q = y.τ q
def Passes (x : Scene) : Prop := ∀ c ∈ P.shared, c.check x.τ x.ρ
variable (say : ℕ → Scene → Hid → Values)
/-- The word under a number. -/
def word (f : ℕ) (x : Scene) (h : Hid) : Values := (P.kept.find? (·.id = f)).elim (say f x h) (·.word h x.ground)
/-- The scene is the run of this state. -/
structure Follows (x : Scene) (h : Hid) : Prop where
  sent : ∀ id shape, .send id shape ∈ P.moves → (∀ w ∈ P.kept, ∀ z, (id, .answers w.id z) ∉ P.covers) → x.τ id = say id x h
  kept : ∀ w ∈ P.kept, ∀ id z, (id, .answers w.id z) ∈ P.covers → clip [1, w.rows - 1] (x.τ id) = w.answers h (x.τ z)
  opened : ∀ id f M s i r, .query id f M s i r ∈ P.moves →
    x.τ id = clip [s.top, r.top] fun l => P.word say f x h (placeOf (x.τ M) (i.top + 1) (l.headD 0) :: l.tail)
def Bare (x : Scene) : Prop := ∀ id, (id, .bare) ∈ P.covers → ∀ h, x.τ id = say id x h
end Play

/-- **The honest prover** at right public data and a right witness; right reads the start alone. -/
structure Partial (P : Play) (right : Leaves F → Leaves F → Prop) (valid : Leaves F → Hid → Prop) (serves : Leaves F → Hid → Leaves F → Prop) where
  reads : ∀ τ τ', (∀ i ∈ P.start, τ i = τ' i) → right τ = right τ'
  gives : ∀ τ h, valid τ h → right τ h.leaves
  say : ℕ → Scene → Hid → Values
  ledger : Scene → Leaves F → Ledger
  causal : ∀ a m b id shape, P.moves = a ++ m :: b → m.takes = some (id, some shape) → ∀ x y, P.Fits x → P.Fits y → P.Past a x y → say id x = say id y
  shaped : ∀ m ∈ P.moves, ∀ id shape, m.takes = some (id, some shape) → ∀ x h, clip shape (say id x h) = say id x h ∧
    (width id ≠ 16 → ∀ l, (say id x h l).val < 2 ^ 64)
  bare : ∀ id, (id, .bare) ∈ P.covers → ∀ x h h', say id x h = say id x h'
  closed : ∀ x h, P.Fits x → P.Follows say x h → right x.τ h.leaves → (ledger x h.leaves).Tidy ∧ (ledger x h.leaves).Closed ∧ (ledger x h.leaves).path h
  kept : ∀ x h, P.Fits x → P.Follows say x h → right x.τ h.leaves → ∀ w ∈ P.kept, (ledger x h.leaves).words w.id = some w
  masked : ∀ x h, P.Fits x → P.Follows say x h → right x.τ h.leaves → ∀ id shape, .send id shape ∈ P.moves → (id, .masked) ∈ P.covers →
    ∃ q ∈ (ledger x h.leaves).masked id, shape = Readable.tops q.1 ∧ (width id ≠ 16 → q.1 = [shape.headD 0 + 1, 2])
  oracle : ∀ x h, P.Fits x → P.Follows say x h → right x.τ h.leaves → ∀ f n rows v, .commit f n rows ∈ P.moves → (f, .oracle v) ∈ P.covers →
    ∃ w ∈ (ledger x h.leaves).words f, (w.toVeil = v ∧ w.n = n ∧ w.rows = rows ∧ w.narrow = decide (width f ≠ 16)) ∧ say f x h = w.word h x.ground ∧
      ∀ id z, (id, .answers f z) ∈ P.covers → x.τ id = w.answers h (x.τ z)
  one : ∀ x y h h', P.Fits x → P.Fits y → P.Follows say x h → P.Follows say y h' → right x.τ h.leaves → right y.τ h'.leaves → P.Alike x y →
    h.leaves = h'.leaves → ledger x h.leaves = ledger y h'.leaves
  unique : ∀ z h y, P.Fits z → P.Follows say z h → right z.τ h.leaves → P.Passes z → P.Fits y →
    (∀ id, (id, .bare) ∈ P.covers → ∀ h, y.τ id = say id y h ∨ y.τ id = z.τ id) → P.Passes y → P.Alike z y → z.τ = y.τ
  complete : ∀ x h, P.Fits x → P.Follows say x h → valid x.τ h → h.Lucky P.covers x.τ → P.Passes x ∧
    ∀ mine, serves x.τ h mine → ∀ c ∈ P.reads, c.check (fun i => if i ∈ P.own then mine i else x.τ i) x.ρ
  late : ∀ x h, P.Fits x → P.Follows say x h → right x.τ h.leaves → ∀ id shape q, .send id shape ∈ P.moves → (id, .late q) ∈ P.covers →
    (ledger x h.leaves).Lates id shape (x.τ q) (x.τ id) h
/-- The same at any data and witness. valid and serves say which states pass, and whom they serve. All runs keep the rule. -/
structure Strategy (P : Play) (valid : Leaves F → Hid → Prop) (serves : Leaves F → Hid → Leaves F → Prop) where
  say : ℕ → Scene → Hid → Values
  ledger : Scene → Leaves F → Ledger
  rule : Scene → Prop
  causal : ∀ a m b id shape, P.moves = a ++ m :: b → m.takes = some (id, some shape) → ∀ x y, P.Fits x → P.Fits y → P.Past a x y → say id x = say id y
  shaped : ∀ m ∈ P.moves, ∀ id shape, m.takes = some (id, some shape) → ∀ x h, clip shape (say id x h) = say id x h ∧
    (width id ≠ 16 → ∀ l, (say id x h l).val < 2 ^ 64)
  ruled : ∀ x h, P.Fits x → P.Follows say x h → rule x
  closed : ∀ x h, P.Fits x → P.Follows say x h → (ledger x h.leaves).Tidy ∧ (ledger x h.leaves).Closed ∧ (ledger x h.leaves).path h
  kept : ∀ x h, P.Fits x → P.Follows say x h → ∀ w ∈ P.kept, (ledger x h.leaves).words w.id = some w
  masked : ∀ x h, P.Fits x → P.Follows say x h → ∀ id shape, .send id shape ∈ P.moves → (id, .masked) ∈ P.covers →
    ∃ q ∈ (ledger x h.leaves).masked id, shape = Readable.tops q.1 ∧ (width id ≠ 16 → q.1 = [shape.headD 0 + 1, 2])
  oracle : ∀ x h, P.Fits x → P.Follows say x h → ∀ f n rows v, .commit f n rows ∈ P.moves → (f, .oracle v) ∈ P.covers →
    ∃ w ∈ (ledger x h.leaves).words f, (w.toVeil = v ∧ w.n = n ∧ w.rows = rows ∧ w.narrow = decide (width f ≠ 16)) ∧ say f x h = w.word h x.ground ∧
      ∀ id z, (id, .answers f z) ∈ P.covers → x.τ id = w.answers h (x.τ z)
  one : ∀ x y h h', P.Fits x → P.Fits y → P.Follows say x h → P.Follows say y h' → P.Alike x y → h.leaves = h'.leaves → ledger x h.leaves = ledger y h'.leaves
  unique : ∀ x y, P.Fits x → P.Fits y → rule x → rule y → P.Passes x → P.Passes y → P.Alike x y → x.τ = y.τ
  complete : ∀ x h, P.Fits x → P.Follows say x h → valid x.τ h → h.Lucky P.covers x.τ → P.Passes x ∧
    ∀ mine, serves x.τ h mine → ∀ c ∈ P.reads, c.check (fun i => if i ∈ P.own then mine i else x.τ i) x.ρ
  late : ∀ x h, P.Fits x → P.Follows say x h → ∀ id shape q, .send id shape ∈ P.moves → (id, .late q) ∈ P.covers →
    (ledger x h.leaves).Lates id shape (x.τ q) (x.τ id) h
end Readable.Direct
