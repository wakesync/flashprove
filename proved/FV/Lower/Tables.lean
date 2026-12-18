-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables for products over bits and for powers.

   Each such factor becomes a list of weights, one for each bit of its argument. The list is parted wherever the argument has no carry,
   and each part becomes a table. Long variables are split beforehand, so that the parts are short. -/
import FV.Lower.Sum
import FV.Lower.Solve
namespace FV.Low
open KL (Var)
namespace Tables

/-- Entry d is the register's entry place + d. -/
structure Row where
  (r : Reg) (place : ℕ)
/-- A set bit weighs the coin. A clear one weighs 1 - the coin if eq, and otherwise 1. -/
structure Weight extends Row where
  eq : Bool
/-- The lowest bit comes first. A bit without a weight isn't read. -/
abbrev Weights := List (Option Weight)

def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else n.log2 + 1
def trailing (m : ℤ) : ℕ := (m.natAbs ^^^ (m.natAbs - 1)).log2

/-! ## Parts -/

/-- x = low + K high -/
def low (x : Lin) (K : ℤ) : Lin := ⟨x.c % K, x.ms.filter (·.1 % K ≠ 0)⟩
def high (x : Lin) (K : ℤ) : Lin := ⟨x.c / K, (x.ms.filter (·.1 % K = 0)).map fun m => (m.1 / K, m.2)⟩
/-- The lowest j of k bits don't carry into the others. -/
def partsAt (k : ℕ) (x : Lin) (j : ℕ) : Bool := let y := low x (2 ^ j); 0 ≤ y.lo ∧ (k ≤ j ∨ y.hi < 2 ^ j)
/-- Where to try. A constant's eq is looked up in tables of 8 bits, which other constants share. -/
def cuts (eq : Bool) (k : ℕ) (x : Lin) : List ℕ :=
  let inner := (bitLength (x.lo.toNat ^^^ x.hi.toNat) :: x.ms.map (trailing ·.1)).filter fun j => 0 < j ∧ j < k
  (if low x (2 ^ k) = x then [] else [k]) ++ if x.ms.isEmpty ∧ eq ∧ 10 < k then [8] else inner.mergeSort
def parts {α : Type} (eq : Bool) : (fuel : ℕ) → List (Option α) → Lin → List (List (Option α) × Lin)
  | 0, ws, x => [(ws, x)]
  | fuel + 1, ws, x => if ws.all (·.isNone) then [] else
    match (cuts eq ws.length x).find? (partsAt ws.length x) with
    | some j => parts eq fuel (ws.take j) (low x (2 ^ j)) ++ parts eq fuel (ws.drop j) (high x (2 ^ j))
    | none => [(ws, x)]

/-! ## Weights -/

/-- Fails if bit b has a weight. -/
def put (w : Weight) : (b : ℕ) → Weights → Option Weights
  | 0, ws => if (ws.headD none).isNone then some (some w :: ws.tail) else none
  | b + 1, ws => (put w b ws.tail).map (ws.headD none :: ·)
/-- A bit that is read again goes into another list. -/
def putIn (w : Weight) (b : ℕ) : List Weights → List Weights
  | [] => [List.replicate b none ++ [some w]]
  | ws :: rest => match put w b ws with | some ws' => ws' :: rest | none => ws :: putIn w b rest
def layers (bits : List (ℕ × Reg × ℕ)) : List Weights := bits.foldl (fun all b => putIn ⟨⟨b.2.1, b.2.2⟩, true⟩ b.1 all) []

variable (R : Base) (rows : ℕ)
/-- y ^ e, or y ^ e + y. -/
def raise (y : Row) (e : ℕ) (add : Bool) : M Row := do
  pure ⟨← emitIn R .table 3 3 [y.r] [rows, y.place, add.toNat, e % 2 ^ 64, e / 2 ^ 64], 0⟩
/-- y ^ e. Even powers share their squarings. -/
def raised (y : Row) (e : ℕ) : M Row :=
  if e = 1 then pure y else if e ≠ 0 ∧ e % 2 = 0 then raised y (e / 2) >>= (raise R rows · 2 false) else raise R rows y e false
/-- The weights of the basis (add) or of powers. -/
def steps (add : Bool) : (n : ℕ) → Row → M Weights
  | 0, _ => pure []
  | n + 1, y => do pure (some ⟨y, false⟩ :: (← steps add n (← raise R rows y 2 add)))
def levelOf (y : Row) : ℕ → M Row
  | 0 => pure y
  | l + 1 => levelOf y l >>= (raise R rows · 2 true)

/-! ## Tables -/

/-- Row d has its entry for l + i at first + stride d + i. -/
structure Window where
  (r : Reg) (first stride : ℕ)
/-- The products at l, ..., h, which are under 2 ^ k. -/
def window : (k : ℕ) → Weights → (l h : ℕ) → M Window
  | 0, ws, l, h => do
    need (ws.isEmpty ∧ l = h) "tables: too few bits"
    pure ⟨← const R [1], 0, 0⟩
  | k + 1, ws, l, h => do
    let t ← window k ws.tail (l / 2) (h / 2)
    let m := h / 2 - l / 2 + 1
    let (w, step) ← (match ws.headD none with
      | some w => pure (w, 1)
      | none => do pure (⟨⟨← const R [1], 0⟩, false⟩, 0) : M (Weight × ℕ))
    pure ⟨← emitIn R .table 1 2 [t.r, w.r] [rows, m, t.first, t.stride, w.place, step, w.eq.toNat], l % 2, 2 * m⟩

/-- Small tables are made whole, so that they are shared. -/
def isWhole (eq : Bool) (k n : ℕ) : Bool := k ≤ 3 ∨ eq ∧ k ≤ 10 ∨ 10 * 2 ^ k < 13 * n
/-- One part as a table, in row d. -/
def tabled (eq : Bool) (d : Lin) (ws : Weights) (x : Lin) : M Fac := do
  need (0 ≤ x.lo) s!"tables: {x} may be negative"
  let k := max ws.length (bitLength x.hi.toNat)
  let whole := isWhole eq k (x.hi - x.lo + 1).toNat
  let g := 2 ^ if whole then k else bitLength (x.hi - x.lo).toNat - 4  -- Round ends make near windows one.
  let l := x.lo.toNat - x.lo.toNat % g
  let t ← window R rows k ws l (max x.hi.toNat (x.hi.toNat ||| (g - 1)))
  pure ⟨.table t.r true, [(x.add ⟨(t.first : ℤ) - l, []⟩).add d t.stride]⟩
def parted (eq : Bool) (d x : Lin) (ws : Weights) : M (List Fac) := (parts eq 100 ws x).mapM fun q => tabled R rows eq d q.1 q.2

/-- y ^ (m v) -/
def powers (y : Row) (d : Lin) (m : ℤ × Var) : M Fac := do
  let ws ← steps R rows false (bitLength m.2.top) (← raised R rows y m.1.toNat)
  tabled R rows false d ws ⟨0, [(1, m.2)]⟩
/-- y ^ x, parted along the variables of x if it can be. -/
def power (y : Row) (d x : Lin) : M (List Fac) := do
  if 0 ≤ x.c ∧ ∀ m ∈ x.ms, 0 ≤ m.1 then
    let fs ← x.ms.mapM (powers R rows y d)
    if x.c = 0 then pure fs else
      let c ← raised R rows y x.c.toNat
      pure (.table c.r (d.add ⟨c.place, []⟩) :: fs)
  else parted R rows false d x (← steps R rows false (bitLength x.hi.toNat) y)

/-- The first row and the number of rows for the index d: all of the register's, unless few of them are read. -/
def rowsFor (count : ℕ) (d : Lin) : ℕ × ℕ := let n := (d.hi - d.lo + 1).toNat
  if count ≤ 4 * n then (0, max count (d.hi.toNat + 1)) else (d.lo.toNat, n)

def tabulate (f : Fac) : M (List Fac) := do
  let x := f.args.getD 0 ⟨0, []⟩
  let d := f.args.getD 1 ⟨0, []⟩
  match f.kind with
  | .eq bits =>
    need (0 ≤ x.lo) s!"tables: {f} may be read below 0"
    List.flatten <$> (layers bits).mapM (parted R 1 true ⟨0, []⟩ x)
  | .power r count =>
    need (0 ≤ x.lo ∧ 0 ≤ d.lo) s!"tables: {f} may be read below 0"
    let q := rowsFor count d
    power R q.2 ⟨r, q.1⟩ (d.add ⟨q.1, []⟩ (-1)) x
  | .basis r count first width =>
    need (0 ≤ x.lo ∧ 0 ≤ d.lo) s!"tables: {f} may be read below 0"
    let q := rowsFor count d
    let ws ← steps R q.2 true (min width (bitLength x.hi.toNat)) (← levelOf R q.2 ⟨r, q.1⟩ first)
    parted R q.2 false (d.add ⟨q.1, []⟩ (-1)) x ws
  | _ => pure [f]
def tabulated : Pass := fun j => do pure [{ j with fs := (← j.fs.mapM (tabulate R)).flatten }]

/-! ## Where to split. No proof reads this. -/

def isSoft (f : Fac) : Bool := f.kind matches .eq _ | .power .. | .basis ..
/-- The arguments of a factor's parts, each with its row, and whether it is a product over bits. -/
def outline (f : Fac) : List (Lin × Lin × Bool) :=
  let x := f.args.getD 0 ⟨0, []⟩; let d := f.args.getD 1 ⟨0, []⟩
  match f.kind with
  | .eq bits => (layers bits).flatMap fun ws => (parts true 100 ws x).map (·.2, ⟨0, []⟩, true)
  | .basis _ _ _ width => (parts false 100 (.replicate (min width (bitLength x.hi.toNat)) (some ())) x).map (·.2, d, true)
  | .power .. => [(x, d, false)]
  | _ => []
def choose (j : Job) : Option (Var × ℕ × ℤ) :=
  let long := (j.vars.filter (16 ≤ ·.top)).mergeSort (·.top ≥ ·.top)
  let all := j.fs.flatMap outline
  -- Far strides would take a long table, of which little is read.
  let far := all.findSome? fun (x, _, bits) => do
    let (_, v) ← x.ms.find? (·.1 = 1)
    let K : ℕ := (x.without v).ms.foldl (fun K m => min K (2 ^ trailing m.1)) (2 ^ 60)
    guard (bits ∧ 2048 ≤ x.hi - x.lo ∧ 2 ≤ K ∧ K < 2 ^ 60 ∧ K ≤ x.c % K + v.top ∧ j.fs.all fun f => !(f.kind matches .byte ..))
    pure (v, K, x.c)
  (· <|> far) <| long.findSome? fun v =>
    let n := v.top + 1
    let soft := all.filter fun q => v ∈ q.1.vars ∧ v ∉ q.2.1.vars
    let hard := j.fs.filter fun f => !isSoft f ∧ v ∈ f.vars
    if soft.isEmpty ∨ hard.any (·.kind matches .byte ..) then none else
    let D := (soft.map fun q => vol q.2.1.vars).foldl max 1
    let K : ℕ := if hard.isEmpty ∧ all.all (v ∉ ·.2.1.vars) then (if 2 < D then 8 else 64) else if 2048 < n * D ∧ 64 ≤ n then 2 ^ (bitLength n / 2) else n
    let x : Lin := match soft.find? (·.2.2) with | some q => q.1 | none => .var v
    let K' : ℕ := (x.without v).ms.foldl (fun K m => min K (2 ^ trailing m.1)) K
    if 2 * K ≤ n ∧ x.weight v = 1 ∧ 1 < K' then some (v, K', x.c) else none

def splits : (fuel : ℕ) → Pass
  | 0, j => pure [j]
  | fuel + 1, j => match choose j with
    | some (v, K, c) => (splitBy v K c).andThen (splits fuel) j
    | none => pure [j]
end Tables

/-- Leaves no factor of the kinds eq, power and basis. -/
def tables (R : Base) : Pass := fun j => if j.fs.any Tables.isSoft then (Tables.splits 100).andThen (Tables.tabulated R) j else pure [j]
end FV.Low
