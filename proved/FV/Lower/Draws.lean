-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Coins, and the leaves that a draw makes. -/
import FV.Lower.Known
namespace FV.Low
namespace Draws

/-- A label's strings: count of them, from the seed's string first on. -/
structure Label where
  (seed : Reg) (first count : ℕ)
def label (seed : Reg) (counts : List ℕ) (l : ℕ) : Label := ⟨seed, (counts.take l).sum, counts.getD l 0⟩

/-- Op.Coin.made on the label's first n strings. -/
def Label.make (c : Label) (code n : ℕ) (a b : ℕ := 0) : M Reg := do
  need (code ≠ 0 ∧ code ≠ 12 ∧ 0 < n ∧ n ≤ c.count) s!"draw: {n} strings of a label that has {c.count}"
  emit .coin code [c.seed] ([c.first, n] ++ if a = 0 ∧ b = 0 then [] else [a, b])
/-- All the label's digits. -/
def Label.digits (c : Label) (packed : Bool) : M Reg := do
  need (packed → c.count % 3 = 0) "draw: packed digits in a broken block"
  c.make (if packed then 5 else 4) c.count

def Label.leaf (c : Label) (h : Heard) : KL.Made → M Leaf
  | .points => .table [1] <$> c.make 1 2
  | .far g => .table [1] <$> c.make 2 2 g
  | .many g m => if g = 0 then .table [m - 1] <$> c.make 1 m else .table [m - 1] <$> c.make 2 m g
  | .ext n => .binary [n - 1] <$> c.make 3 n
  | .bits shape => .bits shape <$> c.digits false
  | .lanes n => .lanes (n - 1) <$> c.digits false
  | .bytes n m packed => .hot n m <$> c.digits packed
  | .lot d => .lot d <$> c.digits d.packed
  | .spots n t => do need (0 < n) "draw: no spots"; .places t n <$> c.make 6 t n
  | .cells n t cell => do need ((KL.Made.cells n t cell).fits c.count) "draw: the cells don't fit"; .places t n <$> c.make 7 t n cell
  | .late n => if 0 < n ∧ n ≤ c.count ∧ c.first + n ≤ h.lates then pure (.part [n - 1] h.table h.size (h.first + h.coins + c.first)) else .table [n - 1] <$> c.make 8 n
  | .prime => .table [0] <$> c.make 9 (209 * 16384)
  | .third n => .third [n - 1] <$> c.make 10 n
  | .expo n => .third [n - 1] <$> c.make 11 n
  | .wires rows q => do
    need (1 < q) "draw: no wires"
    let shifts ← c.make 6 rows q
    .wires (rows * (q - 1)) q <$> emit .far 39 [shifts] [rows * (q - 1), q]
  | m => throw s!"draw: {repr m} isn't supported"

def leaves (seed : Reg) (counts : List ℕ) (h : Heard) (k : Known) : List (ℕ × ℕ × KL.Made) → M Known
  | [] => pure k
  | (i, l, m) :: rest => do
    let leaf ← (label seed counts l).leaf h m
    (·.set i leaf) <$> leaves seed counts h k rest

/-- A choice: short labels that follow one another are hashed together. It gives the run's strings before label l, and from it on. -/
def run (counts : List ℕ) (l : ℕ) : ℕ × ℕ :=
  let short (n : ℕ) : Bool := n ≤ 256
  if short (counts.getD l 0) then ((counts.take l).foldl (fun s n => if short n then s + n else 0) 0, ((counts.drop l).takeWhile short).sum)
  else (0, counts.getD l 0)
/-- A register with the label's first n coins, and their place in it. It begins around.1 strings early, and goes on for around.2. -/
def Label.coins (c : Label) (h : Heard) (n : ℕ) (around : ℕ × ℕ) : M (Reg × ℕ) := do
  need (n ≤ c.count ∧ around.1 ≤ c.first ∧ n ≤ around.2) "coins: the label is too short"
  if c.first + n ≤ h.coins then pure (h.table, h.first + c.first) else (·, around.1) <$> emit .coin 1 [c.seed] [c.first - around.1, around.1 + around.2]

/-- The first coin, which comes with its run only if that takes no further hashing. -/
def firstCoin (k : Known) (name : KL.Name) : M (Reg × ℕ) := do
  let q ← found k.draws[name.1]? s!"coins: no draw {name.1}"
  let around := run q.2.1 name.2
  (label q.1 q.2.1 name.2).coins q.2.2 1 (if around.1 + around.2 ≤ 8 then around else (0, 1))
/-- A choice: a schedule inverts one coin of nearly every draw, so this label's first coins in 64 rounds share one inversion. -/
def company (k : Known) (name : KL.Name) : List KL.Name :=
  ((List.range' (name.1 / 64 * 64) 64).filter fun now => k.draws[now]?.any fun q => 0 < q.2.1.getD name.2 0).map (·, name.2)
end Draws
open Draws

def draw (k : Known) (seed : Reg) (now : ℕ) (counts : List ℕ) (made : List (ℕ × ℕ × KL.Made)) (h : Heard := default) : M Known :=
  leaves seed counts h { k with draws := k.draws.insert now (seed, counts, h) } made
/-- A register, the place in it of the label's first coin, and the label's count. -/
def coins (k : Known) (name : KL.Name) : M (Reg × ℕ × ℕ) := do
  let q ← found k.draws[name.1]? s!"coins: no draw {name.1}"
  let c := label q.1 q.2.1 name.2
  (fun r => (r.1, r.2, c.count)) <$> c.coins q.2.2 c.count (run q.2.1 name.2)
/-- The register and place of the label's first coin to the power p - 2. -/
def inverseCoin (k : Known) (name : KL.Name) : M (Reg × ℕ) := do
  let names := company k name
  need (name ∈ names) s!"inverseCoin: no coin {name}"
  let all ← names.mapM (firstCoin k)
  (·, names.idxOf name) <$> emit .coin 0 (all.map (·.1)) (all.map (·.2))
end FV.Low
