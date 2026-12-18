-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The search for a normal form, after plan/moves/algebra.py. Nothing here needs trust: the types carry the proofs. -/
import KL.ConformSame
namespace Readable.Conform
open KL
deriving instance Hashable for Var, Aff, Head

def alone : Aff → Option Var | ⟨0, [(1, v)]⟩ => some v | _ => none
def excess (a b : Aff) : Aff := plain ⟨a.c - b.c, a.ms.map fun (m, v) => (m - b.weight v, v)⟩
def digits (a : Aff) (base : ℕ) : Aff × Aff :=
  (⟨a.c / base, a.ms.filterMap fun (m, v) => if m % base = 0 then some (m / base, v) else none⟩,
    ⟨a.c % base, a.ms.filter (·.1 % base ≠ 0)⟩)
/-- m v can be split into a multiple of the base and a part below it. -/
def straddles (m : ℕ) (v : Var) (base : ℕ) : Bool :=
  m < base ∧ base < m * (v.top + 1) ∧ base % m = 0 ∧ (v.top + 1) % (base / m) = 0
def above (vs : List Var) : ℕ := vs.foldl (fun n v => max n (v.name + 1)) 0
def unused (t : KL.Term) : ℕ := max (above t.vars) (above t.bound)
def put (v : Var) (a : Aff) : List Factor → List Factor := subAll (Function.update var v a)
def isTie (f : Factor) : Bool := f.1 = .tie 0
def hasVar (v : Var) (f : Factor) : Bool := f.2.any (·.ms.any (·.2 = v))
def ceilDiv (a : ℤ) (m : ℕ) : ℤ := -(-a / m)

namespace Cell
variable {S : Scope} {first : KL.Term} (x : Cell S first)
abbrev Found (S : Scope) (first : KL.Term) := Option (Sum S [first])
def last (v : Var) : Cell S first := x.bind (x.1.bound.erase v ++ [v])
def split (v : Var) (n : ℕ) : Option (Cell S first) := let k := unused x.1
  (x.last v).rw (.split ⟨(v.top + 1) / n - 1, k⟩ ⟨n - 1, k + 1⟩)
def cut (v : Var) (n : ℕ) : Found S first := let k := unused x.1; (x.last v).rewrite (.cut ⟨n - 1, k⟩ ⟨v.top - n, k⟩)
/-- Sums w away against the first factor. -/
def eliminate (w : Var) : Option (Cell S first) := do
  let (_, [a, b]) :: _ := x.1.fs | none
  let x ← if b = var w then pure x else x.rw (.retie b a)
  let x := x.last w
  let (_, [a, _]) :: rest := x.1.fs | none
  x.rw (.back ⟨x.1.coef, x.1.bound.dropLast, put w a rest⟩ (.copy a w rest))
def easyTie (i : ℕ) (a b : Aff) : Option (Cell S first) :=
  if a = b then (x.front i).rw .untie else
  let less := excess a b
  if less ≠ a then (x.front i).rw (.retie less (excess b a)) else
  [(a, b), (b, a)].findSome? fun (u, y) => do
    let w ← alone y; guard (w ∈ x.1.bound ∧ u.most ≤ w.top); (x.front i).eliminate w
def byDigits (i : ℕ) (a b : Aff) : Option (Cell S first) :=
  let bases := (a.ms ++ b.ms).flatMap (fun p => [p.1, p.1.gcd (a.c + b.c)]) ++
    a.ms.flatMap fun p => b.ms.flatMap fun q => [p.1.lcm q.1, p.1.gcd q.1]
  (bases.filter fun n => 1 < n ∧ n ≤ max a.most b.most).eraseDups.mergeSort.findSome? fun base => do
    let cuts := (a.ms ++ b.ms).filter fun (m, v) => straddles m v base ∧ v ∈ x.1.bound
    let low (u : Aff) := u.c % base +
      (u.ms.map fun q => if q.1 % base = 0 then 0 else if q ∈ cuts then base - q.1 else q.1 * q.2.top).sum
    guard (low a < base ∧ low b < base)
    let y ← cuts.foldlM (fun y (m, v) => y.split v (base / m)) (x.front i)
    let (_, [a, b]) :: _ := y.1.fs | none
    let (a1, a2) := digits a base; let (b1, b2) := digits b base
    y.rw (.digits base a1 a2 b1 b2)
/-- A free variable beside others gets a bound copy, if that can be cut into digits. -/
def loosen (i : ℕ) (a b : Aff) : Option (Cell S first) := [a, b].findSome? fun u => do
  let _ :: _ :: _ := u.ms | none
  u.ms.findSome? fun (m, v) => do
    guard (v ∉ x.1.bound ∧ (a.ms ++ b.ms).any (straddles m v ·.1))
    let w : Var := ⟨v.top, unused x.1⟩; let new (c : Aff) := c.sub (Function.update var v (var w))
    (← x.rw (.copy (var v) w (put v (var w) x.1.fs))).byDigits (i + 1) (new a) (new b)
/-- The leading variable keeps only the values that can meet the other side. -/
def narrow (a b : Aff) : Found S first := [(a, b), (b, a)].findSome? fun (u, y) => do
  let (m, w) ← y.ms.head?; guard (w ∈ x.1.bound)
  [ceilDiv (u.c - y.most) m + w.top, ceilDiv (u.most + 1 - y.c) m].findSome? fun n : ℤ => do
    guard (0 < n ∧ n ≤ w.top); x.cut w n.toNat
/-- So does a bound copy of a free one that leads others. -/
def tighten (a b : Aff) : Found S first := [(a, b), (b, a)].findSome? fun (u, y) => do
  let (m, v) :: _ :: _ := y.ms | none
  guard (v ∉ x.1.bound ∧ ceilDiv (u.most + 1 - y.c) m ≤ v.top)
  let w : Var := ⟨v.top, unused x.1⟩
  (← x.rw (.copy (var v) w (put v (var w) x.1.fs))).cut w (ceilDiv (u.most + 1 - y.c) m).toNat
/-- The other factors take the value of a free variable. -/
def spread (i : ℕ) (a b : Aff) : Option (Cell S first) := do
  let ways := [(a, b), (b, a)].filterMap fun (u, y) => (alone y).filter (u.most ≤ ·.top)
  let v ← ways.find? fun v => ways.all (·.name ≤ v.name)
  let y := x.front i; guard (y.1.fs.tail.any (hasVar v))
  let w : Var := ⟨v.top, unused y.1⟩
  ((← y.rw (.copy (var v) w (put v (var w) y.1.fs))).front 1).eliminate w
/-- Where a multiple of the longer side of a tie occurs, the shorter takes its place. -/
def prefer (i : ℕ) (a b : Aff) : Option (Cell S first) := do
  let size (u : Aff) := u.ms.length :: u.c :: u.ms.flatMap fun (m, v) => [m, v.top]
  guard (size a ≠ size b ∧ 1 < a.ms.length ∧ 1 < b.ms.length); let long := if size a < size b then b else a
  let (n, lead) :: _ := long.ms | none
  let y := x.front i; let w : Var := ⟨max a.most b.most, unused y.1⟩
  let new (u : Aff) : Aff := let m := u.weight lead / n
    if 0 < m ∧ m * long.c ≤ u.c ∧ long.ms.all fun (k, v) => u.weight v = m * k then
      ⟨u.c - m * long.c, (m, w) :: u.ms.filter (·.2 ∉ long.vars)⟩ else u
  let fs := y.1.fs.map fun f => (f.1, f.2.map new); guard (fs.tail.any (hasVar w))
  ((← y.rw (.copy long w fs)).front 1).eliminate w
/-- Makes one variable of two that only occur as its digits. -/
def merge : Option (Cell S first) := do
  let t := x.1; let _ :: _ :: _ := t.bound | none
  let args := (t.fs.filter (!·.1 matches .bit ..)).flatMap (·.2)
  let places := t.bound.map fun v => (v, args.map (·.weight v))
  places.findSome? fun (low, l) => do
    guard (l.any (· ≠ 0)); let size := low.top + 1
    let (high, _) ← places.find? (·.2 = l.map (· * size))
    let m := size.log2; let both := radix [high, low]
    let apart (f : Factor) : Bool := f.1 matches .bit .. ∧ f.2.any fun a => a.weight high ≠ size * a.weight low
    let y ← (t.fs.filter apart).foldlM (init := x) fun y f => do
      let (.bit k b, [a]) := f | none
      guard (size = 2 ^ m ∧ (a = var high ∨ a = var low ∧ b < m))
      let y := y.front (y.1.fs.idxOf f)
      y.rw (.back { y.1 with fs := (.bit k (if a = var high then b + m else b), [both]) :: y.1.fs.tail }
        (.bitOf m (var high) (var low)))
    let w : Var := ⟨(high.top + 1) * size - 1, unused t⟩; let rest := (t.bound.erase high).erase low
    let fs := put low (var w) (put high (num 0) y.1.fs)
    (← y.rw (.order (rest ++ [high, low]) (put w both fs))).rw (.back ⟨t.coef, rest ++ [w], fs⟩ (.split high low))
def powers (i : ℕ) : Factor → Found S first
  | (.vec _, [⟨0, []⟩]) => (x.front i).rewrite .bitAt
  | (.bit _ 0, [⟨0, []⟩]) => none
  | (.bit _ b, [a]) => if a.c >>> b = a.most >>> b then ((x.front i).unset.map sum <|> (x.front i).rewrite .bitAt) else
      if (alone a).isSome then none else
      (List.range' 1 a.most.log2).findSome? fun m => let (high, low) := digits a (2 ^ m)
        if low.most < 2 ^ m then (x.front i).rewrite (.bitOf m high low) else none
  | (.pow _ 0, _) => (x.front i).rewrite .untie
  | (.pow k _, _) => both fun | (.pow j _, _) => j.1 = k.1 && j.2 = k.2 | _ => false
  | (.power a, n :: as) => (both fun g => g.1 = .power a ∧ g.2.tail = as) <|> let c := x.1.coef.natAbs
      ((x.front i).twos (if a = 6 then min n.c (c - (c &&& (c - 1))).log2 else n.c)).map sum
  | _ => none
where @[specialize] both (like : Factor → Bool) : Found S first := do
  let j ← (x.1.fs.drop (i + 1)).findIdx? like; ((x.front (i + 1 + j)).front (i + 1)).rewrite .powers
/-- One step towards the normal form, on a tidy term. -/
def simplify : Found S first :=
  let t := x.1; let all := t.fs.zipIdx
  let ties := all.filterMap fun | ((.tie 0, [a, b]), i) => some (i, a, b) | _ => none
  if t.coef = 0 then x.rewrite .vanish else
  (ties.findSome? fun (i, a, b) => if a.most < b.c ∨ b.most < a.c then (x.front i).rewrite .vanish else none) <|>
  (t.bound.findSome? fun v => if t.fs.any (hasVar v) then none else (x.last v).rewrite .count) <|>
  (ties.findSome? fun (i, a, b) => (x.easyTie i a b).map sum) <|> x.merge.map sum <|>
  (ties.findSome? fun (i, a, b) => (x.byDigits i a b).map sum <|> x.narrow a b <|> (x.spread i a b).map sum) <|>
  (all.findSome? fun (f, i) => x.powers i f) <|>
  ties.findSome? fun (i, a, b) => (x.loosen i a b <|> x.prefer i a b).map sum <|> x.tighten a b
/-- Sums over at most so many values are written out, and a few factors 1 - r. Variables of which only bits are read fall apart. -/
def writeOut (most : ℕ) : Found S first := let unset (f : Factor) : Bool := f matches (.bit _ 0, [⟨0, []⟩])
  (if x.1.fs.countP unset ≤ most + 2 then (x.1.fs.findIdx? unset).bind fun i => (x.front i).rewrite .bitAt else none) <|>
  if most = 0 then none else
  let inBits := x.1.bound.filter fun v => x.1.fs.all fun f => f.1 matches .bit .. ∨ !hasVar v f
  (inBits.findSome? fun v => if 1 < v.top ∧ v.top % 2 = 1 then (x.split v 2).map sum else none) <|>
  x.1.bound.findSome? fun v => if v.top < most ∧ (v ∉ inBits ∨ inBits.length < 4) then x.cut v ((v.top + 1) / 2) else none
end Cell

def sorted (l : List UInt64) : List UInt64 := l.mergeSort
/-- An order of the bound variables that like terms share: colours are refined by where a variable occurs. -/
def ranked (t : KL.Term) : ℕ → List UInt64 → ℕ → List Var
  | 0, _, _ => t.bound
  | fuel + 1, colours, classes =>
    let found := colours.eraseDups.length
    if found = colours.length then ((t.bound.zip colours).mergeSort (·.2 ≤ ·.2)).map (·.1) else
    let colour (v : Var) := ((t.bound.zip colours).lookup v).getD (hash (v, 7))
    let seen := t.fs.flatMap fun f =>
      let args := f.2.map fun a => hash (a.c, sorted (a.ms.map fun (m, v) => hash (m, colour v)))
      let whole := hash (f.1, if isTie f then sorted args else args)
      (f.2.zip args).zipIdx.flatMap fun ((a, h), i) => a.ms.map fun (m, v) => (v, hash (whole, if isTie f then h else hash i, m))
    -- If nothing was refined, the rest are symmetric, and any may go first.
    let pick := if found ≠ classes then none else (sorted (colours.filter (colours.count · > 1))).head?.map colours.idxOf
    ranked t fuel (t.bound.zipIdx.zipWith (fun (v, i) c =>
      hash (c, pick == some i, sorted ((seen.filter (·.1 = v)).map (·.2)))) colours) found
/-- Like terms become equal. Free variables have names under n. -/
def Cell.named {S first} (x : Cell S first) (n : ℕ) : Cell S first :=
  let y := if x.1.bound.isEmpty then x else
    let y := x.bind (ranked x.1 99 (x.1.bound.map (hash ·.top)) 0); ((y.number n).map (·.tidy)).getD y
  (y.turn (hash · < hash ·)).sort hash

/-- place names the rule by which an array is to be unfolded. -/
def step (S : Scope) (place : ℕ → Option ℕ) (n most : ℕ) (t : KL.Term) : Sum S [t] ⊕ Cell S t :=
  let x := (Cell.start t).reduce.tidy
  let unfolded (_ : Unit) := x.1.fs.zipIdx.findSome? fun
    | ((.leaf a, _), i) => (place a).bind ((x.front i).unfold · (unused x.1))
    | _ => none
  match x.simplify <|> unfolded () <|> x.writeOut most with
  | some r => .inl r
  | none => .inr (x.named n)
def Sum.normal {S a} (x : Sum S a) (place : ℕ → Option ℕ) (n fuel : ℕ) (most := 0) : Sum S a :=
  x.settle (step S place n most) (fun t => hash (t.bound, t.fs)) fuel
end Readable.Conform
