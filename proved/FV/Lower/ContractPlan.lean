-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The order in which a job's factors are multiplied. Nothing here is proved: a poor choice costs speed, or makes the lowering fail. -/
import FV.Lower.Job
namespace FV.Low.Contract
open KL (Var)

/-- The price of an instruction as such, in half products. -/
def instruction : ℕ := 80
def isGather (f : Fac) : Bool := f.kind matches .gather ..
def register (f : Fac) : Reg := match f.kind with | .table r _ | .gather r .. => r | _ => 0
def variablesOf (fs : List Fac) : List Var := (fs.flatMap Fac.vars).eraseDups

/-! The next three orders don't depend on the variables' names, so that equal products become equal instructions. -/

/-- Older registers come first, since products of these are the likeliest to be there already. -/
def older (f g : Fac) : Bool := register f < register g || register f = register g && f.args.map (·.c) ≤ g.args.map (·.c)
def larger (f g : Fac) : Bool := let a := vol (variablesOf [f]); let b := vol (variablesOf [g]); b < a || a = b && older f g
/-- Variables by falling strides in the first factor, those that it lacks before all, and so on with the next factor. -/
def slower (fs : List Fac) (u v : Var) : Bool :=
  let key v := fs.flatMap fun f => f.args.reverse.map fun a => let m := (a.weight v).natAbs; if m = 0 then 1 <<< 60 else m
  key v ≤ key u

/-- A factor's number, and its variables as a set of bits. -/
structure Item where
  (id mask : ℕ) (gather : Bool)
deriving Inhabited
def union (l : List Item) : ℕ := l.foldl (· ||| ·.mask) 0

/-- sizes are the variables' ranges, and those outside gone aren't summed. -/
structure Plan where
  (sizes : Array ℕ) (gone : ℕ) (items : List Item) (next : ℕ)
  /-- Sums of one factor, a gather too, take no products. -/
  adds : Bool := false
  steps : Array (List ℕ) := #[]
  cost : ℕ := 0
deriving Inhabited
namespace Plan
def size (p : Plan) (mask : ℕ) : ℕ := p.sizes.size.fold (fun i _ n => if mask.testBit i then n * p.sizes[i] else n) 1
def others (p : Plan) (picked : List Item) : List Item := p.items.filter fun a => picked.all (·.id ≠ a.id)
/-- The variables that a step on these items sums. -/
def own (p : Plan) (picked : List Item) : ℕ := let m := union picked &&& p.gone; m ^^^ (m &&& union (p.others picked))
/-- The cost of a step on so many factors, in half products: its loop, its result, and the instruction itself. -/
def price (p : Plan) (factors loop result : ℕ) : ℕ := (factors * p.size loop + 2 * p.size result) / (if p.adds ∧ factors = 1 then 3 else 1) + instruction
def step (p : Plan) (picked : List Item) : Plan × Item := let new : Item := ⟨p.next, union picked ^^^ p.own picked, false⟩
  ({ p with
    items := p.others picked ++ [new], next := p.next + 1, steps := p.steps.push (picked.map (·.id))
    cost := p.cost + p.price picked.length (union picked) new.mask }, new)
/-- A nest takes only one gather. -/
def oneGather (p : Plan) : List Item → Plan × List Item
  | [a, b] => if a.gather && b.gather then
      let (a, b) := if p.size a.mask ≤ p.size b.mask then (a, b) else (b, a); let (p, a) := p.step [a]; (p, [a, b])
    else (p, [a, b])
  | l => (p, l)

def least {α : Type} [Inhabited α] (key : α → ℕ) : List α → α
  | [] => default
  | a :: l => (l.foldl (fun best b => let k := key b; if k < best.1 then (k, b) else best) (key a, a)).2
def pairs {α : Type} : List α → List (α × α) | [] => [] | a :: l => l.map (a, ·) ++ pairs l

/-- Multiplies until n of these items are left: scalars first, then the cheapest pair. -/
partial def together (p : Plan) (l : List Item) (n : ℕ) : Plan × List Item :=
  if l.length ≤ max n 1 then p.oneGather l else
  let (a, b) := match l.filter (·.mask = 0) with | a :: b :: _ => (a, b) | _ => least (fun q => p.size (q.1.mask ||| q.2.mask)) (pairs l)
  let (p, two) := p.oneGather [a, b]; let (p, new) := p.step two
  together p (l.filterMap fun c => if c.id = a.id then some new else if c.id = b.id then none else some c) n

/-- Sums the variables, each time the one whose factors have the fewest entries together. -/
partial def eliminate (p : Plan) : Plan :=
  let left := union p.items &&& p.gone
  if left = 0 then p else
  let having v := p.items.filter (·.mask.testBit v)
  let on := having (least (fun v => p.size (union (having v))) ((List.range p.sizes.size).filter left.testBit))
  -- A short sum of one table takes a second along, if that shortens the result.
  let on := match on with
    | [a] => let n := p.size (p.own on)
      if n < 4 ∧ !p.adds then on ++ (((p.others on).mergeSort fun b c => p.size c.mask ≤ p.size b.mask).find? fun b => b.mask &&& a.mask = b.mask && n < p.size (p.own [a, b])).toList else on
    | _ => on
  let (p, on) := p.together on 2
  eliminate (p.step on).1

inductive Tree | item (a : Item) | step (l : List Tree)
deriving Inhabited
structure Way where
  (cost mask : ℕ) (gather : Bool) (tree : Tree)
deriving Inhabited
/-- The cheapest way to make one item of these, found subset by subset. -/
def cheapest (p : Plan) (l : Array Item) : Way := Id.run do
  let all := (1 <<< l.size) - 1
  let masks := l.foldl (fun masks a => masks ++ masks.map (· ||| a.mask)) #[0]
  let mut ways : Array (List Way) := #[[]]
  for set in [1:all + 1] do
    let own := masks[set]! &&& p.gone
    let left := masks[set]! ^^^ own ^^^ (own &&& masks[all ^^^ set]!)
    if set &&& (set - 1) = 0 then
      let a := l[set.log2]!
      let laid : List Way := if a.gather || left ≠ a.mask then [⟨p.price 1 a.mask left, left, false, .step [.item a]⟩] else []
      ways := ways.push (⟨0, a.mask, a.gather, .item a⟩ :: laid)
    else
      let mut best : Option Way := none
      let mut part := (set - 1) &&& set
      while set ^^^ part < part do
        for a in ways[part]! do
          for b in ways[set ^^^ part]! do
            if !(a.gather && b.gather) && best.all (a.cost + b.cost < ·.cost) then
              let cost := a.cost + b.cost + p.price 2 (a.mask ||| b.mask) left
              if best.all (cost < ·.cost) then best := some ⟨cost, left, false, .step [a.tree, b.tree]⟩
        part := (part - 1) &&& set
      ways := ways.push best.toList
  return ways[all]!.head!
partial def grow (p : Plan) : Tree → Plan × Item
  | .item a => (p, a)
  | .step l => let (p, picked) := l.foldl (fun q t => let (p, a) := grow q.1 t; (p, a :: q.2)) (p, []); p.step picked

/-- The greedy order, whose products are more often shared with other jobs, unless another is clearly cheaper. -/
def contract (p : Plan) : Plan :=
  let tables (p : Plan) := p.items.filter (·.mask ≠ 0)
  let greedy := p.eliminate; let l := tables p
  if l.length < 3 ∨ 9 < l.length then greedy else
  let cost := (greedy.together (tables greedy) 1).1.cost
  if cost < 3000 then greedy else let way := p.cheapest l.toArray; if 20 * way.cost < 19 * cost then (p.grow way.tree).1 else greedy
end Plan

/-- Steps that leave at most n factors of the product of fs, which is summed over gone. The factors have the numbers 0, 1, ..., and a step lists one or two
of them, whose product gets the next number. With n = 0 it only does the sums, if they leave single entries to be multiplied, and with n = 3 in any case. -/
def plan (adds : Bool) (fs : List Fac) (gone : List Var) (n : ℕ) : List (List ℕ) :=
  let vs := (variablesOf fs).mergeSort (·.name ≤ ·.name)
  let mask (us : List Var) := vs.foldr (fun v m => 2 * m + if v ∈ us then 1 else 0) 0
  let items := (fs.zipIdx.mergeSort fun a b => older a.1 b.1).map fun (f, i) => (⟨i, mask f.vars, isGather f⟩ : Item)
  let p := Plan.contract { sizes := (vs.map (·.top + 1)).toArray, gone := mask gone, items, next := fs.length, adds }
  if n % 3 = 0 then (if n = 3 ∨ 2 ≤ p.items.countP (·.mask = 0) then p.steps.toList else []) else
  -- The caller's nest can do the last step itself, and spare a copy.
  if p.items.length < n then p.steps.pop.toList else (p.together p.items n).1.steps.toList

/-- The variables that factors join to vs, if these avoid the barred ones. -/
partial def joined (fs : List Fac) (barred vs : List Var) : Option (List Var) :=
  let more := (variablesOf (fs.filter (·.vars.any (· ∈ vs)))).filter (· ∉ vs)
  if more.isEmpty then some vs else if more.any (· ∈ barred) then none else joined fs barred (vs ++ more)

/-- Whether f goes into the vector that m multiplies. With a matrix of few rows, all that isn't joined to the barred variables does:
a client's noise occurs in several claims, in all but one of them with a factor 0, and its instruction skips a vector of zeros. -/
def inVector (m : Implicit) (fs : List Fac) (barred column : List Var) (f : Fac) : Bool := !(f.kind matches .matrix _) &&
  match joined fs barred column with
  | none => f.vars.any (· ∈ column)
  | some side => let hot := (fs.filter (·.kind matches .byte ..)).flatMap Fac.vars  -- one-hots are left for a later pass
    if m.rows ≤ 65536 then let far := (joined fs [] (barred ++ hot)).getD []; f.vars.all (· ∉ far) else f.vars.any (· ∈ side)
end FV.Low.Contract
