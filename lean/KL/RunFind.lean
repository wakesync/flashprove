-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunFind.lean: the untrusted choice of the next step. Nothing is proved of it. -/
import KL.RunGo
import ThirdParty.Mathlib.Sort
namespace KL.Run

inductive Look | look (n : ℕ) | fn | bits | bit (b : ℕ) | tie (b : ℕ) | pick | pow | mat | byte | vec | tens (L : ℕ) | out | via
deriving DecidableEq, Repr, Inhabited
/-- What the choice sees of factor j. -/
structure Seen where
  (j : ℕ) (k : Look) (x y : Aff) (vs : List Var)
  tile : ℕ := 1
deriving Repr
def fresh (l : List Var) : List Var → List Var | [] => l.reverse | v :: vs => fresh (if v ∈ l then l else v :: l) vs
@[noinline] def big : ℕ := 2 ^ 52
def Node.seen {F : Type} [Add F] [Mul F] [Zero F] [One F] [Loops F] (hole : Var) (j : ℕ) (n : Node F) : Seen :=
  ⟨j, if n.has hole then .out else match n.k with
    | .look d => .look d.size | .fn _ => .fn | .bits _ => .bits | .bit _ b => .bit b | .tie b => .tie b | .pick _ => .pick | .pow _ => .pow | .mat _ => .mat
    | .byte .. => .byte | .vec _ | .vecs _ => .vec | .tens (.step L ..) => .tens L | .tens _ => .tens 0 | .via .. => .via, n.x, n.y, if n.y.ms.isEmpty ∧ n.x.ms.length < 2 then n.x.vars else (fresh [hole] n.vars).tail, match n.k with | .mat M => M.tile | .tens t => t.most | _ => 1⟩
def vol (vs : List Var) : ℕ := vs.foldl (fun a v => a * (v.top + 1)) 1
/-- Numbers for pulling these factors one after the other. -/
def inTurn (ns : List Seen) : List ℕ := (ns.foldl (fun (q : List ℕ × List ℕ) n => (n.j :: q.1, (n.j - (q.1.filter (· < n.j)).length) :: q.2)) ([], [])).2.reverse
def Seen.guard (n : Seen) : Bool := match n.k with | .tie _ | .pick => true | _ => false
def Seen.table (n : Seen) : Bool := match n.k with | .look _ | .tens _ => true | _ => false
def union (ns : List Seen) : List Var := match ns with | [n] => n.vs | _ => fresh [] (ns.flatMap (·.vs))
def minus (a b : List Var) : List Var := a.filter (· ∉ b)
def sortBy {α : Type} (f : α → ℕ) (l : List α) : List α := match l with | [] | [_] => l | _ => (l.foldr (fun a => slot (f a, a)) []).map (·.2)
def least {α : Type} (f : α → ℕ) : List α → Option α
  | [] => none
  | a :: l => some (l.foldl (fun b c => let k := f c; if k < b.1 then (k, c) else b) (f a, a)).2
/-- a as base times the first plus the second. -/
def divide (base : ℕ) (a : Aff) : Aff × Aff := let q := a.ms.partition (·.1 % base = 0)
  (⟨a.c / base, q.1.map fun m => (m.1 / base, m.2)⟩, ⟨a.c % base, q.2⟩)
def heavy (a : Aff) : List Var := ((sortBy (·.1) a.ms).map (·.2)).reverse

/-- An order of the loops after those placed, the turns of the last, and the cost. -/
def arrange (g : List Seen) (placed all : List Var) : List Var × ℕ × ℕ := Id.run do
  let mut order := placed; let mut turns := vol placed; let mut pair : List Var := []; let mut hits := 0
  for n in g.filter (·.guard) do
    let x := minus (heavy n.x) (order ++ pair); let y := minus (heavy n.y) (order ++ pair)
    let flip := n.k ≠ .pick ∧ vol y < vol x
    let (x, y, a, b) := if flip then (y, x, n.y, n.x) else (x, y, n.x, n.y)
    let y := minus y x
    let room := (y.map fun v => b.weight v * v.top).sum + 1
    let wide := match n.k with | .tie k => 2 ^ k | _ => 1
    match x.getLast?, y.getLast? with
    | some u, some v =>
      if n.k = .tie 0 ∧ pair.isEmpty ∧ a.weight u = 1 ∧ b.weight v = 1 ∧ 8 ≤ min u.top v.top ∧ g.all fun m => m.j = n.j ∨ !m.guard ∨ u ∉ m.vs ∧ v ∉ m.vs then
        pair := [u, v]; order := order ++ x.dropLast ++ y.dropLast; turns := turns * vol x
      else if n.k = .pick ∧ pair.isEmpty ∧ b.weight v = 1 ∧ b.weight u = 0 ∧ 8 ≤ u.top ∧ vol y.dropLast ≤ 16 then
        pair := [u, v]; order := order ++ x.dropLast ++ y.dropLast; turns := turns * vol x * vol y.dropLast; hits := (b.most - b.c) / (v.top + 1) + 1
      else order := order ++ x ++ y; turns := turns * vol x * max 1 (min (vol y) (vol y * wide / room))
    | _, _ => order := order ++ x ++ y; turns := turns * vol x * max 1 (min (vol y) (vol y * wide / room))
  let run (v : Var) := g.foldl (fun r n => match n.k with
    | .tens _ => if n.x.weight v = 0 then r else min r (1024 / n.x.weight v + 1) | .pow => if n.y.weight v = 0 then r else 1 | _ => r) (v.top + 1)
  let rest := sortBy (fun v => min (run v) 256 * big + (big - (g.map (·.x.weight v)).sum)) (minus all (order ++ pair))
  turns := turns * vol rest
  let lasts := if pair.isEmpty then rest.getLast?.toList else pair
  let n := (lasts.map (·.top + 1)).foldl min big; let moving := g.filter fun m => !m.guard ∧ lasts.any (· ∈ m.vs)
  let step (m : Seen) := (lasts.map m.x.weight).sum
  let quick : Bool := match (moving.map Seen.k : List Look) with
    | [] | [.pow] => true | [.tens _] | [.tens _, .tens _] => true | [.pow, .tens _] => moving.all fun m => if m.k = .pow then lasts.all (m.y.weight · = 0) else step m = 1 | _ => false
  let each := (moving.map fun m => match m.k with | .look s => if 2 ^ 18 < s ∧ 1 < step m then 12 else 1 | .tens _ | .byte | .via => 1 | .pow => if lasts.all (m.y.weight · = 0) then 1 else 60 | .vec => 20 | .mat => 200 | _ => 8).sum
  let cost := if 0 < hits then turns + turns / hits * 10 * g.length else if lasts.isEmpty then turns * (10 + 8 * g.length) else if quick = true then turns / n * (60 + min n (3000 + if moving.all (·.table) then n / 32 else 0))
    else turns * (if 3 < moving.length then 4 * each else each) + turns / (lasts.map run).foldl min n * 60
  return (order ++ rest ++ pair, cost, turns)
def rank (n : Seen) : ℕ := match n.k with | .tie _ => 0 | .pick => 1 | .tens _ => 3 | .look _ => 4 | _ => 2
/-- A step that sums vs out of the factors g, and its cost. -/
def summing (g : List Seen) (vs : List Var) : Go × ℕ :=
  let g := sortBy rank g; let all := union g; let us := sortBy (fun v => big - (g.map (·.x.weight v)).sum) (minus all vs)
  let a := arrange g us all; let b := arrange g [] all
  let first (order : List Var) := sortBy (fun n => if n.guard ∧ (order.reverse.take 2).all (· ∈ n.vs) then 0 else 1) g
  if g.any (·.guard) ∧ 2 * (b.2.1 + 10 * b.2.2) < a.2.1 then (.spread (inTurn (first b.1)) us vs b.1, b.2.1 + vol us + 10 * b.2.2) else
    let lasts := a.1.getLast?.toList; let moving := g.filter fun n => !n.guard ∧ lasts.any (· ∈ n.vs)
    let slow := moving.find? fun n => !n.table ∧ n.k ≠ .mat ∧ n.k ≠ .bits ∧ (if n.k = .vec then 2 else 8) * vol n.vs ≤ a.2.2 ∧ 20 * vol n.vs ≤ a.2.1
    let two := least (fun q : List Seen => vol (union q)) (if moving.length < 3 then [] else moving.flatMap fun n => (moving.filter (n.j < ·.j)).map ([n, ·]))
    let cost := a.2.1 + 10 * vol us
    match slow, two.filter fun q => 4 * vol (union q) ≤ a.2.2 ∧ 10 * vol (union q) ≤ a.2.1 with
    | some n, _ => (.sum [n.j] n.vs [] (2 ^ 21 < vol n.vs), cost)
    | _, some q => (.sum (inTurn q) (a.1.filter (· ∈ union q)) [] (2 ^ 21 < vol (union q)), cost)
    | _, _ => (.sum (inTurn (first a.1)) us (a.1.drop us.length) (2 ^ 26 < cost), cost)

/-- Steps toward one variable in place of two. -/
def merging (name : ℕ) (ns : List Seen) (pure : Bool) (v1 v2 : Var) : List Go := let L := v2.top + 1
  let odd := ns.filter fun n => n.x.weight v1 ≠ L * n.x.weight v2 ∨ n.y.weight v1 ≠ L * n.y.weight v2
  let q := odd.partition (v1 ∈ ·.vs)
  let ready (v : Var) (l : List Seen) : Bool := match l with | [] => true | [n] => n.table ∧ n.x.ms = [(1, v)] | _ => false
  if pure ∧ !odd.isEmpty ∨ !q.1.all (fun n => n.vs = [v1] ∧ n.k ≠ .out) ∨ !q.2.all (fun n => n.vs = [v2] ∧ n.k ≠ .out) then []
  else if !ready v1 q.1 then if v1.top < 2 ^ 18 then [.sum (inTurn q.1) [v1] []] else []
  else if !ready v2 q.2 then if v2.top < 2 ^ 18 then [.sum (inTurn q.2) [v2] []] else []
  else [.merge v1 v2 ⟨(v1.top + 1) * L - 1, name⟩]
def neighbours (bound : List Var) (a : Aff) : List (Var × Var) := sortBy (fun q => vol [q.1, q.2]) <| a.ms.flatMap fun m => a.ms.filterMap fun m' =>
  if m.1 = (m'.2.top + 1) * m'.1 ∧ m.2 ∈ bound ∧ m'.2 ∈ bound then some (m.2, m'.2) else none
def onTie (name : ℕ) (bound : List Var) (n : Seen) : List Go := let x := n.x; let y := n.y
  if x.most < y.c ∨ y.most < x.c then [.vanish n.j] else
  let c := min x.c y.c
  let cut (a b : Aff) : Aff := ⟨a.c - c, a.ms.filterMap fun m => if b.weight m.2 < m.1 then some (m.1 - b.weight m.2, m.2) else none⟩
  let a := cut x y; let b := cut y x; let d := max 1 ((a.ms ++ b.ms).foldl (fun g m => g.gcd m.1) (a.c + b.c))
  if a ≠ x ∨ b ≠ y ∨ d ≠ 1 then [.retie n.j d (divide d a).1 (divide d b).1] else
  let solve (a b : Aff) : List (Var × Go) := match a with
    | ⟨0, [(1, v)]⟩ => if v ∈ bound ∧ b.most ≤ v.top then [(v, .solve n.j v)] else [] | _ => []
  if let g :: _ := solve x y ++ solve y x then [g.2] else
  let narrow (x y : Aff) : List Go := y.ms.filterMap fun m => let v := m.2; let rest := y.most - m.1 * v.top
    let lo := (x.c - rest + m.1 - 1) / m.1; let hi := min v.top ((x.most - y.c) / m.1)
    if v ∈ bound ∧ lo ≤ hi ∧ (0 < lo ∨ hi < v.top) then some (.narrow n.j v ⟨hi - lo, name⟩ lo) else none
  let digits := ((x.ms ++ y.ms).map (·.1)).eraseDups.filterMap fun base => let a := divide base x; let b := divide base y
    if 1 < base ∧ a.2.most < base ∧ b.2.most < base then some (.digits n.j base a.1 a.2 b.1 b.2) else none
  let splits (x y : Aff) : List Go := x.ms.flatMap fun b => y.ms.filterMap fun m => let k := b.1 / m.1; let v := m.2
    if v ∈ bound ∧ 1 < k ∧ b.1 % m.1 = 0 ∧ k ≤ v.top ∧ (v.top + 1) % k = 0 ∧ (divide b.1 x).2.most < b.1 ∧ (divide b.1 y).2.most - m.1 * v.top < m.1
    then some (.split v ⟨(v.top + 1) / k - 1, name⟩ ⟨k - 1, name + 1⟩) else none
  digits ++ narrow x y ++ narrow y x ++ splits x y ++ splits y x
def bitRun (ns : List Seen) (n : Seen) : ℕ → List Seen
  | 0 => [n]
  | b + 1 => n :: match ns.find? fun m => m.k = .bit b ∧ m.x = n.x with | some m => bitRun ns m b | none => []
/-- The place that n picks can be put in for v. -/
def loose (bound : List Var) (ns : List Seen) (n : Seen) (v : Var) : Bool := v ∈ bound ∧ n.x.most - n.x.c ≤ 2 * vol n.x.vars ∧
  ∀ m ∈ ns, m.j = n.j ∨ v ∉ m.vs ∨ m.vs = [v] ∧ m.k ≠ .out ∨ m.k = .pow ∧ m.y.vars = [v] ∨ m.k = .pick ∧ m.x.vars = [v] ∧ v ∉ m.y.vars
/-- Picks at one index become one if their places are neighbours elsewhere, and a pick is cut in two if a digit of its place is loose. -/
def onPicks (name : ℕ) (bound : List Var) (ns : List Seen) : List Go := let ps := ns.filter (·.k matches .pick)
  (ps.flatMap fun n => ps.filterMap fun m => match n.y, m.y with
    | ⟨0, [(1, u)]⟩, ⟨0, [(1, v)]⟩ => let rest := ns.filter fun o => o.j ≠ n.j ∧ o.j ≠ m.j
      if n.j ≠ m.j ∧ n.x.ms = m.x.ms ∧ rest.any (fun o => (u, v) ∈ neighbours bound o.x ++ neighbours bound o.y) ∧ !(merging name rest false u v).isEmpty
      then some (.join n.j (if n.j < m.j then m.j - 1 else m.j) (v.top + 1)) else none
    | _, _ => none) ++
  ps.flatMap fun n => if n.y.ms.length < 2 then [] else n.y.ms.flatMap fun m => if loose bound ns n m.2 then
    [m.1, m.1 * (m.2.top + 1)].filterMap fun base => let q := divide base n.y; if 1 < base ∧ !q.1.ms.isEmpty ∧ !q.2.ms.isEmpty ∧ q.2.most < base then some (.cut n.j base q.1 q.2) else none else []
def onNode (lazy : Bool) (name : ℕ) (bound : List Var) (ns : List Seen) (n : Seen) : List Go :=
  let others (vs : List Var) := ns.filter fun m => m.j ≠ n.j ∧ m.vs.any (· ∈ vs)
  match n.k with
  | .pick => match n.y with
    | ⟨_, [(1, v)]⟩ => if loose bound ns n v then [.gather n.j v] else if v ∉ bound ∨ 2 * vol n.x.vars < n.x.most - n.x.c then [] else
      let odd := (others [v]).filter fun m => !(m.vs = [v] ∧ m.k ≠ .out ∨ m.k = .pow ∧ m.y.vars = [v])
      let stays (u : Var) : Bool := u = v ∨ u ∉ bound ∨ u ∈ n.vs ∨ let g := others [u]; g.any (·.k = .out) ∨ vol (union odd) * (u.top + 1) < vol (union g)
      if odd.isEmpty then [.gather n.j v] else if vol n.x.vars < 4096 ∨ odd.any (fun m => m.k = .out ∨ m.guard) ∨ !(union odd).all stays then []
      else if odd.all (·.k matches .look _) then [.gather n.j v] else if vol (union odd) ≤ 2 ^ 16 then [.sum (inTurn odd) (union odd) []] else []
    | y => (neighbours bound y).flatMap fun q => merging name ns false q.1 q.2
  | .mat => (let vs := n.y.vars; let w := others vs; match minus (union w) vs with
      | [s] => if s ∈ n.x.vars ∧ s.top < 16 ∧ vs ⊆ bound ∧ 2 ^ 12 < n.x.most ∧ w.all (!·.k matches .out) then [.each n.j (inTurn (n :: w)).tail vs s] else [] | _ => []) ++ (if n.x.most < n.y.most then [true, false] else [false, true]).filterMap fun left => let vs := (if left then n.x else n.y).vars; let w := sortBy rank (others vs); let all := (vs ++ union w).eraseDups
      if all ⊆ bound ∧ (others all).length = w.length ∧ w.all (·.k ≠ .out) then some (.via n.j (inTurn (n :: w)).tail left (arrange w [] all).1) else none
  | .bits => let low := (divide 8 n.x).2; let vs := heavy low; let w := others vs
      if low.same (radix vs) ∧ vs ⊆ bound ∧ 12 ≤ vol vs ∧ 256 * vol vs ≤ vol n.vs ∧ (vs.getLastD ⟨7, 0⟩).top % 8 ≠ 7 ∧ w.all fun m => m.k ≠ .out ∧ m.vs ⊆ vs then
        (match w, vs with | [m], [v] => [.pad m.j v ⟨v.top / 8 * 8 + 7, name⟩] | _, _ => []) ++ if w.map (·.x) = [radix vs] then [] else [.sum (inTurn w) vs []] else n.x.ms.flatMap fun m => let v := m.2; let w := others [v]
      if m.1 ≠ 1 ∨ v ∉ bound ∨ (v.top + 1) % 8 ≠ 0 ∨ vol n.vs < 64 * vol (union w) ∨ w.any (·.k = .out) ∨ (divide 8 n.x).2 ≠ var v then [] else match w with
        | [⟨j, .look _, z, _, _, _⟩] => if (divide 8 z).2 ≠ var v then [.sum [j] (minus z.vars [v] ++ [v]) []] else if v.top = 7 then [.bytes n.j (if n.j < j then j - 1 else j) v (divide 8 n.x).1 (divide 8 z).1]
            else [.split v ⟨(v.top + 1) / 8 - 1, name⟩ ⟨7, name + 1⟩]
        | w => [.sum (inTurn w) (minus (union w) [v] ++ [v]) []]
  | .pow => if lazy then [] else match n.x.ms with | m :: m' :: ms => [.peel n.j ⟨n.x.c, [m]⟩ ⟨0, m' :: ms⟩] | _ => []
  | _ => []

/-- Many small variables become one, through a list of the places that a table is read at. -/
def listing (free : List Var) (ns : List Seen) (n : Seen) : List Go := let ms := sortBy (big - ·.1) (n.x.ms.filter fun m => m.2 ∈ free ∧ m.2.top < 4); let vs := ms.map (·.2)
  let w := ns.filter fun m => m.j ≠ n.j ∧ m.vs.any (· ∈ vs)
  if !n.k matches .look _ ∨ vs.length < 4 ∨ 4096 < vol vs ∨ vol n.vs < 16 * vol vs ∨ w.any fun m => m.k = .out ∨ m.guard ∨ ¬ m.vs ⊆ vs then [] else
  if w.map (·.x) = [radix vs] then [.index n.j ⟨n.x.c, n.x.ms.filter (· ∉ ms)⟩ ms] else [.sum (inTurn w) vs []]
/-- Rows of a matrix under a product over bits are taken by tiles. -/
def tiling (name : ℕ) (bound : List Var) (ns : List Seen) (n : Seen) : List Go := let L := n.tile; let w := ns.filter fun m => m.j ≠ n.j ∧ m.vs.any (· ∈ n.x.vars)
  let high := sortBy (fun m => match m.k with | .bit b => 99 - b | _ => 0) (w.filter fun m => match m.k with | .bit b => L ≤ 2 ^ b | _ => false)
  if L < 2 ∨ n.x.most < 2 ^ 14 ∨ ¬ n.vs ⊆ bound ∨ w.any (·.x ≠ n.x) then [] else match n.x with
  | ⟨0, [(1, v)]⟩ => if w.all (·.k matches .bit _) then [.split v ⟨(v.top + 1) / L - 1, name⟩ ⟨L - 1, name + 1⟩] else []
  | x => if high.isEmpty then [.tile n.j (divide L x).1 (divide L x).2] else [.eq (inTurn high) L.log2 x]
/-- Stages of steps to try in turn. A lazy run stops at steps that cost much or lay a large table. -/
def next (lazy : Bool) (bound : List Var) (ns : List Seen) : List (Unit → List Go) :=
  let past (a : ℕ) (x : Aff) := x.ms.foldl (max · <| ·.2.name + 1) a; let name := ns.foldl (fun a n => past (past a n.x) n.y) (bound.foldl (max · <| ·.name + 1) 0)
  let ties := ns.filter (·.k matches .tie 0); let real : List Seen := ns.filter (!·.k matches .out); let kept := union (ns.filter (·.k matches .out))
  if ns.any (·.k matches .look 0) ∨ !lazy ∧ (vol bound * ns.length ≤ 64 ∨ bound.length = 1 ∧ ties.any fun n => n.vs = bound ∧ n.y.ms.isEmpty) ∧ ns.all (·.k matches .look _ | .tie _ | .out | .pick | .tens _ | .bit _) then [] else [
    fun _ => if bound.any (·.top = 0) then [.tidy] else [],
    fun _ => if !lazy ∧ kept.isEmpty then [] else match real.filter (·.vs.isEmpty) with | [] | [⟨_, .look _, _, _, _, _⟩] => [] | l => [.sum (inTurn l) [] []],
    fun _ => ns.flatMap fun n => if n.tile < 2 ∨ n.k ≠ .mat then [] else tiling name bound ns n,
    fun _ => ((least (fun n => match n.k with | .bit b => 999 - b | _ => 1000) ns).map fun n => match n.k with
      | .bit b => let l := bitRun ns n b; [.eq (inTurn l) (b + 1 - l.length) n.x] | _ => []).getD [],
    fun _ => ties.flatMap (onTie name bound),
    fun _ => if lazy ∨ ties.any (!·.vs.isEmpty) then [] else ns.filterMap fun n : Seen => let vs := minus (heavy n.y) n.x.vars; let w : List Seen := ns.filter fun m => m.j ≠ n.j ∧ m.vs.any (· ∈ vs)
      if n.k = .pick ∧ 1 < n.y.ms.length ∧ 16 ≤ vol n.x.vars ∧ (vs.all (· ∈ minus bound kept) && w.length < 3 && !w.isEmpty && w.all fun m => m.k matches .look _ ∧ m.vs ⊆ vs) then
        let us := heavy n.x; let u := us.getLastD ⟨0, 0⟩; let top (m : Seen) := (tops m.vs).foldl max 0
        match w, ns.filter fun m => m.j ≠ n.j ∧ u ∈ m.vs with
        | [a, b], [c] => some (if c.vs = [u] ∧ u ∈ minus bound kept ∧ c.k matches .look _ | .tens _ then .sum (inTurn (n :: (if top a ≤ top b then [a, b, c] else [b, a, c]))) us.dropLast (u :: vs) else .sum (inTurn (n :: w)) us vs)
        | _, _ => some (.sum (inTurn (n :: w)) us vs)
      else none,
    fun _ => if lazy ∨ ties.all (·.vs.isEmpty) then [] else ns.filterMap fun n : Seen => let vs := heavy n.x; let w := ns.filter fun m => m.j ≠ n.j ∧ m.vs.any (· ∈ vs)
      if n.k = .pick ∧ 2 < n.y.ms.length ∧ 2 ^ 12 < vol vs ∧ vol n.y.vars ≤ vol vs ∧ vs ⊆ bound ∧ (∀ v ∈ vs, v ∉ n.y.vars) ∧ w.all (fun m => m.table ∧ m.vs ⊆ vs) then some (.spread (inTurn (n :: w)) (heavy n.y) vs (vs ++ heavy n.y)) else none,
    fun _ => ns.filterMap fun n => match n.k with
      | .tens (L + 1) => let q := divide (L + 1) n.x; if q.2.most ≤ L then some (.peel n.j q.1 q.2) else if L < 1023 ∧ vol n.vs ≤ (if lazy ∨ 2 ^ 22 < vol bound then 2 ^ 15 else 4096) ∧ n.vs.length = 1 then some (.sum [n.j] n.vs []) else none | _ => none,
    fun _ => ties.flatMap fun n => (if n.x.most < n.y.most then [n.y, n.x] else [n.x, n.y]).flatMap fun a => (neighbours bound a).flatMap fun q => merging name ns false q.1 q.2,
    fun _ => ns.flatMap (onNode lazy name bound ns),
    fun _ => onPicks name bound ns,
    fun _ => ns.flatMap fun n => (neighbours bound n.x).flatMap fun q => merging name ns (n.k ≠ .vec) q.1 q.2,
    fun _ => if lazy ∨ vol bound < 2 ^ 16 then [] else ns.flatMap fun n => match n.k with
      | .tens L => let fit := n.x.ms.filter fun m => let r := (divide m.1 n.x).2; m.1 < 1024 ∧ L % m.1 = 0 ∧ r.most < m.1 ∧ !r.ms.isEmpty
        (match (divide L n.x).2 with | ⟨0, [(1, v)]⟩ => if (v.top + 1) % L = 0 ∧ 2 ^ 12 * v.top + n.x.c < n.x.most then [.split v ⟨(v.top + 1) / L - 1, name⟩ ⟨L - 1, name + 1⟩] else [] | _ => []) ++
        fit.map (fun m => .factor n.j m.1 (divide m.1 n.x).1 (divide m.1 n.x).2) ++ fit.filterMap fun m => let k := L / m.1; let v := m.2
          if (divide m.1 n.x).1 = var v ∧ k ≤ v.top ∧ (v.top + 1) % k = 0 then some (.split v ⟨(v.top + 1) / k - 1, name⟩ ⟨k - 1, name + 1⟩) else none
      | _ => [],
    fun _ => if lazy then [] else ns.filterMap fun n => if n.k matches .tens _ ∧ 64 < n.tile ∧ n.vs.any (2 ^ 14 ≤ ·.top) ∧ real.all fun m => m.k matches .tens _ | .pow ∨ vol m.vs < 1024 then if vol kept < 64 then some (.fine n.j) else none else none,
    fun _ => if bound.length < 8 then [] else real.flatMap (listing (minus bound kept) ns),
    fun _ => ((minus bound kept).filter fun v => real.all (v ∉ ·.vs)).map fun v => .sum [] [] [v],
    fun _ => let free := minus bound kept
      let one (w : List Var) : (Go × ℕ) × ℕ × Bool := let q := real.partition fun n => w.any (· ∈ n.vs); let vs := minus ((union q.1).filter (· ∈ free)) (union q.2)
        (summing q.1 vs, vol (minus (union q.1) vs), q.1.any fun n => n.k matches .look _ | .vec | .byte | .bits ∧ union q.1 ⊆ n.vs)
      let all : List ((Go × ℕ) × ℕ × Bool) := match free with
        | v :: l => let q := one [v]; if q.1.2 < 4000 then [q] else q :: (l.map ([·]) ++ (real.filter (·.guard)).filterMap fun n =>
            let w := (heavy n.x).getLast?.toList ++ (heavy n.y).getLast?.toList; if w.length = 2 ∧ w ⊆ free then some w else none).map one
        | [] => []
      match least (·.1.2) (all.filter fun q => !lazy ∨ q.2.2 ∧ !q.1.1 matches .spread .. ∨ q.2.1 ≤ 2 ^ 12 ∧ q.1.2 ≤ 2 ^ 20 ∧ (ties.isEmpty ∨ !q.1.1 matches .spread ..)) with
      | some q => if !lazy ∧ !kept.isEmpty ∧ real.any (·.guard) ∧ (let last := arrange (sortBy rank real) [] bound; last.2.1 + 10 * last.2.2) ≤ q.1.2 then [] else [q.1.1]
      | none => if lazy then (real.filterMap fun n => let l := real.filter fun m => !m.guard ∧ m.vs ⊆ n.vs ∧ m.k ≠ .mat
            if !n.guard ∧ 1 < l.length ∧ vol n.vs ≤ 2 ^ 10 then some (.sum (inTurn l) n.vs []) else none).take 1
          else if real.any (·.guard) ∨ vol kept < 256 then [] else match real, ns.find? (·.k = .out) with
            | [⟨_, .look _, _, _, _, _⟩], _ => []
            | _, some o => [.sum (inTurn (sortBy rank real)) ((heavy o.x).filter (· ∈ union real)) [] (2 ^ 21 < vol kept)]
            | _, _ => []]
/-- All merges along one argument that change no factor. -/
def chained (bound : List Var) (xs : List Aff) : List Go := if bound.length < 4 then [] else let name := (bound ++ xs.flatMap (·.vars)).foldl (fun a v => max a (v.name + 1)) 0
  (xs.findSome? fun x => match (heavy x).reverse with
    | v :: l => let q := l.foldl (fun (q : Var × Var × List Go) u => if u ∈ bound ∧ q.1 ∈ bound ∧ xs.all fun a => a.weight u = (q.1.top + 1) * a.weight q.1 then
        let w : Var := ⟨(u.top + 1) * (q.2.1.top + 1) - 1, name + q.2.2.length⟩; (u, w, .merge u q.2.1 w :: q.2.2) else (u, u, q.2.2)) (v, v, []); if q.2.2.isEmpty then none else some q.2.2.reverse
    | [] => none).getD []
/-- The number of the factor that places the result, and an order of the loops that are left. -/
def ending (bound : List Var) (ns : List Seen) : ℕ × List Var := match ns.find? (·.k = .out) with
  | some o => (o.j, if ns.any (·.guard) then (arrange (sortBy rank (ns.filter (·.k ≠ .out))) [] bound).1 else heavy o.x ++ minus bound o.vs)
  | none => (0, bound)
/-- Whether plain loops serve best. -/
def direct {F : Type} [Add F] [Mul F] [Zero F] [One F] [Loops F] (params : List Var) (q : Summand F) : Bool := (match q with
  | ([u, v], ⟨.tie 0, x, y⟩ :: ns) => vol params ≤ 32 && ns.all (·.k matches .look _ | .tens _) && let w := (x.weight u, y.weight u, x.weight v, y.weight v); w = (0, v.top + 1, 0, 1) ∨ w = (1, 0, 0, 1) ∨ w = (0, 1, 1, 0)
  | _ => false) || q.2.all (·.k matches .look _) && vol params ≤ 4096 && match q.1, q.2 with
  | [], ns => params.length < 2 || ns.length < 3
  | [v], [a, b] => v.top = 0 || v.top < 4096 && a.has v && b.has v && params.all fun u => u.top = 0 || a.has u || b.has u
  | vs, ns => vol params * vol vs * ns.length ≤ 128
/-- Whether a leaf of this size and so many parts is read through its parts, beside so many parts. -/
def opens (size parts beside : ℕ) : Bool := parts * beside ≤ 4 ∨ beside = 1 ∨ 2 ^ 22 < size
/-- Whether the parts of a table of this size go to tasks. -/
def shares (size : ℕ) (bounds : List (List Var)) : Bool := size ≤ 4096 ∧ 3 < bounds.length ∧ 2 ^ 24 < (bounds.map vol).sum * size
end KL.Run
