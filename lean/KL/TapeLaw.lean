-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeLaw.lean: the check of a tape's two laws. -/
import KL.TapeFind
import KL.WordDigit
namespace KL.Tape
open KL.Sorting (nat)
scoped instance : DecidableEq ByteArray := ByteArray.decEq

/-- The leaves and variables of the cells' rules. The variables' sizes are the tape's. -/
structure Grid where
  (W : ℕ) (xs D : List ℕ) (k r16 r2 r1 rx f16 f2 f1 : Var) (vs us : List Var) (H : ℕ)
namespace Grid
variable (g : Grid)
def G : ℕ := 16 * (g.r16.top + 1) + 2 * (g.r2.top + 1) + (g.r1.top + 1)
def start : ℕ := g.r16.top + 1 + (g.r2.top + 1) + (g.r1.top + 1)
/-- The inputs, and the words if there are any. -/
def given {F : Type} [AddCommMonoid F] (τ : Leaves F) (r : ℕ) : F := (g.xs.map (τ · [r])).sum
def stop : ℕ := g.start + (g.rx.top + 1)
def size : ℕ := volume (tops g.vs)
def cell (c : ℕ) (r : Var) : Factor := (.leaf g.W, [⟨c, [(g.H, g.k), (1, r)]⟩])
def side (a : Aff) (vs : List Var) : List Factor := g.D.zipWith (fun d v => (.leaf d, [a, var v])) vs ++ [(.leaf g.W, [radix vs.reverse])]
def block (c first : ℕ) (r f : Var) : Claim := let a (c : ℕ) : Aff := ⟨c, [(2 * g.G, g.k), (f.top + 1, r), (1, f)]⟩
  equal (g.cell c r) [⟨1, f :: (g.vs.reverse ++ g.us.reverse), g.side (a first) g.vs ++ g.side (a (g.G + first)) g.us⟩]
def cells : List Claim := let a := g.r16.top + 1; let b := g.r2.top + 1
  [g.block 0 0 g.r16 g.f16, g.block a (16 * a) g.r2 g.f2, g.block (a + b) (16 * a + 2 * b) g.r1 g.f1, equal (g.cell g.start g.rx) (g.xs.map fun x => one (.leaf x, [⟨0, [(g.k.top + 1, g.rx), (1, g.k)]⟩]))]
def ok : Bool := (∀ q ∈ [(g.r16, g.f16, 15), (g.r2, g.f2, 1), (g.r1, g.f1, 0)], q.2.1.top = q.2.2 ∧ (g.k :: q.1 :: q.2.1 :: (g.vs.reverse ++ g.us.reverse)).Nodup) ∧
  g.k ≠ g.rx ∧ tops g.us = tops g.vs ∧ g.stop ≤ g.H ∧ g.size = g.H * (g.k.top + 1) ∧ g.W ∉ g.xs ++ g.D
/-- Untrusted. -/
def read : List Claim → Option Grid
  | ⟨_, [⟨_, _, [(.leaf W, [⟨_, [(H, k), (_, r16)]⟩])]⟩, ⟨_, f16 :: b, fs⟩]⟩ :: ⟨_, [⟨_, _, [(_, [⟨_, [_, (_, r2)]⟩])]⟩, ⟨_, f2 :: _, _⟩]⟩ :: ⟨_, [⟨_, _, [(_, [⟨_, [_, (_, r1)]⟩])]⟩, ⟨_, f1 :: _, _⟩]⟩ ::
    ⟨_, ⟨_, _, [(_, [⟨_, [_, (_, rx)]⟩])]⟩ :: xs⟩ :: _ => let n := b.length / 2
      some ⟨W, ids xs, (fs.take n).flatMap (·.1.ids), k, r16, r2, r1, rx, f16, f2, f1, (b.take n).reverse, (b.drop n).reverse, H⟩
  | _ => none
end Grid
/-- A leaf of so many rows and one more that is one-hot at a digit of the numbers in a file. -/
structure Filed where
  (a : ByteArray) (low width rows : ℕ)
def digitsOf (file : ℕ → Option Filed) (a : ByteArray) (n : ℕ) : List ℕ → List Var → ℕ → Bool
  | [], [], _ => true
  | d :: ds, v :: vs, low => (file d).any fun q => (q.low = low ∧ v.top + 1 = 2 ^ q.width ∧ n ≤ q.rows + 1 ∧ q.a = a) && digitsOf file a n ds vs (low + q.width)
  | _, _, _ => false
/-- The file and the sizes, as numbers. -/
structure Wires where
  (a : ByteArray) (C H n16 n2 start stop G size : ℕ)
def Grid.wires (g : Grid) (a : ByteArray) : Wires := ⟨a, g.k.top + 1, g.H, g.r16.top + 1, g.r2.top + 1, g.start, g.stop, g.G, g.size⟩
def Grid.find (g : Grid) (file : ℕ → Option Filed) : Option Wires := (file (g.D.headD 0)).bind fun q => if g.ok ∧ digitsOf file q.a (2 * g.G * (g.k.top + 1)) g.D g.vs 0 then some (g.wires q.a) else none
namespace Wires
variable (t : Wires)
@[inline] def at' (i : ℕ) : ℕ := nat t.a i % t.size
@[inline] def spot (r : ℕ) : ℕ := t.start + (t.H * (r % t.C) + r / t.C)
/-- The first gate of a cell, and how many it has. -/
@[inline] def gates (c : ℕ) : ℕ × ℕ := let k := c / t.H; let j := c % t.H; let o := 2 * t.G * k
  if t.C ≤ k ∨ t.start ≤ j then (0, 0) else if j < t.n16 then (o + 16 * j, 16) else if j < t.n16 + t.n2 then (o + 14 * t.n16 + 2 * j, 2) else (o + 15 * t.n16 + t.n2 + j, 1)
/-- The gates from i on are the expression's; past the last, if not. -/
def eat (last : ℕ) : @& Ex → ℕ → ℕ
  | .add x y .., i => if i < last then eat last y (eat last x i) else last + 1
  | .mul (.cell a ..) (.cell b ..) .., i => if t.at' i = a ∧ t.at' (t.G + i) = b then i + 1 else last + 1
  | .cell a .., i => if t.at' i = a ∧ t.at' (t.G + i) = t.spot 1 then i + 1 else last + 1
  | x, i => if x.nil then i else last + 1
def holds (c : ℕ) (e : @& Ex) : Bool := let q := t.gates c; let last := q.1 + q.2; let i := t.eat last e q.1
  0 < q.2 ∧ i ≤ last ∧ (last - i).all fun j _ => t.at' (i + j) = t.spot 0
end Wires
def Ex.like : ℕ → @& Ex → @& Ex → Bool
  | _, .const a, .const b => a = b
  | _, .cell a h _, .cell b h' _ => a = b ∧ h = h'
  | n + 1, .mul x y h _, .mul x' y' h' _ | n + 1, .add x y h _, .add x' y' h' _ => h = h' && like n x x' && like n y y'
  | _, _, _ => false
/-- The hint names a cell, from 1 on. -/
@[inline] def Wires.seats {α : Type} (hint : Wires × α → Ex → ℕ) (q : Wires × α) (thrift : ℕ) : Seats := ⟨(q.1.spot ·), fun e => let c := hint q e; if c ≠ 0 ∧ q.1.holds (c - 1) e then .cell (c - 1) e.h e.k else e, Ex.like 24, thrift⟩

def Seats.laid (S : Seats) : Ex → Ex | .const w => if w = 0 then .const w else wired S w | x => x

/-! ## The run of the defines -/

abbrev Leaf := Option (List ℕ) × Held
structure Book where
  leaves : Std.HashMap ℕ (Task (Option Leaf)) := {}
  coins : Std.HashMap Name (ℕ × ℕ) := {}
  highs : Std.HashMap Name ℕ := {}
  prods : Std.HashMap ℕ (List Name) := {}
  sums : Std.HashSet ℕ := {}
def high : ℕ := 340282366920938463463374607393113505791
def unequal : Claim → Option (ℕ × List Var × List Term)
  | ⟨[], ⟨1, [], [(.leaf id, as)]⟩ :: ts⟩ => let ps := as.flatMap Aff.vars; if as = ps.map var ∧ ps.Nodup then some (id, ps, ts.map .neg) else none
  | _ => none
/-- The terms of x lie one behind the other, and none at 0: where each starts, and the rest of it. -/
def pieces (j : Var) : List Term → ℕ → Option (List (ℕ × Term))
  | [], lo => if lo ≤ j.top + 1 then some [] else none
  | ⟨c, vs, (.tie 0, [a, b]) :: fs⟩ :: ts, lo => if a = var j ∧ b.same ((num b.c).add (radix vs)) ∧ lo ≤ b.c ∧ (j :: vs).Nodup ∧ varsOf fs ⊆ vs
      then (pieces j ts (b.c + volume (tops vs))).map ((b.c, ⟨c, vs, fs⟩) :: ·) else none
  | _, _ => none
def fixed (r : ℕ) : ℤ := if r < 256 then r else if r < 272 then 256 ^ (r - 256) else -256 ^ (r - 272)
variable (S : Alg)
def Book.feed (b : Book) : ℕ × Term → Book
  | (o, ⟨1, vs, [(.leaf id, as)]⟩) => let shape := tops vs; let S := S.copy
      if as = vs.map var then { b with leaves := b.leaves.insert id (.pure (some (shape, .table fun l => S.input (o + flat shape l)))) } else b
  | (o, ⟨1, [v], [(.vec k, [a])]⟩) => if a = var v then { b with coins := b.coins.insert k (o, v.top + 1) } else b
  | (o, ⟨1, [], [(.pow k i, _)]⟩) => if i = high then { b with highs := b.highs.insert k o } else if i = 1 then { b with coins := b.coins.insert k (o, 1) } else b
  | _ => b
def after {α β : Type} (f : Unit → β) : List (Task α) → Task β
  | [] => .spawn f
  | t :: ts => t.bind (sync := true) fun _ => after f ts
def soon {α β : Type} (f : Unit → β) : List (Task α) → Task β
  | [] => .pure (f ())
  | t :: ts => t.bind (sync := true) fun _ => soon f ts
/-- A define, what it reads, and what nothing reads after it. -/
structure Line where
  (id : ℕ) (params : List Var) (body : List Term) (reads spent : List ℕ)
/-- The defines that the last one needs, from the last back. -/
def lines : List Claim → Std.HashSet ℕ → List Line → List Line
  | [], _, out => out
  | c :: cs, need, out => match unequal c with
    | some (id, ps, ts) => if need.contains id then let reads := (Std.HashSet.ofList (ids ts)).toList
        let spent := reads.filter (!need.contains ·); lines cs (spent.foldl .insert (need.erase id)) (⟨id, ps, ts, reads, spent⟩ :: out) else lines cs need out
    | none => lines cs need out
variable (data : ℕ → Option Leaf)
/-- A define starts before the numbers that it only adds on are there. -/
def Book.line (b : Book) (d : Line) : Task (Option Leaf) × Book := let ⟨leaves, coins, highs, prods, sums⟩ := b
  let mine := d.reads.filterMap fun i => leaves[i]?.map (i, ·); let made := d.reads.filterMap fun i => prods[i]?.map (i, ·)
  let s : Scene := ⟨fun i => (mine.lookup i).elim (data i) (·.get), coins.get?, high, highs.get?, (made.lookup ·)⟩
  let rest := d.body.filter fun | ⟨1, [], [(.leaf i, [])]⟩ => !(d.params.isEmpty && sums.contains i) | _ => true
  let first := if rest.length = d.body.length then mine else let l := ids rest; mine.filter (l.contains ·.1)
  let t := (after (fun _ => let S := S.copy; s.fresh S (find S) d.params rest) (first.map (·.2))).bind (sync := true) fun x =>
    soon (fun _ => (s.finish S (find S) d.params d.body rest x).map fun ps => ((tops d.params, .sum ps) : Leaf)) (mine.map (·.2))
  (t, ⟨(d.spent.foldl .erase leaves).insert d.id t, coins, highs, match d.params, d.body with
    | [], [⟨1, [], fs⟩] => let ks := names d.body; if fs = ones ks then prods.insert d.id ks else prods | _, _ => prods, if d.params.isEmpty then sums.insert d.id else sums⟩)
/-- The ring keeps the run from going far ahead of its tasks; see is for the compiler. -/
def Book.run {σ : Type} (see : σ → ℕ → Option Leaf → σ) : List Line → Book → Array (ℕ × Task (Option Leaf)) → ℕ → σ → Book × σ
  | [], b, ring, n, s => (b, ring.size.fold (fun i _ s => let q := ring.getD ((n + i) % ring.size) (0, .pure none); see s q.1 q.2.get) s)
  | d :: ds, b, ring, n, s => let (t, b) := b.line S data d; let i := n % ring.size; let q := ring.getD i (0, .pure none)
    run see ds b (ring.setIfInBounds i (d.id, t)) (n + 1) (see s q.1 q.2.get)
/-- The entries of a leaf of C rows of O. -/
def spread (C O : ℕ) (ps : List Mono) : Option (List Ex) := let ps := (flatten S (place [C - 1, O - 1] 0) ps).1
  (ps.mapM fun p : Mono => if p.win = .nil then p.head S 0 else none).bind fun l => let b := bins (fun x => (x.get 0 * O + x.get 1).toNat) (C * O) l.flatten
    (List.range (C * O)).mapM fun j => let es := b.getD j []; if es.all (·.1 = place [j / O, j % O] 0) then some (total S 8 (es.map (·.2))) else none
def outputs {σ : Type} (see : σ → ℕ → Option Leaf → σ) (s : σ) (g : Grid) (needs : List Claim) (out O : ℕ) : Option (List Ex) × σ :=
  match (needs.take g.xs.length).mapM unequal with
  | some xs@((_, [j], _) :: _) => match pieces j (xs.flatMap (·.2.2)) 1 with
    | some l => if (xs.map (·.1) = g.xs ∧ ∀ q ∈ xs, q.2.1 = [j]) ∧ j.top < (g.k.top + 1) * (g.rx.top + 1) ∧ l.take 287 = (List.range' 1 287).map fun r => (r, ⟨fixed r, [], []⟩) then
        let q := Book.run S data see (lines needs.reverse {out} []) (l.foldl (.feed S) {}) (.replicate 2048 (0, .pure none)) 0 s
        (match q.1.leaves[out]?.bind (·.get) with | some (shape, .sum ps) => if shape = [g.k.top, O - 1] then spread S (g.k.top + 1) O ps else none | _ => none, q.2) else (none, s)
    | none => (none, s)
  | _ => (none, s)
end KL.Tape
