-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeMake.lean: the compiler of tapes, and an order of a tape's cells. Untrusted. -/
import KL.TapeLaw
namespace KL.Tape
open KL.Word KL.Run

def far : ℕ := 1073741824
def loose : Seats := ⟨(far + ·), id, fun | .const a, .const b => a = b | x, y => x.h = y.h ∧ x.k = y.k, 0⟩

/-- The place of a mark in a table of pairs (mark, rest of the mark and number), or a free place. -/
def probeIn (fuel : ℕ) (t : @& Array ℕ) (h k i : UInt64) : UInt64 := match fuel with
 | 0 => 0
 | fuel + 1 => let j := (i &&& (t.usize.toUInt64 >>> 1 - 1)) <<< 1; let a := Run.rd t j 0
  if a = 0 ∨ a.toUInt64 = h >>> 1 ||| 1 ∧ (Run.rd t (j + 1) 0).toUInt64 >>> 31 = k >>> 32 then j else probeIn fuel t h k (i + 1)
@[inline, irreducible] def probe (t : @& Array ℕ) (h k i : UInt64) : UInt64 := probeIn plenty t h k i
@[inline] def look (t : @& Array ℕ) (h k : UInt64) : UInt64 := probe t h k (h >>> 8)
/-- Nodes by number, each two operands and a bit for a sum. -/
structure Graph where
  nodes : Array ℕ := #[]
  table : Array ℕ := .replicate 64 0
  last : ℕ := 0
deriving Inhabited
def grown (t : Array ℕ) : Array ℕ := (t.size / 2).fold (init := .replicate (2 * t.size) 0) fun i _ u => let a := t[2 * i]!
  if a = 0 then u else let b := t[2 * i + 1]!; let j := (look u (a.toUInt64 <<< 1) (b.toUInt64 <<< 1)).toNat; (u.setIfInBounds j a).setIfInBounds (j + 1) b
def Graph.push (g : Graph) (node h k : UInt64) : Graph := let ⟨nodes, t, _⟩ := g; let n := nodes.size
  let t := if t.size < 3 * n then grown t else t; let j := (look t h k).toNat
  ⟨nodes.push node.toNat, (t.setIfInBounds j (h >>> 1 ||| 1).toNat).setIfInBounds (j + 1) (k >>> 32 <<< 31 ||| n.toUInt64).toNat, n⟩
/-- Cell 0 stands for a node of an earlier define. -/
def Graph.takeIn (fuel : ℕ) (g : Graph) (e : @& Ex) : Graph := match fuel with
 | 0 => g
 | fuel + 1 =>
  let known (h k : UInt64) (new : Unit → Graph) := let j := look g.table h k
    if Run.rd g.table j 0 ≠ 0 then { g with last := Run.rd g.table (j + 1) 0 % 2147483648 } else new ()
  let two (x y : Ex) (h k op : UInt64) := known h k fun _ =>
    let g := takeIn fuel g x; let a := g.last; let g := takeIn fuel g y; let b := g.last; g.push (op ||| a.toUInt64 <<< 31 ||| b.toUInt64) h k
  match e with
  | .const w => takeIn fuel g (wired loose w)
  | .cell a h k => if a = 0 then known h k fun _ => g.push 0 h k else { g with last := a }
  | .mul x y h k => two x y h k 0
  | .add x y h k => two x y h k 4611686018427387904
@[inline, irreducible] def Graph.take (g : Graph) (e : @& Ex) : Graph := Graph.takeIn plenty g e
def Graph.all (g : Graph) (ps : List Mono) : Graph := let one (g : Graph) (e : Ex) := if e matches .mul .. | .add .. then g.take e else g
  ps.foldl (init := g) fun g p => p.fs.foldl (fun g f => match f.body with | .list es => es.foldl (one · ·.2) g | _ => g) (one (one g p.scale) p.extra)
@[inline] def left (n : ℕ) : ℕ := n >>> 31 % 2147483648
@[inline] def right (n : ℕ) : ℕ := n % 2147483648
@[inline] def adds (n : ℕ) : Bool := n.toUInt64 >>> 62 = 1
/-- For each node: 0 if nothing reads it, its gates if it is written into its reader, and 32 more if it has a cell. -/
def seating (nodes : Array ℕ) (outs : Array ℕ) (few : ℕ) : ByteArray := Id.run do
  let n := nodes.size
  let mut s : ByteArray := Word.zeros n
  for o in outs do if o < far then s := s.set! o 32
  for j in [0:n] do
    let i := n - 1 - j
    if s.get! i ≠ 0 then
      let q := nodes[i]!
      for a in [left q, right q] do if a < far then s := s.set! a (if !adds q ∨ s.get! a = 32 ∨ s.get! a = 1 ∧ adds nodes[a]! then 32 else 1)
  for i in [0:n] do
    let v := s.get! i
    if v ≠ 0 then
      let q := nodes[i]!
      if adds q then
        let cost (a : ℕ) : UInt8 := if far ≤ a ∨ 32 ≤ s.get! a then 1 else s.get! a
        let (a, b) := if cost (left q) < cost (right q) then (right q, left q) else (left q, right q)
        let mut x := cost a; let mut y := cost b
        if 16 < x + y then s := s.set! a (32 + x); x := 1
        if 16 < x + y then s := s.set! b (32 + y); y := 1
        s := s.set! i (v / 32 * 32 + x + y)
      else s := s.set! i (v / 32 * 32 + 1)
  for j in [0:n] do
    let i := n - 1 - j; let v := s.get! i
    if 34 < v ∧ v.toNat ≤ 32 + few then
      let q := nodes[i]!; s := s.set! i 34
      for a in [left q, right q] do if a < far ∧ 1 < s.get! a ∧ s.get! a < 32 then s := s.set! a (32 + s.get! a)
  return s
@[inline] def put4 (b : ByteArray) (i v : ℕ) : ByteArray := let v := v.toUInt32; let i := 4 * i
  (((b.set! i v.toUInt8).set! (i + 1) (v >>> 8).toUInt8).set! (i + 2) (v >>> 16).toUInt8).set! (i + 3) (v >>> 24).toUInt8
def writeIn (fuel : ℕ) (t : @& Wires) (nodes spots : @& Array ℕ) (s : @& ByteArray) (a : ℕ) (top : Bool) (i : ℕ) (b : ByteArray) : ByteArray := match fuel with
 | 0 => b
 | fuel + 1 =>
  let spot (a : ℕ) := if far ≤ a then t.spot (a - far) else spots[a]!
  let cell (a : ℕ) : Bool := far ≤ a ∨ 32 ≤ s.get! a
  if !top ∧ cell a then put4 (put4 b i (spot a)) (t.G + i) (t.spot 1) else let q := nodes[a]!
    if adds q then writeIn fuel t nodes spots s (right q) false (i + if cell (left q) then 1 else (s.get! (left q)).toNat) (writeIn fuel t nodes spots s (left q) false i b)
    else put4 (put4 b i (spot (left q))) (t.G + i) (spot (right q))
@[inline, irreducible] def write (t : @& Wires) (nodes spots : @& Array ℕ) (s : @& ByteArray) (a : ℕ) (top : Bool) (i : ℕ) (b : ByteArray) : ByteArray := writeIn plenty t nodes spots s a top i b
structure Made where
  (addresses steps : ByteArray) (table : Array ℕ)
/-- Cells of 1, 2 and more gates. -/
def tally (s : ByteArray) (lo hi : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let mut a := 0; let mut b := 0; let mut c := 0
  for i in [lo:hi] do
    let v := s.get! i
    if v = 33 then a := a + 1 else if v = 34 then b := b + 1 else if 34 < v then c := c + 1
  return (a, b, c)
/-- The files, and the table from marks to cells. No output stands for 0. -/
def lay (t : Wires) (inputs : ℕ) (g : Graph) (outs : Array (Option ℕ)) : Option Made := do
  let ⟨nodes, table, _⟩ := g; let n := nodes.size; let (m1, m2) := (t.C * (t.start - t.n16 - t.n2), t.C * t.n2)
  let s ← [8, 5, 2, 12, 16, 7, 6, 9, 10].findSome? fun few => let s := seating nodes (outs.filterMap id) few; let (a, b, c) := tally s 0 n
    if outs.size + c + (b + (a - m1) - m2) ≤ t.C * t.n16 then some s else none
  let mut keys := Array.replicate n 0; let mut counts := #[0, 0, 0]; let mut c1 := 0; let mut c2 := 0
  for i in [0:n] do
    let v := s.get! i
    if v ≠ 0 then
      let q := nodes[i]!; let need := max (keys.getD (left q) 0) (keys.getD (right q) 0)
      if v < 32 then keys := keys.set! i need else
        let b := if v = 33 ∧ c1 < m1 then 0 else if v ≤ 34 ∧ c2 < m2 then 1 else 2
        if b = 0 then c1 := c1 + 1 else if b = 1 then c2 := c2 + 1
        let key := (need + 2 - b) / 3 * 3 + b
        if counts.size ≤ key then counts := counts ++ #[0, 0, 0]
        keys := keys.set! i key; counts := counts.modify key (· + 1)
  let mut ends := #[0, 0, outs.size]; let mut steps := Word.zeros (16 * (counts.size / 3))
  for j in [0:counts.size] do
    let e := ends[j % 3]!; let c := counts[j]!
    counts := counts.set! j e; ends := ends.set! (j % 3) (e + c); steps := put4 (put4 steps (j / 3 * 4) inputs) (j / 3 * 4 + 3 - j % 3) (e + c)
  for i in [0:n] do
    if 32 ≤ s.get! i then
      let key := keys[i]!; let r := counts[key]!
      counts := counts.set! key (r + 1); keys := keys.set! i ((if key % 3 = 0 then t.n16 + t.n2 else if key % 3 = 1 then t.n16 else 0) + t.H * (r % t.C) + r / t.C)
  let mut b := (2 * t.G * t.C).fold (fun i _ b => put4 b i (t.spot 0)) (Word.zeros (8 * t.G * t.C))
  for i in [0:n] do if 32 ≤ s.get! i then b := write t nodes keys s i true (t.gates keys[i]!).1 b
  let O := outs.size / t.C
  for j in [0:outs.size] do if let some a := outs[j]! then b := write t nodes keys s a false (t.gates (t.H * (j / O) + j % O)).1 b
  let mut table := table
  for j in [0:table.size / 2] do
    if table[2 * j]! ≠ 0 then
      let v := table[2 * j + 1]!; let i := right v
      table := table.set! (2 * j + 1) (v - i + if 32 ≤ s.get! i then keys[i]! + 1 else 0)
  return ⟨b, steps, table⟩
@[inline] def Ex.open (e : @& Ex) : Bool := e matches .mul .. | .add ..
@[inline] def Ex.stub (e : Ex) : Ex := if e.open then .cell 0 e.h e.k else e
def Fac.stub (f : Fac) : Fac := match f with
  | ⟨.list es, n, lo, hi, step, ok⟩ => ⟨.list (es.map fun e => (e.1, e.2.stub)), n, lo, hi, step, List.forall_mem_map.2 fun e m => ok e m⟩
  | f => f
/-- Readers get only the marks, so that an expression is freed once it has its nodes. These come second. -/
def stubbed (ps : List Mono) : List Mono × Array Ex := Id.run do
    let mut new := #[]; let mut seen : Std.HashMap UInt64 Fac := {}; let mut out := #[]
    for p in ps do
      for e in [p.scale, p.extra] do if e.open then new := new.push e
      let mut fs := #[]
      for f in p.fs do
        let .list es := f.body | fs := fs.push f
        if es.all (!·.2.open) then fs := fs.push f else
        let k := if 8 < f.size then f.key else 0
        if let some g := seen[k]? then fs := fs.push g else
        new := es.foldl (fun a e => if e.2.open then a.push e.2 else a) new; let g := f.stub; fs := fs.push g
        if k ≠ 0 then seen := seen.insert k g
      out := out.push ⟨p.scale.stub, p.extra.stub, p.off, p.win, fs.toList⟩
    return (out.toList, new)
def stubs : Option Leaf → Option Leaf × Option (Array Ex)
  | some (shape, .sum ps) => let q := halves stubbed (fun a b => (a.1 ++ b.1, a.2 ++ b.2)) 8 6 ps; (some (shape, .sum q.1), some q.2)
  | l => (l, none)
/-- The nodes of one define, their marks, and the number of each expression. -/
def apart (es : Array Ex) : Array ℕ × Array ℕ × Array ℕ := Id.run do
  let mut x : Graph := {}; let mut tops := #[]
  for e in es do x := x.take e; tops := tops.push x.last
  let mut marks := Array.replicate (2 * x.nodes.size) 0
  for j in [0:x.table.size / 2] do
    let h := x.table[2 * j]!
    if h ≠ 0 then let k := x.table[2 * j + 1]!; marks := (marks.set! (2 * right k) h).set! (2 * right k + 1) k
  return (x.nodes, marks, tops)
/-- Adds those that are new, and gives the expressions' numbers. -/
def Graph.merge (g : Graph) (x : @& Array ℕ × Array ℕ × Array ℕ) : Graph × Array ℕ := Id.run do
  let mut g := g; let mut now : Array ℕ := .emptyWithCapacity x.1.size
  for i in [0:x.1.size] do
    let h := x.2.1[2 * i]!.toUInt64 <<< 1; let k := x.2.1[2 * i + 1]!.toUInt64 <<< 1; let j := look g.table h k
    if Run.rd g.table j 0 ≠ 0 then now := now.push (right (Run.rd g.table (j + 1) 0)) else
      let q := x.1[i]!; let a := now.getD (left q) (left q); let b := now.getD (right q) (right q)
      g := g.push (q.toUInt64 >>> 62 <<< 62 ||| a.toUInt64 <<< 31 ||| b.toUInt64) h k; now := now.push g.last
  return (g, x.2.2.map fun a => now.getD a a)
/-- The nodes, where each define's end, and the outputs. -/
def graph (data : ℕ → Option Leaf) (g : Grid) (needs : List Claim) (out O : ℕ) (thrift : ℕ := 0) : Option (Graph × Array (ℕ × ℕ) × Array (Option ℕ)) := do
  let S := { loose with thrift }.alg; let xs ← (needs.take g.xs.length).mapM unequal
  let (_, [j], _) :: _ := xs | none
  let mut b : Book := (← pieces j (xs.flatMap (·.2.2)) 1).foldl (.feed S) {}
  let mut ring : Array (Option (ℕ × Task (Option (Array ℕ × Array ℕ × Array ℕ)))) := .replicate 2048 none; let mut n := 0; let mut x : Graph := {}; let mut ends := #[]
  for d in ((lines needs.reverse {out} []).map some).append (.replicate 2048 none) do
    let mut next := none
    if let some d := d then
      let (t, ⟨leaves, coins, highs, prods, sums⟩) := b.line S data d; let u := t.map stubs 1
      b := ⟨leaves.insert d.id (u.map (sync := true) (·.1)), coins, highs, prods, sums⟩; next := some (d.id, u.map (·.2.map apart) 1)
    let (was, r) := ring.swapAt! (n % 2048) next; ring := r; n := n + 1
    if let some (i, t) := was then
      let some es := t.get | dbgTrace s!"tape: leaf {i} has no value" fun _ => none
      x := (x.merge es).1; ends := ends.push (i, x.nodes.size)
  let (_, .sum ps) ← (← b.leaves[out]?).get | none
  let es := (← spread S (g.k.top + 1) O ps).toArray
  let (y, outs) := x.merge (apart es); let size := y.nodes.size
  return (y, ends.push (out, size), es.zipWith (fun e i => if e.nil then none else some i) outs)
def rankIn (fuel : ℕ) (t : @& Wires) (r : Array ℕ) (c : ℕ) : Array ℕ := match fuel with
 | 0 => r
 | fuel + 1 => let q := t.gates c
  if q.2 = 0 ∨ r.getD c 1 ≠ 0 then r else q.2.fold (init := r.set! c 1) fun f _ r => let a := t.at' (q.1 + f); let b := t.at' (t.G + (q.1 + f))
    let r := rankIn fuel t (rankIn fuel t r a) b; let m := max (max r[a]! r[b]! + 1) r[c]!; r.set! c m
@[inline, irreducible] def rank (t : @& Wires) (r : Array ℕ) (c : ℕ) : Array ℕ := rankIn plenty t r c
def ranks (t : Wires) : Array ℕ := t.size.fold (fun c _ r => rank t r (t.size - 1 - c)) (.replicate t.size 0)
/-- A hash of a row of gates, which ends in their number; 31 if there is no such row. -/
@[inline] def more (s : UInt64) (a b : ℕ) : UInt64 := if 16 ≤ s &&& 31 then 31 else mix s a.toUInt64 b.toUInt64 <<< 5 ||| ((s &&& 31) + 1)
def traced (one : ℕ) : ℕ → @& Ex → UInt64 → UInt64
  | n + 1, .add x y .., s => let s := traced one n x s; if s = 31 then s else traced one n y s
  | _, .mul (.cell a ..) (.cell b ..) .., s => more s a b
  | _, .cell a .., s => more s a one
  | _, _, _ => 31
def Wires.row (t : @& Wires) (nought : ℕ) : (n i : ℕ) → UInt64 → UInt64
  | 0, _, s => s
  | n + 1, i, s => let a := t.at' i; if a = nought then s else row t nought n (i + 1) (more s a (t.at' (t.G + i)))
/-- A free place, or none behind n others with this hash. -/
def vacantIn (fuel : ℕ) (u : @& Array ℕ) (s i n : UInt64) : UInt64 := match fuel with
 | 0 => 0
 | fuel + 1 => let j := i &&& (u.usize.toUInt64 - 1); let v := Run.rd u j 0
  if v = 0 then j else if n = 0 then u.usize.toUInt64 else vacantIn fuel u s (j + 1) (if v.toUInt64 >>> 31 = s then n - 1 else n)
@[inline, irreducible] def vacant (u : @& Array ℕ) (s i n : UInt64) : UInt64 := vacantIn plenty u s i n
/-- The cells by the hash of their gates, in 16 tables. -/
def Wires.cells (t : Wires) : Array (Array ℕ) := let n := t.size / 64 + 1; let nought := t.spot 0
  let parts := (List.range 64).map fun j => Task.spawn fun _ => n.fold (init := Array.replicate 16 #[]) fun i _ (b : Array (Array ℕ)) => let c := n * j + i; let q := t.gates c
    let s := t.row nought q.2 q.1 0; if s = 0 then b else b.modify (s >>> 5 &&& 15).toNat (·.push (s >>> 33 <<< 31 ||| (c + 1).toUInt64).toNat)
  ((Array.range 16).map fun k => Task.spawn fun _ => let l := parts.map (·.get[k]!)
    l.foldl (fun u p => p.foldl (fun u v => u.setIfInBounds (vacant u (v.toUInt64 >>> 31) (v.toUInt64 >>> 31) 8).toNat v) u) (.replicate (2 ^ ((3 * (l.map (·.size)).sum / 2).log2 + 1)) 0)).map (·.get)
def Wires.seekIn (fuel : ℕ) (t : @& Wires) (u : @& Array ℕ) (e : @& Ex) (s i : UInt64) : ℕ := match fuel with
 | 0 => 0
 | fuel + 1 => let v := Run.rd u (i &&& (u.usize.toUInt64 - 1)) 0
  if v = 0 ∨ v.toUInt64 >>> 31 = s ∧ t.holds (right v - 1) e then right v else seekIn fuel t u e s (i + 1)
@[inline, irreducible] def Wires.seek (t : @& Wires) (u : @& Array ℕ) (e : @& Ex) (s i : UInt64) : ℕ := Wires.seekIn plenty t u e s i
/-- From these tables, or from the compiler's one. -/
def hint (q : @& Wires × Array (Array ℕ)) (e : @& Ex) : ℕ := if q.2.size = 1 then let u := q.2[0]!; right (Run.rd u (look u e.h e.k + 1) 0) else let s := traced (q.1.spot 1) 16 e 0
  if s = 31 then 0 else q.1.seek q.2[(s >>> 5 &&& 15).toNat]! e (s >>> 33) (s >>> 33)
@[noinline] def seated (q : Wires × Array (Array ℕ)) (thrift : ℕ) : Seats := Wires.seats hint q thrift
end KL.Tape
