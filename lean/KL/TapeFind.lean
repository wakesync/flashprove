-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeFind.lean: the choice of steps. Untrusted: its results carry their proofs. -/
import KL.TapeTerm
namespace KL.Tape

/-- More steps than any search takes. -/
def plenty : ℕ := 1099511627776
def Ix.axes : Ix → List ℕ | .nil => [] | .cons a _ r => a :: r.axes
def Ix.key : Ix → UInt64 → UInt64 | .nil, h => h | .cons a v r, h => r.key (mix a.toUInt64 h (hash v))
def Ix.key' : Ix → ℕ | .nil => 0 | .cons a v r => (r.axes.foldl (· * 31 + ·) a % 1000) <<< 40 + v.natAbs
def Fac.axes (f : Fac) : List ℕ := f.step.axes
def Fac.long (f : Fac) : Bool := f.body matches .run ..
def Fac.key (f : Fac) : UInt64 := match f.body with
  | .run n d => d.key n.toUInt64 | .list es => es.foldl (fun h e => e.1.key (mix h e.2.h (match e.2 with | .const w => w.lo + w.hi | _ => 0))) 1
def Fac.span (f : Fac) (a : ℕ) : ℕ := (f.hi.get a - f.lo.get a).toNat
def twos (n : ℕ) : ℕ := ((n ^^^ (n - 1)) + 1) / 2
def Fac.fine (f : Fac) (a : ℕ) : ℕ := let s := (f.step.get a).natAbs; ((twos s).log2 <<< 36 + s) * 1048576 + min f.size 1048575
def least {α : Type} (f : α → ℕ) : List α → Option α | [] => none | a :: l => some (l.foldl (fun b c => if f c < f b then c else b) a)
def bulk (fs : List Fac) : ℕ := fs.foldl (· * ·.size) 1
variable {S : Alg} {room : Ix}
def Mono.ties (room : Ix) (p : Mono) : List ℕ := (p.fs.foldl (fun x f => x.zip (fun a b => max a b.natAbs) f.step) (p.off.zip (fun a b => a.natAbs + b) p.win)).axes.filter (room.get · = 0)
def Mono.but (p : Mono) (i : ℕ) : Mono := { p with fs := p.fs.eraseIdx i }
def Mono.widest (p : Mono) (a : ℕ) : ℕ := p.fs.foldl (fun m f => if !f.long ∧ f.has a then max m f.size else m) 0 / 64
def dividing (p : Mono) (j : ℕ) (n : ℤ) : List Step := Id.run do
  let mut lo := p.off.get j; let mut hi := lo; let mut odd := 0; let mut first := []
  for (f, i) in p.fs.zipIdx do
    let s := f.step.get j
    if s % n ≠ 0 then
      if f.long then
        let r := s.tmod n; let a := n.natAbs / r.natAbs
        let m : ℕ := if r = s ∧ n % r = 0 ∧ a < f.size ∧ f.size % a = 0 then a else f.size
        if m < f.size then first := [.digits i a]
        lo := lo + min 0 (r * (m - 1)); hi := hi + max 0 (r * (m - 1))
      else if f.hi.get j < n then hi := hi + f.hi.get j else odd := odd + 1
  let c := hi / n; let l := hi % n
  if 1 < odd ∨ (if odd = 0 then lo - c * n else lo - hi) ≤ p.win.get j - n then return []
  return first ++ [.divide j (max p.width room.width) n c fun f => if f.long ∨ f.step.get j % n = 0 ∨ f.hi.get j < n then 0 else l]
/-- Steps that cost nothing. -/
def free (room : Ix) (p : Mono) (lazy fuse : Bool) : List (Unit → List Step) := let ties := p.ties room; let runs := p.fs.zipIdx.filter (·.1.long)
  let points (f : Fac) := (f.axes.filter fun j => room.get j = 0 ∧ p.win.get j = 0).mergeSort (p.widest · ≤ p.widest ·)
  let via (any : Bool) (_ : Unit) : List Step := runs.flatMap fun (f, i) => match f.axes.find? fun b => 0 < room.get b ∧ f.step.get b = 1 ∧ room.get b < f.size ∧ p.off.get b = 0 ∧ (p.but i).fs.all (!·.has b) with
      | some b => (points f).filterMap fun j => if (f.step.get j).natAbs = 1 ∧ runs.all fun g => any ∨ g.2 = i ∨ (g.1.step.get j).natAbs ≤ 1 ∨ g.1.step.get j * f.step.get j < 0 then some (.solve i j b) else none
      | none => []
  [fun _ => ties.flatMap fun j => let r := p.reach j; let top := p.win.get j
      if 0 ≤ r.1 ∧ r.2.1 ≤ top then [.drop j] else .vanish j :: p.fs.zipIdx.filterMap fun (f, i) => let s := f.span j
        if (!f.long ∨ f.size ≤ 2) ∧ 0 < s ∧ (r.2.1 < s ∨ top < r.1 + s) then some (.join i none [] [j]) else none,
   fun _ => if fuse then runs.flatMap fun (f, i) => runs.filterMap fun (g, j) => if i ≠ j ∧ g.step = Ix.nil.add f.size f.step then some (.fuse i (if i < j then j - 1 else j)) else none else [],
   fun _ => runs.flatMap fun (f, i) => (points f).filterMap fun j => let s := -f.step.get j; let r := (p.but i).reach j
      if s * s = 1 ∧ 0 ≤ s * r.1 ∧ 0 ≤ s * r.2.1 ∧ s * r.1 < f.size ∧ s * r.2.1 < f.size then some (.solve i j none) else none,
   via false,
   fun _ => runs.flatMap fun (f, _) => (f.axes.filter (room.get · = 0)).flatMap fun j => let n := (f.step.get j).natAbs; if 1 < n then dividing (room := room) p j n else [],
   via !lazy,
   fun _ => runs.flatMap fun (f, i) => (f.axes.filter (room.get · = 0)).flatMap fun j => let d := f.step.get j; let r := (p.but i).reach j; let top := p.win.get j
      let (a, b) := if 0 < d then ((-r.2.1 + d - 1) / d, (top - r.1) / d) else ((r.1 - top - d - 1) / -d, r.2.1 / -d)
      if r.1 = r.2.1 ∨ 2 * (min b (f.size - 1) + 1 - max a 0) ≤ f.size then if 0 < a then [.cut i a.toNat] else if b + 1 < f.size then [.cut i (b + 1).toNat] else [] else [],
   fun _ => (runs.mergeSort (·.1.size ≥ ·.1.size)).flatMap fun (f, i) => let tied := f.axes.countP (room.get · = 0)
      if f.size ≤ 2 ∨ lazy ∧ 1 < f.axes.length ∨ f.size ≤ 128 ∧ 1 < tied ∧ f.axes.any (fun a => 1 < (f.step.get a).natAbs) then [] else
      ((points f).mergeSort fun a b => runs.countP (·.1.has a) ≥ runs.countP (·.1.has b)).map (.solve i · none)]
def joining (room : Ix) (p : Mono) (i : ℕ) (j : Option ℕ) : Step := let fs := (i :: j.toList).filterMap (p.fs[·]?); let axes := (fs.flatMap (·.axes)).eraseDups
  .join i (j.map fun j => if i < j then j - 1 else j) (if 64 < bulk fs ∧ j.isSome then axes else []) (axes.filter fun b => room.get b = 0 ∨ let r := p.reach b; r.1 < 0 ∨ room.get b < r.2.1)
/-- About how many products a join takes, and how many entries it leaves. -/
def guess (room : Ix) (p : Mono) (f g : Fac × ℕ) : ℕ × ℕ := Id.run do
  let rest := (p.but (max f.2 g.2)).but (min f.2 g.2)
  let mut pairs := 64 * (f.1.size * g.1.size); let mut size := 1
  for a in (f.1.axes ++ g.1.axes).eraseDups do
    let s := gcd (f.1.step.get a).natAbs (g.1.step.get a).natAbs; let all := (f.1.span a + g.1.span a) / s + 1
    if room.get a = 0 then
      let (lo, hi, G) := rest.reach a; let top := (p.win.get a).toNat
      let w := (min (top - lo) (f.1.hi.get a + g.1.hi.get a) - max (-hi) (f.1.lo.get a + g.1.lo.get a)).toNat
      let alive := w / (if top + 1 < G then max s (s / gcd s G * G / (top / s + 1)) else s) + 1
      pairs := pairs * alive / (if f.1.has a ∧ g.1.has a then min all (max alive (max (f.1.span a) (g.1.span a) / s + 1)) else all)
      size := size * (if top = 0 then alive else if G = 0 then 1 else min alive (3 * (w / G + 1)))
    else size := size * all
  return ((pairs + 32) / 64, min ((pairs + 32) / 64) size)
/-- The same count of products, from samples. -/
def sampled (room : Ix) (p : Mono) (f g : Fac × ℕ) : ℕ := let rest := (p.but (max f.2 g.2)).but (min f.2 g.2)
  let ts := (f.1.axes ++ g.1.axes).eraseDups.map (rest.test room); let ts := ts.toArray
  let few (f : Fac) := let k := (f.size / 200 + 1).toUInt64
    (f.body.all.foldl (fun (a, i) e => (if stir i % k = 0 then a.push (ts.map fun t => e.1.get t.a) else a, i + 1)) ((#[] : Array (Array ℤ)), (0 : UInt64))).1
  let l := few g.1
  ((few f.1).foldl (init := 0) fun n x => l.foldl (init := n) fun n y => if ts.size.all fun j _ => let t := ts[j]; let u := x[j]! + y[j]! + t.lo; -t.span ≤ u ∧ u ≤ t.top ∧ (t.grain = 1 ∧ 0 ≤ t.span ∧ 0 ≤ t.top ∨ t.least u ≤ t.most u)
    then n + 1 else n) * (f.1.size / 200 + 1) * (g.1.size / 200 + 1)
def Fac.brief (g : Fac) : Bool := !g.long ∨ g.size ≤ 2 ∨ g.size % 2 = 1 ∧ g.size < 128
/-- Multiplies factor h by others, the finest first, until it is level on all tied axes. If that is dear, the cheapest join nearby comes first. -/
def meetIn (fuel : ℕ) (lazy greedy : Bool) (most : ℕ) (h : ℕ) (p : Mono) : Option (Same S room [p]) := match fuel with
 | 0 => none
 | fuel + 1 => do
  let some f := p.fs[h]? | some .refl
  let on (s : Step) (is : List ℕ) (most : ℕ := most) := (Same.step s p).bind fun x => x.bind fun q =>
    let new := q.fs.length + is.length - p.fs.length
    if h ∉ is then meetIn fuel lazy greedy most (h - is.countP (· < h) + new) q else if new = 0 then some .refl else meetIn fuel lazy greedy most 0 q
  let part (g : Fac) (i : ℕ) := if g.size % 2 = 0 then on (.digits i 2) [i] else on (.cut i (g.size >>> (g.size.log2 - 4) <<< (g.size.log2 - 4))) [i]
  let axes := f.axes.filter (room.get · = 0); let rest := p.but h
  if !f.brief then part f h else
  let some a := least (fun a => let g := (rest.reach a).2.2; if g = 0 then 0 else 1073741824 - 16 * f.span a / g) axes | some .refl
  let l := p.fs.zipIdx.filter fun g => g.2 ≠ h ∧ g.1.has a
  let some g := least (·.1.fine a) l | on (joining room p h none) [h]
  if !g.1.brief then part g.1 g.2 else
  if let some g' := l.find? fun g' => 2 < f.size ∧ g'.2 ≠ g.2 ∧ g.1.size * g'.1.size ≤ 4 ∧ (g.1.step.get a).natAbs = (g'.1.step.get a).natAbs then on (joining room p g.2 g'.2) [g.2, g'.2] else
  if f.size * g.1.size ≤ 64 then on (joining room p h g.2) [h, g.2] else
  let near := p.fs.zipIdx.filter fun g => axes.any g.1.has
  let go (x y : Fac × ℕ) (e : ℕ × ℕ) := if most < e.1 ∨ lazy ∧ 64 < e.2 ∧ 2 * max x.1.size y.1.size < 3 * e.2 ∧ (4096 < e.2 ∨ (near.foldl (fun m (g : Fac × ℕ) => max m g.1.size) 0) < e.2)
    then none else let e := if most < (x.1.size * y.1.size) then max e.1 (sampled room p x y / 2) else e.1
      if most < e then none else on (joining room p x.2 y.2) [x.2, y.2] (most - e)
  if greedy then
    if let some g := near.find? (!·.1.brief) then part g.1 g.2 else
    let (x, y, e) ← least (fun (x, y, e) => (e.1 + e.2 + 2147483648 - (x.1.size + y.1.size)) * 64 + ((x.1.step.get a).natAbs.log2).dist (y.1.step.get a).natAbs.log2)
      (let l := (near.mergeSort (·.1.step.key' ≤ ·.1.step.key')).zipIdx; l.flatMap fun (x, i) => l.filterMap fun (y, j) => if i < j ∧ (j = i + 1 ∨ 16 < x.1.size * y.1.size) then some (x, y, guess room p x y) else none)
    go x y e
  else match (least (·.1.fine a) (l.filter (·.2 ≠ g.2))).filter fun g' => 16 < f.size ∧ (g'.1.step.get a).natAbs ≤ f.span a ∧ g.1.axes = g'.1.axes ∧ g.1.size * (if g'.1.brief then g'.1.size else 2) ≤ (if 4 * f.size < f.axes.foldl (fun n b => n * (f.span b / (f.step.get b).natAbs + 1)) 1 ∧ p.win = .nil then max 16 (min 512 (f.size / 2)) else 16) with
    | some g' => if g'.1.brief then on (joining room p g.2 g'.2) [g.2, g'.2] else part g'.1 g'.2
    | none => go (f, h) g (guess room p (f, h) g)
@[inline, irreducible] def meet (lazy greedy : Bool) (most : ℕ) (h : ℕ) (p : Mono) : Option (Same S room [p]) := meetIn plenty lazy greedy most h p
/-- The same from the widest factors down. -/
def sinkIn (fuel : ℕ) (most : ℕ) (head : Bool) (a : ℕ) (p : Mono) (grain : ℤ := 1) : Option (Same S room [p]) := match fuel with
 | 0 => none
 | fuel + 1 => do
  if let some (g, i) := p.fs.zipIdx.find? fun g => !g.1.brief ∧ g.1.axes.any (room.get · = 0) then
    (← Same.step (if g.size % 2 = 0 then .digits i 2 else .cut i (g.size >>> (g.size.log2 - 4) <<< (g.size.log2 - 4))) p).bind (sinkIn fuel most false a · grain) else
  let l := (p.fs.zipIdx.filter fun g => g.1.has a ∧ !(head ∧ g.2 = 0) ∧ g.1.step.get a % grain = 0).mergeSort (·.1.span a ≥ ·.1.span a)
  match if head then p.fs.zipIdx.take 1 ++ l else l with
  | x :: y :: _ =>
    let n := x.1.size * y.1.size; let e := if n < 1000 then n else sampled room p x y
    if most < e then none else (← Same.step (joining room p x.2 y.2) p).bind fun q => if q.fs.length + 1 = p.fs.length ∧ q.fs.head?.any (·.has a) then sinkIn fuel (most - e) true a q grain else some .refl
  | _ => if head ∧ 1 < grain then some .refl else none
@[inline, irreducible] def sink (most : ℕ) (head : Bool) (a : ℕ) (p : Mono) (grain : ℤ := 1) : Option (Same S room [p]) := sinkIn plenty most head a p grain
/-- Under the setting: first the factors on the grain of the widest odd stride. -/
def crown (p : Mono) (a : ℕ) : Option (Same S room [p]) := do
  let l := p.fs.filter (·.has a); let s (f : Fac) := (f.step.get a).natAbs
  let g := twos (s (← least (1099511627776 - ·.span a) (l.filter fun f => twos (s f) < s f)))
  if 16 ≤ g ∧ 2 < l.countP (s · % g = 0) ∧ l.any (s · % g ≠ 0) then sink 16000 false a p g else none
/-- The same for the longest factor, from both ends. -/
def pressIn (fuel : ℕ) (most : ℕ) (a : ℕ) (p : Mono) : Option (Same S room [p]) := match fuel with
 | 0 => none
 | fuel + 1 => do
  let l := p.fs.zipIdx.filter (·.1.has a); let f ← least (1073741824 - ·.1.size) l
  let l := l.filter (·.2 ≠ f.2); let on (x y : Fac × ℕ) (e : ℕ) := if most < e then none else (Same.step (joining room p x.2 y.2) p).bind (·.bind fun q => if q.fs.any (·.has a) then pressIn fuel (most - e) a q else some .refl)
  if f.1.size < 64 ∨ l.length < 2 then meet false false most f.2 p else if p.fs.any (!·.brief) then none else
  let x :: x' :: _ := l.mergeSort (·.1.span a ≥ ·.1.span a) | none
  let y :: y' :: _ := l.mergeSort (·.1.fine a ≤ ·.1.fine a) | none
  let step (g : Fac × ℕ) := (g.1.step.get a).natAbs
  if x.1.axes = x'.1.axes ∧ x.1.size * x'.1.size ≤ 64 ∧ step x % step x' = 0 ∧ ((l.filter fun g => step g < step x').map (·.1.span a)).sum < 3 * step x' then on x x' 0 else
  if y.1.size * y'.1.size ≤ 4 ∧ twos (step y) = twos (step y') then on y y' 0 else
  let cost (g : Fac × ℕ) := let e := sampled room p f g; (e, e + 3 * min e (guess room p f g).2)
  if (cost x).2 < (cost y).2 then on f x (cost x).1 else on f y (cost y).1
@[inline, irreducible] def press (most : ℕ) (a : ℕ) (p : Mono) : Option (Same S room [p]) := pressIn plenty most a p
def reduceIn (fuel : ℕ) (lazy fuse : Bool) (p : Mono) : Same S room [p] := match fuel with
 | 0 => .refl
 | fuel + 1 =>
  match (free room p lazy fuse).findSome? fun l => (l ()).findSome? fun s => (Same.step s p).map (s matches .digits .. | .cut .., ·) with
  | some (b, x) => (x.bind (reduceIn fuel lazy (fuse ∧ !b) ·)).getD x
  | none => let ties := p.ties room
    let starts := ((ties.filter (p.win.get · = 0)).mergeSort (p.widest · ≤ p.widest ·) ++ ties.filter (p.win.get · ≠ 0)).filterMap fun a =>
      if lazy ∧ (p.win.get a ≠ 0 ∨ p.fs.any fun f => f.long ∧ f.has a) ∧ 64 < bulk (p.fs.filter (·.has a)) then none else (least (·.1.fine a) (p.fs.zipIdx.filter (·.1.has a))).map (a, ·.2)
    match starts.findSome? (meet lazy false 3000 ·.2 p) <|> (if ¬lazy ∧ 1 < p.fs.countP (fun f => !f.long ∧ 200000 < f.size) then starts.findSome? fun (a, h) => meet false true (256 * p.widest a) h p else none) <|> (if lazy ∨ S.thrift < 16 then none else starts.findSome? (crown p ·.1)) <|>
        (if lazy ∨ S.thrift % 2 = 0 then none else starts.findSome? fun (a, _) => (least (1073741824 - ·.1.size) (p.fs.zipIdx.filter fun f => !f.1.long ∧ f.1.has a)).bind fun f => meet false false (2 * f.1.size) f.2 p) <|> (List.range (if lazy then 2 else 40)).findSome? fun n => starts.findSome? fun (a, h) => let w := p.widest a; let most := (max 6000 (64 * w) <<< n)
        meet lazy true most h p <|> meet lazy false most h p <|> if lazy then none else (if 3 < w ∧ p.win.get a = 0 then press (max most (512 * w)) a p else none) <|> sink most false a p with
    | some x => (x.bind (reduceIn fuel lazy false ·)).getD x
    | none => .refl
@[inline, irreducible] def reduce (lazy fuse : Bool) (p : Mono) : Same S room [p] := reduceIn plenty lazy fuse p
/-- One factor for all. -/
def expandIn (fuel : ℕ) (p : Mono) : Option (Same S room [p]) := match fuel with
 | 0 => none
 | fuel + 1 => match p.fs.zipIdx.mergeSort (·.1.size ≤ ·.1.size) with
  | (_, i) :: (_, j) :: _ => do (← Same.step (joining room p i j) p).bind (expandIn fuel)
  | _ => some .refl
@[inline, irreducible] def expand (p : Mono) : Option (Same S room [p]) := expandIn plenty p
def order (f g : Fac) : Bool := let k (f : Fac) := if f.long then 0 else f.size; k g < k f ∨ k g = k f ∧ g.key ≤ f.key
def keyOf (fs : List Fac) (h : UInt64) : ℕ := (fs.foldl (mix 5 · ·.key) h >>> 2).toNat
def Mono.brief (p : Mono) (most : ℕ) : Bool := p.win = .nil ∧ (p.scale.deep ≤ 40 ∨ p.fs.isEmpty) ∧ (bulk p.fs ≤ most ∨ p.fs.length = 1 ∧ !p.fs.any (·.long))
/-- Same.each, by halves on several threads. -/
def eachAbreast (f : ∀ p, Option (Same S room [p])) : ℕ → ∀ ps, Option (Same S room ps)
  | 0, ps => Same.each f ps
  | d + 1, ps => let k := ps.length / 2; if k < 2 then Same.each f ps else
      later (fun x y => x.bind fun a => y.map fun b => ⟨a.1 ++ b.1, fun _ h _ hl => by rw [Same.worth_append, a.2 _ h _ hl, b.2 _ h _ hl, ← Same.worth_append, List.take_append_drop]⟩)
        (.spawn (fun _ => eachAbreast f d (ps.take k)) 2) (eachAbreast f d (ps.drop k))
def find (S : Alg) (room : Ix) (ps : List Mono) : Same S room ps := let size := room.axes.foldl (fun n a => n * (room.get a + 1).toNat) 1
  let one (p : Mono) := Same.copied fun _ => (reduce (512 < size) true p).bind (Same.step (.sort order))
  let x := if 3 < ps.countP (24 < ·.fs.length) then .abreast (one · |>.getD .refl) ps else (eachAbreast one (if ps.any (8 < ·.fs.length) then 6 else 0) ps).getD .refl
  if x.1.length < 2 then x else
  let x := x.trans (.group fun p => (keyOf p.fs (p.off.key (p.win.key 0)), p.fs.length))
  let x := x.trans (.group fun p => match p.fs with
    | f :: fs => if f.long ∨ 40 < p.scale.deep then (keyOf p.fs (p.off.key (p.win.key 0)), p.fs.length) else
      (keyOf fs ((p.off.zip (fun o s => if s = 0 then o else o % s + o / (512 * s) * 512 * s) f.step).key (f.step.key (p.win.key 1))), fs.length)
    | [] => (0, 0))
  if x.1.countP (·.brief 16) < 2 then x else
  ((x.bind fun p => if p.brief 16 then expand p else some .refl).getD x).trans (.group fun p => if p.brief 16 then (0, 0) else (keyOf p.fs (p.off.key (p.win.key 0)), p.fs.length))
def flatten (S : Alg) (room : Ix) (ps : List Mono) : Same S room ps :=
  (eachAbreast (fun p => Same.copied fun _ => (reduce false false p).bind fun p => (expand p).bind (·.bind fun p => Same.step (joining room p 0 none) p <|> some .refl)) 5 ps).getD .refl
end KL.Tape
