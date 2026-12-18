-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvenGuide.lean: the guide to normal forms. Untrusted: nothing rests on what it gives. -/
import KL.Even
import ThirdParty.Mathlib.Sort
namespace KL.Even

abbrev Ask := Var × ℕ
inductive Fit | yes (ps : List (Var × Aff)) | cut (l : List Ask) | no
/-- The axis u of weight m reaches over the limit, and can be cut there. -/
def across (limit : ℕ) (m : ℕ × Var) : Option Ask := let s := m.2.top + 1
  if 0 < m.1 ∧ m.1 < limit ∧ limit < m.1 * s ∧ limit % m.1 = 0 ∧ s % (limit / m.1) = 0 then some (m.2, limit / m.1) else none
def fitGo : List (ℕ × Var) → ℕ → List (ℕ × Var) → List (Var × Aff) → List Ask → Bool → List (Var × Aff) × List Ask × Bool
  | [], c, ms, ps, as, ok => (ps, as, ok && c == 0 && ms.all (·.2.top == 0))
  | (w, v) :: ws, c, ms, ps, as, ok => let (mine, rest) := ms.partition (·.1 % w == 0); let d : Aff := ⟨c / w, mine.map fun m => (m.1 / w, m.2)⟩
    if d.most ≤ v.top then fitGo ws (c % w) rest ((v, d) :: ps) as ok else fitGo ws (c % w) rest ps (mine.filterMap (across (w * (v.top + 1))) ++ as) false
/-- Values of the head's axes that give the arguments. -/
def fit (head args : List Aff) : Fit := Id.run do
  if head.length ≠ args.length ∨ (head.zip args).any fun q => q.1.ms = [] ∧ (q.1.c ≠ q.2.c ∨ q.2.ms.any (·.2.top ≠ 0)) ∨ q.2.c < q.1.c then return .no
  let mut (ps, as, ok) : List (Var × Aff) × List Ask × Bool := ([], [], true)
  for (h, a) in head.zip args do
    match h.ms with
    | [(1, v)] => if a.most ≤ h.c + v.top then ps := (v, ⟨a.c - h.c, a.ms⟩) :: ps else ok := false
    | ms =>
      let (live, dead) := ms.partition (·.2.top ≠ 0)
      (ps, as, ok) := fitGo (sortBy (fun x y => y.1 ≤ x.1) live) (a.c - h.c) (tidyA a).ms (dead.map (·.2, num 0) ++ ps) as ok
  return if ok then .yes ps else if as = [] then .no else .cut as

inductive Next | act (a : Act) | ask (l : List Ask) | done
def topName (t : Term) : ℕ := t.fs.foldl (fun n f => f.2.foldl (fun n a => a.ms.foldl (fun n m => max n (m.2.name + 1)) n) n) (t.bound.foldl (fun n v => max n (v.name + 1)) (2 ^ 50))
def occurs (v : Var) (fs : List Factor) : Bool := fs.any fun f => f.2.any fun a => a.ms.any (·.2 = v)
def asking (t : Term) (l : List Ask) : Next := match l.find? (·.1 ∈ t.bound) with
  | some (u, k) => let n := topName t; .act (.cut [(u, [⟨(u.top + 1) / k - 1, n⟩, ⟨k - 1, n + 1⟩])])
  | none => .ask l
def less (a b : Aff) : Aff := ⟨a.c - b.c, a.ms.filterMap fun m => let w := m.1 - b.weight m.2; if w = 0 then none else some (w, m.2)⟩
def alone (a : Aff) : Option Var := match a with | ⟨0, [(1, v)]⟩ => some v | _ => none
def onTie (t : Term) (j : ℕ) (x y : Aff) : Next := Id.run do
  let a := tidyA x; let b := tidyA y; let (a, b) := (less a b, less b a)
  if a ≠ x ∨ b ≠ y then return .act (.factor j (.retie a b))
  if a.most < b.c ∨ b.most < a.c then return .act (.factor j .vanish)
  if a.most = 0 ∧ b.most = 0 then return .act (.factor j .untie)
  for (l, r) in [(a, b), (b, a)] do
    if let some v := alone l then if v ∈ t.bound ∧ r.most ≤ v.top then return .act (.solve j v r false)
  for B in sortBy (· ≤ ·) (((a.ms ++ b.ms).map (·.1)).filter (1 < ·)).eraseDups do
    let low (z : Aff) := z.ms.filter (·.1 % B ≠ 0); let most (z : Aff) := z.c % B + ((low z).map fun m => match across B m with | some q => m.1 * (q.2 - 1) | none => m.1 * m.2.top).sum
    if most a < B ∧ most b < B then
      let as := (low a ++ low b).filterMap (across B)
      let high (z : Aff) : Aff := ⟨z.c / B, (z.ms.filter (·.1 % B = 0)).map fun m => (m.1 / B, m.2)⟩
      return if as = [] then .act (.factor j (.digits B (high a) ⟨a.c % B, low a⟩ (high b) ⟨b.c % B, low b⟩)) else asking t as
  return .done
def joined (t : Term) : Option Act := t.bound.findSome? fun u => t.bound.findSome? fun v =>
  if u ≠ v ∧ t.fs.all fun f => f.2.all fun a => a.weight u = (v.top + 1) * a.weight v then let w : Var := ⟨(u.top + 1) * (v.top + 1) - 1, topName t⟩
    some (.uncut ⟨t.coef, w :: (t.bound.erase u).erase v, subAll (fun x => if x = u then num 0 else if x = v then var w else var x) t.fs⟩ [(w, [u, v])]) else none
def next (D : Defs) (t : Term) : Next := Id.run do
  for v in t.bound do
    if v.top = 0 then return .act (.axis v .single)
    if ¬ occurs v t.fs then return .act (.axis v .count)
  for f in t.fs do if let (.tie 0, [x, y]) := f then for v in [x, y].filterMap alone do if v.top + 1 ∈ [384, 640, 768, 896] ∧ v ∈ t.bound ∧ x.most = y.most then  -- Both sides may have cuts that don't nest.
    for g in t.fs do if let .leaf id := g.1 then for d in D.getD id [] do if let .cut l := fit d.head g.2 then if let some q := l.find? (·.1 = v) then return asking t [q]
  let mut j := 0
  for f in t.fs do
    if let (.tie 0, [x, y]) := f then if (x.ms ++ y.ms).all (·.2 ∈ t.bound) then match onTie t j x y with | .done => pure () | n => return n
    j := j + 1
  j := 0
  for f in t.fs do
    if let (.tie 0, [x, y]) := f then match onTie t j x y with | .done => pure () | n => return n
    j := j + 1
  j := 0
  let mut best : Option (ℕ × Act) := none; let mut late : Option Act := none
  for f in t.fs do
    if let .leaf id := f.1 then
      let mut k := 0
      for d in D.getD id [] do
        match fit d.head f.2 with
        | .yes ps =>
          if (d.terms.take 1).any (·.fs.any fun g => g.1 = f.1 ∧ g.2.map tidyA = d.head.map tidyA) then
            if ((d.absorbs id).bind (beside ps · (t.fs.eraseIdx j))).isSome ∧ (d.cond = none ∨ (f.2.headD (num 0)).vars.all (· ∉ t.bound)) then
              if (D.getD id []).any fun d => (d.absorbs id).any (·.1 = f.1) then return .act (.once j k ps) else late := some (.once j k ps)
            k := k + 1; continue
          let n := d.terms.length
          if n ≤ 1 then return .act (.unfold j k ps (topName t))
          if best.all (n < ·.1) then best := some (n, .unfold j k ps (topName t))
          break
        | .cut l => if d.square id then k := k + 1 else return asking t l
        | .no => k := k + 1
    j := j + 1
  if let (none, some a) := (best, late) then return .act a
  for v in t.bound do
    if best.isNone ∧ (t.fs.any fun f => f.2.length = 4 ∧ (f.2.getD 2 (num 0)).weight v = 1) ∧ t.fs.any fun f => f.1 ≠ .tie 0 ∧ f.2.getLast?.any fun a => a.c ≠ 0 ∧ (a.ms = [(1, v)] ∨ f.2.length = 1 ∧ a.weight v = 1) then
      return .act (.axis v (.cut ⟨0, topName t⟩ ⟨v.top - 1, topName t + 1⟩))
  if let (none, [v], [(.leaf _, [a, b, c, d])]) := (best, t.bound, t.fs) then if v.top < 16 ∧ c.ms.filter (·.1 ≤ 16) = [(1, v)] ∧ ¬ occurs v [(.tie 0, [a, b, d])] then
    return .act (.axis v (.cut ⟨0, topName t⟩ ⟨v.top - 1, topName t + 1⟩))
  if best.isNone then for (f, k) in t.fs.zipIdx do
    if let (.tie 0, [a, b]) := f then for (l, r) in [(a, b), (b, a)] do
      if let some v := alone l then if r.ms = [] ∧ occurs v (t.fs.eraseIdx k) then return .act (.solve k v r true)
  let alone := t.bound.findSome? fun v => if v.top < 20000 ∧ (8 ≤ v.top ∨ t.fs.any fun f => f.2.length = 1 ∧ f.2.any (·.c ≠ 0)) then
    if t.fs.countP (occurs v [·]) = 1 ∧ t.fs.any fun f => f.2.length = 1 ∧ occurs v [f] then
      let k := if t.fs.any fun f => f.2.length = 1 ∧ occurs v [f] ∧ f.2.any (·.c ≠ 0) then (v.top - 1) / 2 else 0; some (Act.axis v (.cut ⟨k, topName t⟩ ⟨v.top - 1 - k, topName t + 1⟩)) else none else none
  return match best.map (·.2) <|> joined t <|> alone with | some a => .act a | none => .done
def affs (q : Eqn) (f : List Var → Aff → List Var → List Var) : List Var :=
  q.terms.foldl (fun l t => t.fs.foldl (fun l x => x.2.foldl (fun l a => f t.bound a l) l) l) ((q.cond.toList ++ q.head).foldl (fun l a => f [] a l) [])
def Eqn.free (q : Eqn) : List Var := (affs q fun bound a l => a.ms.foldl (fun l m => if m.2 ∈ l ∨ m.2 ∈ bound then l else m.2 :: l) l).reverse
def split (D : Defs) (q : Eqn) : Cuts := Id.run do
  let asks := q.terms.foldl (fun l t => match next D t with | .ask a => a.foldl (fun l x => if x ∈ l then l else x :: l) l | _ => l) []
  let free := q.free
  if asks = [] ∧ (q.head ≠ [] ∨ free.all (·.top ≠ 0)) then return []
  let mut n := free.foldl (fun n v => max n (v.name + 1)) (2 ^ 45)
  let mut cs := []
  for v in free do
    let (run, last) := (sortBy (· ≤ ·) ((asks.filter (·.1 = v)).map (·.2) ++ [v.top + 1])).foldl (fun (r : List ℕ × ℕ) k => if r.2 < k ∧ k % r.2 = 0 then (k / r.2 :: r.1, k) else r) ([], 1)
    cs := (v, if run = [last] ∨ run = [] ∧ q.head ≠ [] then [v] else run.mapIdx fun i s => ⟨s - 1, n + i⟩) :: cs
    n := n + run.length
  return cs

/-! Names by how an axis is used -/
abbrev Seen := Var → UInt64
def keyA (c : Seen) (a : Aff) : UInt64 := a.ms.foldl (fun h m => let x := c m.2; if x = 0 then h else h + mix m.1.toUInt64 x) (mix 11 a.c.toUInt64)
def keyF (c : Seen) (f : Factor) : UInt64 := match f.1 with | .leaf _ => f.2.foldl (fun h a => mix h (keyA c a)) (hashH f.1) | _ => f.2.foldl (fun h a => h + mix 3 (keyA c a)) 1
def paint (c : Seen) (vs : List Var) (salt : UInt64) (col : Array UInt64) (f : Factor) : Array UInt64 := let k := mix salt (keyF c f)
  (f.2.foldl (fun (r : Array UInt64 × UInt64) a => (a.ms.foldl (fun col m => col.modify (vs.idxOf m.2) (· + mix (mix k (if f.1 = .tie 0 then keyA c a else r.2)) m.1.toUInt64)) r.1, r.2 + 1)) (col, 0)).1
def ranked (vs : List Var) (col : Array UInt64) : List Var := (sortBy (fun a b => a.1 ≤ b.1) (col.toList.zip vs)).map (·.2)
def names (t : Term) : Cuts := match t.bound with
  | [v] => [(v, [⟨v.top, 2 ^ 50⟩])]
  | vs => let round (col : Array UInt64) := t.fs.foldl (paint (fun v => (col[vs.idxOf v]?).getD (hashV v) ||| 1) vs 0) col
    (ranked vs (round (round (vs.map fun v => mix 17 v.top.toUInt64).toArray))).mapIdx fun i v => (v, [⟨v.top, 2 ^ 50 + i⟩])
instance : Inhabited Eqn := ⟨⟨none, [], []⟩⟩
partial def merge (q : Eqn) : Eqn × Cuts :=
  let free := q.free; let all : List Term := ⟨0, [], [(.leaf 0, q.head ++ q.cond.toList)]⟩ :: q.terms
  let sig := (all.foldl (fun r t => t.fs.foldl (fun r f => f.2.foldl (fun (r : Array UInt64 × UInt64) a => let k := mix r.2 1 ||| 1
    (a.ms.foldl (fun s m => if m.2 ∈ t.bound then s else s.modify (free.idxOf m.2) (· + k * m.1.toUInt64)) r.1, r.2 + 1)) r) r) ((free.map fun _ => (0 : UInt64)).toArray, 0)).1
  let z := free.zip sig.toList
  let up (v : Var × UInt64) := z.find? fun u => u.1 ≠ v.1 ∧ u.2 = (v.1.top + 1).toUInt64 * v.2
  let highs := z.filterMap fun v => (up v).map (·.1)
  let rec climb (v : Var × UInt64) (l : List Var) : List Var := match up v with | some u => if u.1 ∈ l then v.1 :: l else climb u (v.1 :: l) | none => v.1 :: l
  let runs := if highs.Nodup then (z.filter (·.1 ∉ highs)).map fun v => (v.1, climb v []) else free.map fun v => (v, [v])
  let lows := runs.map (·.1)
  let round (col : Array UInt64) := all.foldl (fun new t => let c : Seen := fun v => if v ∈ t.bound then mix 19 v.top.toUInt64 ||| 1 else ((col[lows.idxOf v]?).map (· ||| 1)).getD 0
    t.fs.foldl (paint c lows (t.fs.foldl (fun h f => h + keyF c f) 0)) new) col
  let one := round (runs.map fun r => mix 23 (volume (tops r.2)).toUInt64).toArray
  let cs : List (Var × Var × List Var) := (ranked lows (if one.toList.Nodup then one else round one)).mapIdx fun i v => let r := (runs.lookup v).getD []; (v, ⟨volume (tops r) - 1, i⟩, r)
  let ps := cs.map fun c => (c.1, var c.2.1); let s (v : Var) : Aff := (ps.lookup v).getD (if v.name < 2 ^ 50 then num 0 else var v)
  (⟨q.cond.map fun a => tidyA (a.sub s), q.head.map fun a => tidyA (a.sub s), q.terms.map fun t => ⟨t.coef, t.bound, subAll s t.fs⟩⟩, cs.map (·.2))
def guide : Guide := ⟨fun D _ t => match next D t with | .act a => some a | _ => none, names, split, merge⟩
end KL.Even
