-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A tie between two radices, or eq at an affine form, is summed from the lowest digits on. The carry is a variable with a short table.
   The idea is that of verifier/src/compile/products.rs. -/
import FV.Lower.Fuse
namespace FV.Low
open KL (Var)
namespace Ladder

/-! ## The rules -/

/-- eq at x is eq at its lowest s bits, times eq at the others, which comes first. -/
def halves (s : ℕ) : Fac → M (List Fac)
  | ⟨.eq bits, [x]⟩ => do
    let (y, z) := (Tables.low x (2 ^ s), Tables.high x (2 ^ s))
    need (0 ≤ y.lo ∧ y.hi < 2 ^ s ∧ 0 ≤ z.lo) "halves: a carry"
    pure [⟨.eq ((bits.filter (s ≤ ·.1)).map fun b => (b.1 - s, b.2)), [z]⟩, ⟨.eq (bits.filter (·.1 < s)), [y]⟩]
  | _ => throw "halves: not eq"

/-- A new variable takes the value of place, and stands for it, t times, in the first factor. -/
def named (j : Job) (place : Lin) (t : ℤ) (y : Var) : Job := match j.fs with
  | [] => j
  | f :: fs => ⟨j.coef, j.vars ++ [y], j.out, .tie place ⟨0, [(1, y)]⟩ :: ⟨f.kind, f.args.map fun a => (a.add place (-t)).add ⟨0, [(1, y)]⟩ t⟩ :: fs⟩
def reads (gone : List Var) (f : Fac) : Bool := f.vars.any (· ∈ gone)
/-- Then the other factors on gone are summed at each of its values. -/
def merge (R : Base) (j : Job) (gone : List Var) (place : Lin) (t : ℤ) (top : ℕ) : M Job := do
  let y : Var := ⟨top, j.fresh⟩; let k := named j place t y
  need (0 ≤ place.lo ∧ place.hi ≤ top ∧ y ∉ place.vars ∧ y ∉ gone ∧ j.fs ≠ []) "merge: the place leaves its range"
  let on := k.fs.tail.filter (reads gone)
  let others := (Contract.variablesOf on ++ place.vars).eraseDups.filter (· ∉ gone)
  let r ← scattered R on gone others place (top + 1)
  let k ← k.summed gone [.table r (Lin.add ⟨0, [(1, y)]⟩ (.radix others) (top + 1 : ℕ))] (k.fs.tail.filter (!reads gone ·))
  pure { k with fs := k.fs.tail ++ k.fs.take 1 }
def summed (R : Base) (j : Job) (gone : List Var) : M Job := do
  let q ← Contract.reduce R (j.fs.filter (reads gone)) gone 3
  need (q.2 = []) "summed: a variable is left"
  j.summed gone q.1 (j.fs.filter (!reads gone ·))

inductive Act
  | first (i : ℕ) | halves (i s : ℕ) | tables (but : ℕ) (on : List Var) | split (v : Var) (K : ℕ) | solve (i : ℕ) (rule : Solve.Rule)
  | fuse (u v : Var) | merge (gone : List Var) (place : Lin) (t : ℤ) (top : ℕ) | sum (gone : List Var)
def Act.use (R : Base) : Act → Pass
  | .first i, j => pure [{ j with fs := j.fs.drop i ++ j.fs.take i }]
  | .halves i s, j => do
    let fs ← j.fs.zipIdx.mapM fun q => if q.2 = i then Ladder.halves s q.1 else pure [q.1]
    pure [{ j with fs := fs.flatten.filter fun f => !(f.kind matches .eq []) }]
  | .tables but on, j => do pure [{ j with fs := (← j.fs.zipIdx.mapM fun q => if q.2 ≠ but ∧ reads on q.1 then Tables.tabulate R q.1 else pure [q.1]).flatten }]
  | .split v K, j => splitBy v K 0 j
  | .solve i rule, j => match j.fs[i]? with
    | some ⟨.within n, [a]⟩ => rule.use { j with fs := j.fs.eraseIdx i } n a
    | _ => throw "not a condition"
  | .fuse u v, j => do pure [← Fuse.joined R u v j >>= Fuse.fused u v]
  | .merge gone place t top, j => do pure [← Ladder.merge R j gone place t top]
  | .sum gone, j => do pure [← summed R j gone]

def follow {σ : Type} (R : Base) (choose : σ → Job → Option (Act × σ)) : (fuel : ℕ) → σ → Pass
  | 0, _, j => pure [j]
  | fuel + 1, state, j => match choose state j with
    | none => pure [j]
    | some (act, next) => act.use R j >>= Pass.all (follow R choose fuel next)

/-! ## The choices, on which no proof depends -/

open Tables (trailing bitLength)
local instance : Inhabited Var := ⟨⟨0, 0⟩⟩
def arg (f : Fac) : Lin := f.args.headD default
def width (f : Fac) : ℕ := match f.kind with | .eq bits => bits.foldl (fun k b => max k (b.1 + 1)) 0 | _ => 0
/-- Where eq parts without a carry. -/
def free (f : Fac) : Option ℕ := let x := arg f; let top := bitLength (x.lo.toNat ^^^ x.hi.toNat)
  if width f = 0 ∨ x.ms.isEmpty ∨ x.ms.any (·.1 < 0) then none else
  (x.ms.map (trailing ·.1) ++ if top < width f then [top] else []).find? fun s => 0 < s ∧ (Tables.low x (2 ^ s)).hi < 2 ^ s
/-- These factors part when v is split by K. -/
def soft (fs : List Fac) (v : Var) (K : ℕ) : Bool := fs.all fun f => v ∉ f.vars || match f.kind with
  | .eq _ => let B := (arg f).weight v * K; B = 2 ^ trailing B ∧ (Tables.low ((arg f).without v) B).hi < (arg f).weight v
  | .power .. => v ∉ (f.args.getD 1 default).vars
  | _ => false
def span (f : Fac) : ℕ := ((arg f).hi - (arg f).lo).toNat + 1
def summable (j : Job) (fs : List Fac) (v : Var) : Bool := j.out.all (v ∉ ·.vars) && fs.all fun f => v ∉ f.vars ||
  (f.kind matches .table ..) || (f.kind matches .eq _ | .power ..) && f.vars.all fun u => u = v ∨ span f ≤ 4096

/-- A form with weights over 0, and the digits to which it is tied, by rising weight. eq has none. With tails, a split may leave a rest.
many says that the job is one of many, and bold allows tails and far steps. -/
structure Carrier where
  (sign : ℤ) (tails many bold : Bool) (x : Lin) (digits : List (ℤ × Var)) (rest : List Fac) (width : ℕ)
def carrier (j : Job) (i : ℕ) (sign : ℤ) (tails : Bool) (how : Bool × Bool) : Option Carrier := do
  let f ← j.fs[i]?; let a := Lin.add ⟨0, []⟩ (arg f) sign; let (up, down) := a.ms.partition (0 < ·.1)
  let digits := (down.map fun m => (-m.1, m.2)).mergeSort (·.1 ≤ ·.1)
  guard (if f.kind matches .within 1 then !digits.isEmpty ∧ digits.map (·.1) = (digits.scanl (fun w m => w * (m.2.top + 1 : ℕ)) 1).dropLast else sign = 1 ∧ 0 < width f ∧ down.isEmpty)
  pure ⟨sign, tails, how.1, how.2, ⟨a.c, up⟩, digits, j.fs.eraseIdx i, width f⟩

namespace Carrier
variable (j : Job) (c : Carrier) (B : ℕ)
/-- Tables may be read at its digits, as nothing carries. -/
def alone (m : ℤ × Var) : Bool := m.1 = 1 ∧ 8 ≤ B ∧ (m.2.top + 1) % B = 0 ∧ Tables.low (c.x.without m.2) B = ⟨0, []⟩ ∧ soft (c.rest.filter fun f => !(f.kind matches .table ..)) m.2 B
/-- So many values of the variable have a say below B. -/
def under (m : ℤ × Var) : ℕ := let K := B / B.gcd m.1.natAbs; if K = 1 ∨ K ≤ m.2.top ∧ ((c.tails ∨ (m.2.top + 1) % K = 0) ∧ soft c.rest m.2 K ∨ c.alone B m) then K else m.2.top + 1
def partners (m : ℤ × Var) : List Var := if c.under B m ≤ m.2.top then [] else
  (Contract.variablesOf (c.rest.filter (m.2 ∈ ·.vars))).filter fun v => c.x.weight v % B = 0
def low : List (ℤ × Var) := c.x.ms.filter (·.1 % B ≠ 0)
/-- A variable with far steps had better stay. -/
def gone (m : ℤ × Var) : Bool := let n := c.under B m; let near := B + (((c.low B).filter (·.1 < m.1)).map fun m => m.1 * (c.under B m - 1 : ℕ)).sum
  summable j c.rest m.2 && 2 * vol (c.partners B m) ≤ n && (!c.bold || near + m.1 * (n - 1) ≤ n * (near + m.1 % B * (n - 1)))
def parts : Bool := c.x.c % B + ((c.low B).map fun m => m.1 * (c.under B m - 1 : ℕ)).sum < B
def last : ℕ := c.digits.getLast?.elim 1 (·.1.toNat)
def isEq : Bool := c.digits.getLast?.all fun m => soft c.rest m.2 1 && c.rest.any fun f => 0 < Ladder.width f ∧ m.2 ∈ f.vars
/-- Each base, and whether it lies where the last digit can't be split. -/
def bases : List (ℕ × Bool) := let most := (c.x.hi - c.x.lo).toNat
  let inner (w : ℕ) := ((List.range' 1 30).map (2 ^ ·)).takeWhile (w * · ≤ 2 * most)
  if c.digits.isEmpty then ((inner 1).take c.width).map (·, false) else
  (c.digits.flatMap fun (w, v) => let w := w.toNat; (w, false) :: (inner w).filterMap fun K =>
    if v.top < K then none else if (v.top + 1) % K = 0 ∧ soft c.rest v K then some (w * K, false) else if w = c.last ∧ c.isEq then some (w * K, true) else none).tail

/-- What a base makes of the form. -/
structure Level where
  (base carries : ℕ) (parts : Bool)
  /-- The values of the variables that the summed ones draw in, and of all beside the carry. -/
  (drawn beside : ℕ)
  /-- For each variable: under, whether it is done with, and whether tables read its digits. -/
  each : List (ℕ × Bool × Bool)
def level : Level :=
  let parts := c.parts B; let low := (c.low B).map fun m => (m, c.under B m, !parts && c.gone j B m)
  let drawn := (low.flatMap fun q => if q.2.2 then c.partners B q.1 else []).eraseDups
  let most := c.x.c % B + (low.map fun q => (if q.2.2 then q.1.1 else q.1.1 % B : ℤ) * (q.2.1 - 1 : ℕ)).sum
  ⟨B, if parts then 1 else most.toNat / B + 1, parts, vol drawn, vol drawn * (low.map fun q => if q.2.2 then 1 else q.2.1).prod,
    c.x.ms.map fun m => (low.lookup m).elim (1, true, false) fun q => (q.1, parts || q.2, !soft c.rest m.2 q.1)⟩

/-- In cycles, from level a to level b, or to the end. A table of digits serves several jobs, or many. -/
def cost (a : Level) (b : Option Level) : ℕ :=
  let step := 4 * Contract.instruction; let A := a.base
  let both := c.x.ms.zip (a.each.zip (b.elim (c.x.ms.map fun m => (m.2.top + 1, true, false)) (·.each)))
  let sizes := a.carries :: both.map fun (m, u, v) => if u.2.1 then v.1 / u.1 else if b.any fun b => m.1 / A % (b.base / A : ℕ) = 0 then 1 else v.1
  let p := sizes.prod
  let mine := c.digits.filter fun m => A < m.1.toNat * (m.2.top + 1) ∧ b.all (m.1.toNat < ·.base)
  let table (n : ℕ) := if mine.length = 1 ∧ mine.all (!soft c.rest ·.2 1) then 0 else if 1 < mine.length ∧ (4096 < n ∨ mine.any (!summable j c.rest ·.2)) then 2 ^ 40
    else if c.many ∧ n ≤ 8192 then n else 7 * n + if 256 < n then 7 * n else 0
  match b with
  | none =>
    let all := c.digits.getLast?.elim 0 fun m => m.1.toNat * (m.2.top + 1)
    if all ≠ 0 ∧ (c.x.c < 0 ∨ all ≤ c.x.hi) then 8 * min p (all / A) + table (all / A) + 10 * c.x.ms.length * step
    else 8 * p + step + table (if 1 < mine.length then all / A else (c.x.hi - c.x.lo).toNat / A + 1)
  | some b =>
    let tails := both.countP fun (m, u, v) => (m.2.top + 1) % v.1 ≠ 0 ∧ (m.2.top + 1) % u.1 = 0
    let upper := (both.map fun (m, u, v) => if u.1 < v.1 ∧ v.2.2 then (m.2.top + 1) / v.1 else 1).prod
    tails * (5 * step + 20 * p) + if b.parts then (8 * p + 20) * upper + step + table (b.base / A) else if 128 < b.beside then 2 ^ 40 else
    (if sizes.countP (1 < ·) ≤ 1 then 4 else 17) * p * b.drawn + 9 * b.beside * b.carries * (b.base / A) + 3 * step + (mine.length - 1) * step

/-- The least cost, and the first base on its way. -/
def plan : ℕ × Option ℕ :=
  let best (a : Level) (later : List (Level × Bool × ℕ)) := later.foldl (init := (c.cost j a none, none)) fun way (b, apart, rest) =>
    if apart ∧ a.base < c.last ∨ way.1 ≤ rest then way else let n := rest + c.cost j a b; if n < way.1 then (n, if apart then none else some b.base) else way
  best (c.level j 1) (c.bases.foldr (fun q later => let a := c.level j q.1; (a, q.2, (best a later).1) :: later) [])
end Carrier

/-- The steps at one base, in their order. The last two end a tie. -/
inductive Phase | survey | split | merge | cut | part (sums : Bool) | isolate | drop | tables | sum | loose | fuse | again
structure State where
  (phase : Phase := .survey) (base : ℕ := 0) (sign : ℤ := 1) (tails := false) (vars : List Var := [])

def halving (j : Job) (first : ℕ) : Option Act := (j.fs.zipIdx.drop first).findSome? fun q => (free q.1).map (.halves q.2)

structure Way where
  (place : ℕ) (on : Carrier) (cost : ℕ) (base : Option ℕ)
def ways (how : Bool × Bool) (tie : Bool) (j : Job) : List Way := (List.range j.fs.length ×ˢ [1, -1] ×ˢ [false, true]).filterMap fun (i, sign, tails) => do
  let c ← carrier j i sign tails how
  guard (c.digits.isEmpty ≠ tie ∧ (tie ∨ 32 ≤ c.x.hi - c.x.lo) ∧ (tails → c.bold ∧ c.x.vars.any fun v => 40 ≤ (v.top + 1) / 2 ^ trailing (v.top + 1 : ℕ)))
  guard (vol ((c.x.vars ++ c.digits.map (·.2)).filter fun v => j.out.any (v ∈ ·.vars)) ≤ 16)
  let plan := c.plan j
  guard (plan.1 < 2 ^ 40 ∧ (tie ∨ plan.2.isSome))
  pure ⟨i, c, plan.1, plan.2⟩

/-- Easy conditions come first, then the cheapest tie, then the widest eq. -/
def survey (how : Bool × Bool) (j : Job) : Option (Act × State) :=
  let begin (w : Way) : Act × State := (.first w.place, ⟨if w.base.isSome then .split else .fuse, w.base.getD 0, w.on.sign, w.on.tails, []⟩)
  let wide (w : Way) := w.on.x.hi - w.on.x.lo
  match Fuse.clean j <|> Solve.choose j with
  | some (i, rule) => let a := arg j.fs[i]!
    if (Fuse.clean j).isSome ∨ !(j.fs[i]!.kind matches .within 1) ∨ a.ms.length < 3 ∨ a.hi < 0 ∨ 0 < a.lo ∨ 1 < Solve.gcdOf a.ms then some (.solve i rule, {}) else
    let easy := halving j 0 <|> ((Fuse.pairs j).find? (·.2.1 = 0)).map (fun q => .fuse q.2.2.1 q.2.2.2) <|>
      ((Fuse.trimming a).filter fun | .cut v _ => !soft (j.fs.eraseIdx i) v 1 | _ => false).map (.solve i)
    easy.map (·, {}) <|> (Solve.best (·.cost < ·.cost) (ways how true j)).map begin
  | none => (halving j 0).map (·, {}) <|> (Solve.best (fun a b => wide b < wide a ∨ a.place = b.place ∧ a.cost < b.cost) (ways how false j)).map begin

/-- The carrier is the first factor. -/
def choose (how : Bool × Bool) (s : State) (j : Job) : Option (Act × State) :=
  let B := s.base; let n := j.fs.length; let go (phase : Phase) (vars := s.vars) : State := { s with phase, vars }
  match s.phase, carrier j 0 s.sign s.tails how with
  | .split, some c => some <| match c.x.ms.find? fun m => 1 < c.under B m ∧ c.under B m ≤ m.2.top, c.digits.find? fun m => m.1.toNat < B ∧ B < m.1.toNat * (m.2.top + 1), halving j 1 with
    | some m, _, _ => (.split m.2 (c.under B m), if soft c.rest m.2 B then s else go .split [m.2])
    | _, some m, _ => (.split m.2 (B / m.1.toNat), s)
    | _, _, some act => (act, s)
    | _, _, _ => if c.parts B then (.first 0, go (.part (s.vars ≠ [] ∧ c.digits.isEmpty ∧ (c.low B).all (summable j c.rest ·.2)))) else
      let gone := ((c.low B).filter (c.gone j B)).map (·.2); (.tables 0 gone, go .merge gone)
  | .merge, some c => let place := Lin.of (c.x.c % B) ((c.low B).map fun m => (if m.2 ∈ s.vars then m.1 else m.1 % B, m.2))
    some (.merge s.vars place s.sign (place.hi.toNat / B * B + B - 1), go .cut)
  | .cut, _ => some (.split j.vars.getLast! B, go (.part true))
  | .part sums, some c => let low := (c.low B).map (·.2)
    some (if c.digits.isEmpty then (.halves 0 B.log2, go (if sums then .tables else .survey) low) else (.solve 0 (.digits B), go (if sums then .isolate else .survey) low))
  | .isolate, _ => some (.solve (n - 2) (.isolate s.vars.head!), go .drop (((arg j.fs[n - 2]!).vars.filter (· ∉ s.vars)).filter (summable j (j.fs.eraseIdx (n - 2)))))
  | .drop, _ => some (.solve (n - 1) .drop, go .tables)
  | .tables, _ => some (.tables n s.vars, go .sum)
  | .sum, _ => some (.sum s.vars, go .loose)
  | .loose, _ => let first := j.fs.head?.elim [] Fac.vars
    let loose := first.filter fun v => summable j j.fs v ∧ j.fs.tail.all fun f => v ∉ f.vars ∨ f.vars = [v] ∨ (f.kind matches .table ..) ∧ f.vars ⊆ first
    if loose = [] ∨ vol first < 256 then survey how j else some (.tables n loose, go .sum loose)
  | .fuse, some c => some <| match c.digits with
    | v :: u :: _ => if s.vars.isEmpty then (.tables 0 (c.digits.map (·.2)), go .fuse [v.2]) else (.fuse u.2 v.2, go .again)
    | l => (.solve 0 (.isolate l.head!.2), {})
  | .again, _ => some (.first (j.fs.findIdx (·.kind matches .within _)), go .fuse)
  | _, _ => survey how j
end Ladder

/-- Where the ladder follows, hard ties wait for it. -/
def untied (R : Base) : Pass := fun j => if R matches .late _ then Fuse.easy 100 j else solveFused R j
/-- Leaves the ties that don't suit it. -/
def ladder (R : Base) (how : Bool × Bool) : Pass := fun j => tryCatch (Ladder.follow R (Ladder.choose how) 400 {} j) fun _ => pure [j]
end FV.Low
