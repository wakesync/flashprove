-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Changes of a job's variables, and the removal of its ties and range conditions. -/
import FV.Lower.Job
namespace FV.Low
open KL (Var)

namespace Solve

/-! ## The rules -/

/-- v gives way to the variables new, and takes the value b. -/
def change (j : Job) (v : Var) (new : List Var) (b : Lin) : Job :=
  ⟨j.coef, j.vars.erase v ++ new.filter (·.top ≠ 0), j.out.map (·.subst v b), j.fs.map fun f => ⟨f.kind, f.args.map (·.subst v b)⟩⟩

/-- The part of the job in which v = first + K v1 + v2, for v1 < m and v2 < K. -/
def block (j : Job) (v : Var) (first m K : ℕ) : Job :=
  let name := j.fresh; let v1 : Var := ⟨m - 1, name⟩; let v2 : Var := ⟨K - 1, name + 1⟩
  change j v [v1, v2] (.of first [(K, v1), (1, v2)])

/-- Blocks (m, K) that follow one another from first to the end of v's range. -/
def blocks (j : Job) (v : Var) : (first : ℕ) → List (ℕ × ℕ) → M (List Job)
  | first, [] => do
    need (first = v.top + 1) s!"the pieces don't make up the range of {v}"
    pure []
  | first, (m, K) :: l => do
    need (first + m * K ≤ v.top + 1) s!"a piece lies past the range of {v}"
    let js ← blocks j v (first + m * K) l
    pure (if m * K = 0 then js else block j v first m K :: js)

def inBlocks (v : Var) (sizes : List (ℕ × ℕ)) : Pass := fun j =>
  if v.top ≠ 0 ∧ (1, v.top + 1) ∈ sizes then pure [j] else do
    need (v ∈ j.vars) s!"{v} is no variable of {j}"
    blocks j v 0 sizes

/-- The runs between the points, which are brought into first..n. -/
def gaps (n : ℕ) : (first : ℕ) → List ℕ → List (ℕ × ℕ)
  | first, [] => [(1, n - first)]
  | first, p :: l => let p := max first (min p n); (1, p - first) :: gaps n p l
end Solve

/-- Cuts v's range before each of these rising points. Empty pieces are left out. -/
def cutAt (v : Var) (points : List ℕ) : Pass := Solve.inBlocks v (Solve.gaps (v.top + 1) 0 points)
/-- v = head | K v1 + v2 | tail, where c + v is a multiple of K at the start of the middle. -/
def splitBy (v : Var) (K : ℕ) (c : ℤ := 0) : Pass :=
  let n := v.top + 1; let head := min n (-c % (K : ℤ)).toNat; let m := (n - head) / K
  Solve.inBlocks v [(1, head), (m, K), (1, n - head - m * K)]

namespace Solve

/-- The job under the condition 0 ≤ a < n. -/
def given (j : Job) (n : ℕ) (a : Lin) : Job := { j with fs := j.fs ++ [.within n a] }

/-- a = low + B high -/
def low (a : Lin) (B : ℤ) : Lin := ⟨a.c, a.ms.filter (·.1 % B ≠ 0)⟩
def high (a : Lin) (B : ℤ) : Lin := ⟨0, (a.ms.filter (·.1 % B = 0)).map fun m => (m.1 / B, m.2)⟩
/-- The k for which B k lies in a's range: the first, and how many. -/
def carries (a : Lin) (B : ℤ) : ℤ × ℕ := let first := -(-a.lo / B); (first, (a.hi / B + 1 - first).toNat)

/-- What to do about a condition. -/
inductive Rule
  /-- It never holds. -/
  | kill
  /-- It always holds. -/
  | drop
  /-- A tie is, for each carry, a tie of its low part and one of its high part. -/
  | digits (B : ℤ)
  /-- A tie gives the value of a variable of weight 1 or -1. -/
  | isolate (v : Var)
  | cut (v : Var) (points : List ℕ)
  | split (v : Var) (K : ℕ)
  | stuck

/-- Jobs for "given j n a". -/
def Rule.use (j : Job) (n : ℕ) (a : Lin) : Rule → M (List Job)
  | .kill => do
    need (a.hi < 0 ∨ n ≤ a.lo) "solve: the condition may hold"
    pure []
  | .drop => do
    need (0 ≤ a.lo ∧ a.hi < n) "solve: the condition may fail"
    pure [j]
  | .digits B => do
    need (n = 1 ∧ 0 < B) "solve: no tie"
    let x := low a B; let y := high a B; let ks := carries x B
    pure <| (List.range ks.2).map fun (i : ℕ) => given (given j 1 (x.add ⟨ks.1 + i, []⟩ (-B))) 1 (y.add ⟨ks.1 + i, []⟩)
  | .isolate v => do
    need (n = 1 ∧ v ∈ j.vars ∧ (a.weight v = 1 ∨ a.weight v = -1)) s!"solve: can't solve {a} for {v} in {j}"
    let b := Lin.add ⟨0, []⟩ (a.without v) (-a.weight v)
    pure [given (change j v [] b) (v.top + 1) b]
  | .cut v points => cutAt v points (given j n a)
  | .split v K => splitBy v K 0 (given j n a)
  | .stuck => throw s!"solve: too many pieces for 0 ≤ {a} < {n} in {j}"

/-! ## The choices, on which no proof depends -/

/-- The first entry that no later one beats. -/
def best {α : Type} (beats : α → α → Bool) : List α → Option α
  | [] => none
  | x :: l => some (l.foldl (fun x y => if beats y x then y else x) x)
def gcdOf (ms : List (ℤ × Var)) : ℕ := ms.foldl (fun g m => g.gcd m.1.natAbs) 0
def bothSigns (ms : List (ℤ × Var)) : Bool := ms.any (0 < ·.1) && ms.any (·.1 < 0)

/-- Two long variables of opposite signs are split until their high parts have the same weight. -/
def commonWeight (ms : List (ℤ × Var)) : Option Rule := do
  let span (m : ℤ × Var) := m.1.natAbs * m.2.top
  let p ← best (span · > span ·) (ms.filter (0 < ·.1)); let q ← best (span · > span ·) (ms.filter (·.1 < 0))
  let L := p.1.natAbs.lcm q.1.natAbs
  guard (1000 * L ≤ min (span p) (span q))
  let m ← [p, q].find? (·.1.natAbs < L)
  pure (.split m.2 (L / m.1.natAbs))

/-- For a tie of several variables. -/
def tieRule (a : Lin) : Option Rule := Id.run do
  if 1 < gcdOf a.ms then return some (.digits (gcdOf a.ms))
  let (units, others) := a.ms.partition (·.1.natAbs = 1)
  for (B : ℕ) in (others.map (·.1.natAbs)).mergeSort do
    let count := (carries (low a B) B).2
    if count ≤ 1 ∨ count = 2 ∧ bothSigns (high a B).ms then return some (.digits B)
  let some (_, v) := best (fun (x y : ℤ × Var) => y.2.top ≤ x.2.top) units | return none
  let B := gcdOf others
  return some (if bothSigns others ∧ 1 < B ∧ B ≤ v.top then .split v B else (commonWeight others).getD (.isolate v))

/-- Cuts the variable of the largest weight: one piece where the condition always holds, two where it never does, and single values between. -/
def cutRule (n : ℕ) (a : Lin) : Rule := Id.run do
  let some (m, v) := best (fun (x y : ℤ × Var) => y.1.natAbs < x.1.natAbs) a.ms | return .stuck
  let r := a.without v; let top : ℤ := n - 1
  let (m, l, h) := if m < 0 then (-m, top - r.hi, top - r.lo) else (m, r.lo, r.hi)
  let fit (x : ℤ) := min (v.top + 1) x.toNat
  let (s0, s1) := (fit (-(h / m)), fit ((top - l) / m + 1))
  let (a0, a1) := (fit (-(l / m)), fit ((top - h) / m + 1))
  let (a0, a1) := if a1 ≤ a0 then (s1, s1) else (a0, a1)
  if 3000 ≤ a0 - s0 + (s1 - a1) then return .stuck
  return .cut v (List.range' s0 (a0 + 1 - s0) ++ List.range' a1 (s1 + 1 - a1))

/-- The place of a condition, and its rule. Ranges come before ties, and short ones before long ones. -/
def choose (j : Job) : Option (ℕ × Rule) :=
  let all : List (ℕ × ℕ × Lin) := j.fs.zipIdx.filterMap fun | (⟨.within n, args⟩, i) => some (i, n, args.headD default) | _ => none
  match all.find? fun (_, n, a) => a.hi < 0 ∨ (n : ℤ) ≤ a.lo with
  | some (i, _) => some (i, .kill)
  | none =>
    let rank (x : ℕ × ℕ × Lin) := x.2.2.ms.length + if 1 < x.2.1 then 0 else 1000
    (best (rank · < rank ·) all).map fun (i, n, a) =>
      (i, if 0 ≤ a.lo ∧ a.hi < n then .drop else (if n = 1 ∧ 1 < a.ms.length then tieRule a else none).getD (cutRule n a))

def run : (fuel : ℕ) → Pass
  | 0, j => throw s!"solve: no end to {j}"
  | fuel + 1, j => match choose j with
    | none => pure [j]
    | some (i, rule) => match j.fs[i]? with
      | some ⟨.within n, [a]⟩ => rule.use { j with fs := j.fs.eraseIdx i } n a >>= Pass.all (run fuel)
      | _ => throw s!"solve: a condition hasn't one argument in {j}"
end Solve

/-- Leaves no factor of the kind within. -/
def solve : Pass := Solve.run 1000
end FV.Low
