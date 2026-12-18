-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A schedule's steps, with its transcript. Each step's register is the next transcript, whose bytes are what the step gave. -/
import FV.Lower.Beside
import FV.Lower.Exact
import FV.Lower.Unread
namespace FV.Low
open FlashProve.Compiler (TreeShape LeafRule)

/-- The trees that may be opened, each with the register whose bytes are its root. -/
abbrev Roots := List (ℕ × TreeShape × Reg)

def literal (b : FlashProve.Compiler.Bytes) : M Reg := emit .view 6 [] (b.map (·.toNat))
/-- Roots that the plan fixes, which are those of the sealed indexes. -/
def fixed : List (ℕ × TreeShape × FlashProve.Compiler.Bytes) → M Roots
  | [] => pure []
  | t :: l => do let r ← literal t.2.2; pure ((t.1, t.2.1, r) :: (← fixed l))

/-- Marks m's code with the name, and puts the name before its errors. -/
def named {α : Type} (name : String) (m : M α) : M α := mark name >>= fun _ => tryCatch m fun e => throw s!"{name}: {e}"

namespace Steps
variable (works : Array ℕ) (tree : ℕ → LeafRule × Bool) (proof : Reg) (wanted : Option (Std.HashSet ℕ))

/-- The instruction Op.Step.next, behind the transcript t. -/
def next (code : ℕ) (t : Reg) (args : List Reg := []) (words : List ℕ := []) : M Reg := emit .step code (t :: proof :: args) words
/-- The words for Op.Step.rule. -/
def ruleWords : LeafRule → ℕ × ℕ | .whole => (0, 0) | .parts n => (1, n) | .salted n padded => (2 + padded.toNat, n)
def query (shape : TreeShape) (root places : Reg) (count size : ℕ) (t : Reg) : M Reg :=
  next proof 6 t [root, places] [shape.leaves, shape.leafLength, (ruleWords shape.rule).1, (ruleWords shape.rule).2, shape.fours.toNat, count, size]

/-- The register with the first count places, all under n, that this leaf picks. -/
def picked (k : Known) (id count n : ℕ) : M Reg := match k.leaves[id]? with
  | some (.places count' n' r) => do need (count ≤ count' ∧ n' ≤ n) "the places don't fit"; pure r
  | _ => throw s!"leaf {id} isn't made of drawn places"

def checks (k : Known) : List KL.Claim → (number : ℕ) → (t : Reg) → M Reg
  | [], _, t => pure t
  | c :: cs, number, t => do
    let r ← named s!"check {number}" (residual k c)
    checks k cs (number + 1) (← next proof 7 t [r.1] [r.2])

def ghost (k : Known) : KL.Ghost → M Leaf
  | .digits params body shift width count signed => exactDigits k params body shift width count signed
  | .sum params body => define .E k params body
  | .residue q params body => residue k q params body
  | .bits a shape => do anyBits (← found k.leaves[a]? s!"leaf {a} is unknown") shape
  | .sumG params body => define .G k params body
  | .exp params body => exps k params body
  | _ => throw "inverses modulo a late prime aren't supported"

/-- One instruction takes many turns. These are still to be read, as the words of Op.Coin.heard, from byte first on and from entry place of the table on. -/
structure Run where
  (todo : List (ℕ × ℕ × ℕ) := []) (table size first place : ℕ := 0)
def spelled (todo : List (ℕ × ℕ × ℕ)) : List ℕ := todo.flatMap fun q => [q.1, q.2.1, q.2.2]
def Run.behind (r : Run) (x entries : ℕ) : Run := { r with todo := r.todo.tail, first := r.first + Op.Step.size x, place := r.place + entries }

/-- A choice: the next turns, up to a sum-check's end. -/
def ahead : KL.Ops → (j room : ℕ) → List (ℕ × ℕ × ℕ)
  | _, _, 0 => []
  | .send id shape rest, j, room + 1 => let n := KL.volume shape
    (2 * (KL.width id * n), if KL.width id = 16 ∧ n ≤ 64 then n else 0, 0) :: ahead rest j room
  | .draw _ counts made rest, j, room + 1 =>
    let lates := made.foldl (fun m q => match q.2.2 with | .late n => max m ((counts.take q.2.1).sum + n) | _ => m) 0
    (2 * works.getD j 0 + 1, if counts.sum ≤ 8 then counts.sum else 1, if lates ≤ 1024 then lates else 0) :: ahead rest (j + 1) (if counts.sum ≤ 1 then room else 0)
  | .define _ _ _ rest, j, room + 1 | .ghost _ _ rest, j, room + 1 => ahead rest j (room + 1)
  | _, _, _ => []

def opened (ops : KL.Ops) (j : ℕ) (t : Reg) (run : Run) : M (Reg × Run) := if run.todo ≠ [] then pure (t, run) else do
  let todo := ahead works ops j 256
  let u ← next proof 2 t [] (todo.map (·.1))
  pure (u, { todo, table := ← emit .coin 12 [u] (spelled todo), size := (todo.map fun q => q.2.1 + q.2.2).sum })
/-- The run that has the turn x next, with its transcript, the turn's bytes and its words. -/
def begun (ops : KL.Ops) (j x : ℕ) (t : Reg) (run : Run) : M (Reg × Run × Reg × ℕ × ℕ) := do
  let (t, run) ← opened works proof ops j t run
  let q := run.todo.headD default
  need (run.todo = (x, q.2) :: run.todo.tail) "another turn"
  pure (t, run, ← emit .view 7 [t] [Op.Step.size x, run.first], q.2)

/-- i counts the commitments and j the draws. -/
def all : KL.Ops → Known → Roots → (t : Reg) → Run → (i j : ℕ) → M (Known × Reg)
  | .check claims, k, _, t, run, _, _ => do need (run.todo = []) "turns are left"; pure (k, ← checks proof k claims 0 t)
  | .draw now counts made rest, k, roots, t, run, i, j => do
    let x := 2 * works.getD j 0 + 1
    let (t, run, seed, n, m) ← begun works proof (.draw now counts made rest) j x t run
    all rest (← named s!"draw {now}" (draw k seed now counts made ⟨run.table, run.size, run.place, n, m⟩)) roots t (run.behind x (n + m)) i (j + 1)
  | .send id shape rest, k, roots, t, run, i, j => do
    let x := 2 * (KL.width id * KL.volume shape)
    let (t, run, b, n, _) ← named s!"send {id}" (begun works proof (.send id shape rest) j x t run)
    let leaf := if KL.width id = 16 ∧ n = KL.volume shape then .part shape run.table run.size run.place else .raw (KL.width id) shape b
    all rest (k.set id leaf) roots t (run.behind x n) i j
  | .commit id n rows rest, k, roots, t, run, i, j => do
    need (run.todo = []) "turns are left"
    let t ← named s!"commit {id}" (next proof 5 t)
    all rest k ((id, ⟨n, KL.width id * rows, (tree i).1, (tree i).2⟩, t) :: roots) t run (i + 1) j
  | .query id f picks s n r rest, k, roots, t, run, i, j => do
    need (run.todo = []) "turns are left"
    let root ← named s!"query {id}" (found (roots.lookup f) s!"tree {f} is unknown")
    let places ← named s!"query {id}" (picked k picks (s + 1) (n + 1))
    let t ← query proof root.1 root.2 places (s + 1) (KL.width f * (r + 1)) t
    all rest (k.set id (.raw (KL.width f) [s, r] t)) roots t run i j
  | .define id params body rest, k, roots, t, run, i, j => do all rest (← k.renew id (wanted.all (·.contains id)) (named s!"define {id}" (defineBeside k params body))) roots t run i j
  | .ghost id g rest, k, roots, t, run, i, j => do all rest (← k.renew id (wanted.all (·.contains id)) (named s!"{if g matches .sum .. then "sum" else "ghost"} {id}" (ghost k g))) roots t run i j
  | .routine id _ _, _, _, _, _, _, _ => throw s!"routine {id}: a held file's routines aren't supported"
  | .reject, _, _, _, _, _, _ => throw "the schedule refuses every proof"
end Steps

/-- The rounds begin in the bytes of proof at the first number of pos, with the transcript's state in the bytes of state.
It gives what is known at the end, and a register that holds the last transcript if the verifier accepts.
If wanted is given, it computes only those leaves. -/
def rounds (works : Array ℕ) (tree : ℕ → LeafRule × Bool) (ops : KL.Ops) (k : Known) (roots : Roots) (proof state pos : Reg)
    (wanted : Option (Std.HashSet ℕ) := none) : M (Known × Reg) := do
  let r ← Steps.all works tree proof wanted ops k roots (← emit .step 0 [state, pos] []) {} 0 0
  pure (r.1, ← emit .step 1 [r.2] [])
end FV.Low
