-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums of KL's terms, as solved jobs that are laid or left unlaid. -/
import FV.Lower.Look
import FV.Lower.Exp
namespace FV.Low
open KL (Var)

namespace Terms

/-! ## Names -/

/-- Variable i of vs gets the name n + i. So no later choice depends on KL's names. -/
def named (n : ℕ) (vs : List Var) (v : Var) : Var := ⟨v.top, n + vs.idxOf v⟩
def renameLin (φ : Var → Var) (a : Lin) : Lin := .of a.c (a.ms.map fun m => (m.1, φ m.2))
def renameFac (φ : Var → Var) (f : Fac) : Fac := ⟨f.kind, f.args.map (renameLin φ)⟩
def renumber (n : ℕ) (j : Job) : Job := let φ := named n j.vars; ⟨j.coef, j.vars.map φ, j.out.map (renameLin φ), j.fs.map (renameFac φ)⟩

/-! ## The factors eq of one argument, as few as can be without a repeated bit -/

abbrev Eqs := List (List (ℕ × Reg × ℕ) × List Lin)
def addEq (bits : List (ℕ × Reg × ℕ)) (args : List Lin) : Eqs → Eqs
  | [] => [(bits, args)]
  | g :: l => if g.2 = args ∧ bits.all fun b => g.1.all (·.1 ≠ b.1) then (bits ++ g.1, args) :: l else g :: addEq bits args l
def mergeEqs : List Fac → Eqs → List Fac
  | [], gs => gs.map fun g => ⟨.eq (g.1.mergeSort (·.1 ≤ ·.1)), g.2⟩
  | f :: fs, gs => match f.kind with
    | .eq bits => mergeEqs fs (addEq bits f.args gs)
    | _ => f :: mergeEqs fs gs

/-! ## Unlaid leaves, written out -/

/-- Factors that are yet to be written out: their arguments, and their jobs. -/
abbrev Pending := List (List Lin × List Job)
/-- The job j times the job k at args. -/
def join (j : Job) (args : List Lin) (k : Job) : Job := ⟨j.coef * k.coef, j.vars ++ k.vars, j.out, j.fs ++ (k.fs ++ List.zipWith Fac.tie args k.out)⟩
def meets : List Lin → List Lin → Bool
  | [], [] => true
  | a :: l, b :: m => b.lo ≤ a.hi && a.lo ≤ b.hi && meets l m
  | _, _ => false
/-- The same value where the ties hold. -/
def narrowed (a : Lin) : List Fac → Lin
  | [] => a
  | ⟨.within 1, [x]⟩ :: fs => let b := a.add x (-1); narrowed (if b.hi - b.lo < a.hi - a.lo then b else a) fs
  | _ :: fs => narrowed a fs
def writeOut : Pending → Job → List Job
  | [], j => [j]
  | p :: rest, j => let n := Job.fresh { j with out := j.out ++ (p :: rest).flatMap Prod.fst }; let near := p.1.map (narrowed · j.fs)
    p.2.flatMap fun k => if meets near k.out ∧ meets p.1 k.out then writeOut rest (join j p.1 (renumber n k)) else []

/-! ## Terms -/

def lookAll (R : Base) (k : Known) : List KL.Factor → M (List Fac × Pending)
  | [] => pure ([], [])
  | f :: fs => do
    let first ← look R k f
    let rest ← lookAll R k fs
    pure <| match first with
      | .factors gs => (gs ++ rest.1, rest.2)
      | .jobs js => (rest.1, (f.2.map .ofAff, js) :: rest.2)

/-- The term has more factors. -/
def expand (R : Base) (k : Known) (params : List Var) (more : List Fac) (t : KL.Term) : M (List Job) := do
  need (∀ v ∈ params, v ∉ t.bound) "a term sums over a parameter"
  let q ← lookAll R k t.fs
  let j : Job := ⟨t.coef, (params ++ t.bound).filter (·.top ≠ 0), params.map (Lin.var ·), more ++ mergeEqs q.1 []⟩
  pure (writeOut (q.2.map fun p => (p.1.map (renameLin (named 0 j.vars)), p.2)) (renumber 0 j))

def flatLin : List ℕ → List Lin → Lin
  | _ :: ns, a :: l => (flatLin ns l).add a (KL.volume ns)
  | _, _ => ⟨0, []⟩
def fits : List Lin → List ℕ → Bool
  | [], [] => true
  | a :: l, n :: ns => 0 ≤ a.lo && a.hi ≤ n && fits l ns
  | _, _ => false
def layShaped (R : Base) (shape : List ℕ) (js : List Job) : M Reg := do
  need (js.all (fits ·.out shape)) "a job's index leaves the shape"
  lay R (KL.volume shape) (js.map fun j => { j with out := [flatLin shape j.out] })

/-- Only a choice: the summed variables that are joined to a leaf of many jobs. -/
def lump (R : Base) (k : Known) (t : KL.Term) : List Var :=
  let many (f : KL.Factor) : Bool := match f.1 with
    | .leaf i => k.leaves[i / 8]?.any fun | .picks .. => true | .unlaid _ _ js => 8 ≤ js.length | _ => false
    | _ => false
  let grown (vs : List Var) := (KL.varsOf (t.fs.filter fun f => (KL.varsOf [f]).any (· ∈ vs))).filter (· ∈ t.bound)
  if R matches .late _ then t.bound.filter (· ∈ grown^[4] ((KL.varsOf (t.fs.find? many).toList).filter (· ∈ t.bound))) else []
/-- The sum over these is laid first, if it is short and the term has more, so that the jobs don't multiply. -/
def lumped (R : Base) (k : Known) (params : List Var) (t : KL.Term) : M (List Job) :=
  let gone := lump R k t; let reads (f : KL.Factor) := (KL.varsOf [f]).any (· ∈ gone)
  let part : KL.Term := ⟨1, t.bound.filter (· ∈ gone), t.fs.filter reads⟩; let kept := part.free.dedup; let off := t.fs.filter (!reads ·)
  if gone ≠ [] ∧ vol kept ≤ 16384 ∧ (KL.varsOf off).any (· ∉ kept) then do
    let r ← expand R k kept [] part >>= layShaped R (KL.tops kept)
    expand R k params [.table r (.radix kept)] ⟨t.coef, t.bound.filter (· ∉ gone), off⟩
  else expand R k params [] t

/-- Jobs whose total is the sum of the terms, at each value of the parameters. -/
def expanded (R : Base) (k : Known) (params : List Var) (body : List KL.Term) : M (List Job) := do
  need params.Nodup "a parameter is repeated"
  List.flatten <$> body.mapM (lumped R k params)

/-! ## Laid or unlaid -/

/-- It is cheap to write the job out wherever its leaf, of n entries, is read: it sums nothing, or its tables are much smaller than the leaf.
Links define sums of powers of the points at drawn places, with up to 2 ^ 28 entries. -/
def light (n : ℕ) (j : Job) : Bool :=
  j.fs.all (fun f => (f.kind matches .table .. | .eq _ | .basis .. | .power .. | .bit _) || 2 ^ 14 ≤ n && (f.kind matches .place .. | .pointPower | .productBit _)) &&
    (j.vars.all (fun v => j.out.any (v ∈ ·.vars)) || j.fs.all fun f => !(f.kind matches .table .. | .bit _) || 8 * vol f.vars < n)
/-- Only a choice. -/
def staysUnlaid (R : Base) (n : ℕ) (js : List Job) : Bool :=
  (R matches .late _) && js.length = 1 && 8 ≤ n && js.all (fun j => 2048 ≤ n && j.fs.all (fun f => !Bits.isTable f || vol f.vars < 2 ^ 17) || light n j && 1 < j.fs.countP (!·.vars.isEmpty) + j.fs.countP (·.kind matches .eq _)) ||
  (if R = .E ∧ js.length = 1 then 256 else if R matches .late _ then 512 else 1024) ≤ n && match R with
  | .late _ => 60 * js.length ≤ n && js.all fun j => j.fs.any (·.kind matches .within _) || 2 ^ 18 ≤ n || light n j
  | .G => 2 ^ 16 ≤ n && (js.length == 1 || 2 ^ 20 ≤ n) && js.all fun j => j.fs.any Bits.isTable && light n j
  | _ => (js.length < 300 || 4096 * js.length ≤ n) && js.all fun j => light n j || j.fs.any Fac.isTensor
/-- Likewise: a few single entries, or a short table with gaps. -/
def slight (R : Base) (n : ℕ) (js : List Job) : Bool := (R matches .late _) &&
  if n < 4 then js.all fun j => j.vars.isEmpty ∧ j.fs.length ≤ 1 else js.length < 12 ∧ js.all (light n) ∧ js.any fun j => j.vars.isEmpty ∧ j.fs.isEmpty ∧ j.coef = 1
/-- One job for these, whose index is one number. It reads a table of the stretch that they fill. -/
def stretch (R : Base) (js : List Job) : M Job := do
  let out (j : Job) := j.out.headD default
  let first := js.foldl (fun m j => min m (out j).lo) (out (js.headD default)).lo / 4096 * 4096
  let v : Var := ⟨(js.foldl (fun m j => max m ((out j).hi - first).toNat) 0) / 4096 * 4096 + 4095, 0⟩
  need (∀ j ∈ js, j.out = [out j] ∧ first ≤ (out j).lo ∧ (out j).hi ≤ first + v.top) "a job leaves its stretch"
  let r ← lay R (v.top + 1) (js.map fun j => { j with out := [(out j).add ⟨first, []⟩ (-1)] })
  pure ⟨1, [v], [⟨first, [(1, v)]⟩], [.table r ⟨0, [(1, v)]⟩]⟩
/-- A long vector of many small parts is laid in stretches, and the zeros at its end aren't laid. -/
def stretches (R : Base) (params : List Var) (js : List Job) : M (List Job) :=
  let part (j : Job) := (j.out.headD default).lo / 65536
  if params.length = 1 ∧ 16384 ≤ js.length then (js.splitBy (part · = part ·)).mapM (stretch R) else pure js
/-- Runs of ones that fill a vector are one job. -/
def filled (params : List Var) (js : List Job) : M (List Job) := match params with
  | [v] => if 8 ≤ js.length ∧ js.all (·.fs.isEmpty) then do
      let whole : Job := ⟨1, [v], [⟨0, [(1, v)]⟩], []⟩
      let ks ← cutAt v (js.map fun j => (j.out.headD default).lo.toNat).mergeSort whole
      pure (if List.Forall₂ (fun j k => Polys.same (renumber 0 j) (renumber 0 k)) (js.mergeSort fun j k => (j.out.headD default).lo ≤ (k.out.headD default).lo) ks then [whole] else js)
    else pure js
  | _ => pure js
/-- A tie that solves into many jobs is put off: its digits may fuse once the index is one number, or is summed over. -/
def jobsOf (R : Base) (k : Known) (params : List Var) (body : List KL.Term) : M (List Job) := do
  let unsolved ← expanded R k params body
  let js ← (untied R).all unsolved >>= filled params >>= gathered R
  if (R matches .late _) ∧ vol params < 4 then (passes R js.length).all js >>= gathered R else
  stretches R params (if vol params < 64 || js.length ≤ 4 * unsolved.length || staysUnlaid R (vol params) js then js else unsolved)
/-- The job in G, times T to the total of js at its index. -/
def raised (js : List Job) (j : Job) : M Job := do
  let vs := j.out.flatMap Lin.vars
  need vs.Nodup "raised: a variable is repeated"
  let r ← lay .L (vol vs) (writeOut [(j.out, js)] ⟨1, vs, [.radix vs], []⟩) >>= (exponentiated · (vol vs))
  pure { j with fs := .table r (.radix vs) :: j.fs }
def laid : Base → List ℕ → Reg → Leaf | .F => .table | .E => .binary | .late q => .residues q | .G | .L => .third
end Terms

/-- Ops.define for F, Ghost.sum for E, and Ghost.sumG for G. -/
def define (R : Base) (k : Known) (params : List Var) (body : List KL.Term) : M Leaf := do
  let js ← Terms.jobsOf R k params body
  if Terms.staysUnlaid R (vol params) js || Terms.slight R (vol params) js then pure (.unlaid R (KL.tops params) js) else Terms.laid R (KL.tops params) <$> Terms.layShaped R (KL.tops params) js

/-- Ghost.residue -/
def residue (k : Known) (q : ℕ) (params : List Var) (body : List KL.Term) : M Leaf := do
  let (shape, r) ← dense (← View.leafOf k q)
  need (shape = [0]) s!"a modulus of shape {shape}"
  define (.late (← emit .late 8 [r] [])) k params body

/-- Ghost.exp. A long table comes in pieces. -/
def exps (k : Known) (params : List Var) (body : List KL.Term) : M Leaf := do
  let js ← Terms.jobsOf .L k params body
  if vol params < 2 ^ 21 then .third (KL.tops params) <$> (Terms.layShaped .L (KL.tops params) js >>= (exponentiated · (vol params))) else
    let rows : Pass := fun j => let v := j.vars.headD ⟨0, 0⟩; cutAt v (List.range' 16 (v.top / 16) 16) j
    .unlaid .G (KL.tops params) <$> (Terms.expanded .G k params [⟨1, [], []⟩] >>= rows.all >>= List.mapM (Terms.raised js))

/-- A register and its size. The claim holds just if all its entries are 0. -/
def residual (k : Known) (c : KL.Claim) : M (Reg × ℕ) := do
  let free := (c.terms.flatMap KL.Term.free).dedup
  let js ← Terms.jobsOf .F k free c.terms
  (·, vol free) <$> Terms.layShaped .F (KL.tops free) js
end FV.Low
