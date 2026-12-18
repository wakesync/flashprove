-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Jobs: what the lowering rewrites. A job adds coef * (the product of its factors) at the index out, for all values of its variables. -/
import FV.Lower.Monad
namespace FV.Low
open KL (Var Env)

/-- An instruction that each ring has: this code modulo p, the next in E, and a code of the group late or far. -/
abbrev emitIn (R : Base) (group : OpGroup) (code late : ℕ) (args : List Reg) (words : List ℕ) : M Reg :=
  emit (match R with | .late _ => .late | .G | .L => .far | _ => group)
    (match R with | .F => code | .E => code + 1 | .late _ | .G => late | .L => 16 + late)
    (match R with | .late q => q :: args | _ => args) words

/-! ## Affine forms with integer coefficients -/

/-- The operations keep ms sorted by name, without repeats or zeros, but no proof relies on that. -/
structure Lin where
  c : ℤ
  ms : List (ℤ × Var) := []
deriving DecidableEq, Repr, Inhabited
namespace Lin
def val (a : Lin) (e : Env) : ℤ := a.c + (a.ms.map fun m => m.1 * (e m.2 : ℤ)).sum
def vars (a : Lin) : List Var := a.ms.map (·.2)
def put (m : ℤ) (v : Var) : List (ℤ × Var) → List (ℤ × Var)
  | [] => [(m, v)]
  | x :: l => if x.2 = v then (if m + x.1 = 0 then l else (m + x.1, v) :: l) else if v.name < x.2.name then (m, v) :: x :: l else x :: put m v l
/-- Leaves out the variables that have one value. -/
def of (c : ℤ) (ms : List (ℤ × Var)) : Lin := ⟨c, ms.foldr (fun m l => if m.1 = 0 ∨ m.2.top = 0 then l else put m.1 m.2 l) []⟩
def var (v : Var) (m : ℤ := 1) (c : ℤ := 0) : Lin := of c [(m, v)]
def ofAff (a : KL.Aff) : Lin := of a.c (a.ms.map fun m => (m.1, m.2))
/-- The number of an index in mixed radix, the last variable lowest. -/
def radix (vs : List Var) : Lin := ofAff (KL.radix vs)
/-- a + k b -/
def add (a b : Lin) (k : ℤ := 1) : Lin := ⟨a.c + k * b.c, if k = 0 then a.ms else b.ms.foldr (fun m l => put (k * m.1) m.2 l) a.ms⟩
def weight (a : Lin) (v : Var) : ℤ := ((a.ms.filter (·.2 = v)).map (·.1)).sum
def without (a : Lin) (v : Var) : Lin := ⟨a.c, a.ms.filter (·.2 ≠ v)⟩
def subst (a : Lin) (v : Var) (b : Lin) : Lin := let m := a.weight v; if m = 0 then a else (a.without v).add b m
def lo (a : Lin) : ℤ := a.c + (a.ms.map fun m => min m.1 0 * (m.2.top : ℤ)).sum
def hi (a : Lin) : ℤ := a.c + (a.ms.map fun m => max m.1 0 * (m.2.top : ℤ)).sum
end Lin

/-! ## Factors -/

/-- A matrix modulo p that is too large to be laid, with the code that multiplies a vector by it. entry is never run. -/
structure Implicit where
  (rows columns : ℕ)
  entry : Values → ℕ → ℕ → Z
  /-- The rows from lo to hi. -/
  times (lo hi : ℕ) : Reg → M Reg
  times_ok : ∀ ν lo hi w, (times lo hi w).Post ν fun r => ∀ i, lo ≤ i → i ≤ hi → (ν r).f i = ∑ t ∈ Finset.range columns, entry ν i t * (ν w).f t

/-- Likewise with three indices. A vector in the last index gives a matrix. -/
structure Tensor where
  depth : ℕ
  entry : Values → ℕ → ℕ → ℕ → Z
  times : Reg → M Implicit
  times_ok : ∀ ν w, (times w).Post ν fun m => ∀ x y, m.entry ν x y = ∑ t ∈ Finset.range depth, entry ν x y t * (ν w).f t

/-- Kind.val has the meanings. The fields named count and own only guide choices. -/
inductive Kind
  | within (n : ℕ)
  /-- own: the pass Tables made it. -/
  | table (r : Reg) (own : Bool := false)
  | gather (r bytes : Reg) (step size : ℕ)
  /-- For each bit that is read: its number, and the register and place of its coin. -/
  | eq (bits : List (ℕ × Reg × ℕ))
  | power (r : Reg) (count : ℕ)
  | basis (r : Reg) (count first width : ℕ)
  | pointPower | pointBasis
  | place (r : Reg) (count n : ℕ)
  | wire (r : Reg) (n : ℕ)
  | bit (bytes : Reg)
  | byte (bytes : Reg) (size : ℕ)
  /-- A bit of a product of tables in G, and the product's image in E. -/
  | productBit (tables : List Reg) | image (map : Reg) (tables : List Reg)
  | matrix (m : Implicit)
  | tensor (m : Tensor)
deriving Inhabited
structure Fac where
  kind : Kind
  args : List Lin
deriving Inhabited

/-- KL.Bin.level, in any ring. -/
def level {K : Type} [CommRing K] (v : K) : ℕ → K | 0 => v | l + 1 => level v l ^ 2 + level v l
/-- KL.Bin.basis is the case first = 0, width = 32. -/
def basis {K : Type} [CommRing K] (first width x : ℕ) (v : K) : K := ∏ l ∈ Finset.range width, if x.testBit l then level v (first + l) else 1

noncomputable def productG (ν : Values) (tables : List Reg) (args : List ℤ) : KL.Gf := (tables.zipWith (fun r a => (ν r).tab .G a.toNat) args).prod

/-- x and y are the first two arguments. Only within tells a negative one from 0. -/
noncomputable def Kind.val (R : Base) (ν : Values) (kind : Kind) (args : List ℤ) : (R.on ν).K :=
  let x := (args.getD 0 0).toNat; let y := (args.getD 1 0).toNat
  match kind with
  | .within n => if 0 ≤ args.getD 0 0 ∧ args.getD 0 0 < n then 1 else 0
  | .table r _ => (ν r).tab (R.on ν) x
  | .gather r bytes step size => (ν r).tab (R.on ν) (x + step * ((ν bytes).byte y % size))
  | .eq bits => (bits.map fun b => let c := (ν b.2.1).tab (R.on ν) b.2.2; if x.testBit b.1 then c else 1 - c).prod
  | .power r _ => (ν r).tab (R.on ν) y ^ x
  | .basis r _ first width => Low.basis first width x ((ν r).tab (R.on ν) y)
  | .pointPower => (R.on ν).point y ^ x
  | .pointBasis => Low.basis 0 32 x ((R.on ν).point y)
  | .place r _ n | .wire r n => if y = (ν r).nat x % n then 1 else 0
  | .bit bytes => ((ν bytes).bit x : ℕ)
  | .byte bytes size => if y = (ν bytes).byte x % size then 1 else 0
  | .productBit rs => if (productG ν rs args.tail).bit x then 1 else 0
  | .image map rs => match R with | .E => Op.Far.image (ν map) (productG ν rs args) | _ => 0
  | .matrix m => match R with | .F => m.entry ν x y | _ => 0
  | .tensor m => match R with | .F => m.entry ν x y (args.getD 2 0).toNat | _ => 0
noncomputable def Fac.val (R : Base) (ν : Values) (f : Fac) (e : Env) : (R.on ν).K := f.kind.val R ν (f.args.map (·.val e))
noncomputable def product (R : Base) (ν : Values) (fs : List Fac) (e : Env) : (R.on ν).K := (fs.map (·.val R ν e)).prod
def Fac.vars (f : Fac) : List Var := f.args.flatMap Lin.vars
def Fac.table (r : Reg) (x : Lin) : Fac := ⟨.table r, [x]⟩
def Fac.within (n : ℕ) (x : Lin) : Fac := ⟨.within n, [x]⟩
def Fac.tie (x y : Lin) : Fac := .within 1 (x.add y (-1))

/-! ## Jobs -/

/-- A variable that isn't among vars has the value 0. Nothing is assumed of a job: a rule tests what it needs. -/
structure Job where
  coef : ℤ
  vars : List Var
  out : List Lin
  fs : List Fac
deriving Inhabited
noncomputable def Job.val (R : Base) (ν : Values) (j : Job) (l : List ℤ) : (R.on ν).K :=
  j.coef * KL.sumOver j.vars (fun e => if j.out.map (·.val e) = l then product R ν j.fs e else 0) fun _ => 0
noncomputable def total (R : Base) (ν : Values) (js : List Job) (l : List ℤ) : (R.on ν).K := (js.map (·.val R ν l)).sum
/-- The number of values of these variables together. -/
def vol (vs : List Var) : ℕ := KL.volume (KL.tops vs)
/-- No variable of the job has this name or a later one. -/
def Job.fresh (j : Job) : ℕ := (j.vars ++ j.out.flatMap Lin.vars ++ j.fs.flatMap Fac.vars).foldl (fun n v => max n (v.name + 1)) 0

/-- The job with the factors new ++ off, where new stands for the product of its other factors, summed over gone. -/
def Job.summed (j : Job) (gone : List Var) (new off : List Fac) : M Job := do
  need (j.vars.Nodup ∧ gone.Nodup ∧ ∀ v ∈ gone, v ∈ j.vars ∧ (∀ a ∈ j.out, v ∉ a.vars) ∧ ∀ f ∈ off, v ∉ f.vars) "summed: a variable isn't private"
  pure { j with vars := j.vars.filter (· ∉ gone), fs := new ++ off }

/-- The register's first entries are the total of the jobs, whose index is one number. -/
def Lays (R : Base) (ν : Values) (size : ℕ) (js : List Job) (r : Reg) : Prop := ∀ i < size, (ν r).tab (R.on ν) i = total R ν js [(i : ℤ)]

/-- A pass replaces a job by jobs of the same total. -/
abbrev Pass := Job → M (List Job)
def Pass.Sound (R : Base) (ν : Values) (p : Pass) : Prop := ∀ j, (p j).Post ν fun js => total R ν js = j.val R ν
def Pass.all (p : Pass) (js : List Job) : M (List Job) := List.flatten <$> js.mapM p
def Pass.andThen (p q : Pass) : Pass := fun j => p j >>= q.all

/-! ## For messages -/

instance : ToString Var := ⟨fun v => s!"v{v.name}:{v.top + 1}"⟩
instance : ToString Lin := ⟨fun a => a.ms.foldl (fun s m => s!"{s} + {m.1} {m.2}") (toString a.c)⟩
instance : ToString Kind := ⟨fun
  | .within n => s!"within {n}" | .table r _ => s!"r{r}" | .gather r b step size => s!"gather r{r} r{b} {step} {size}" | .eq bits => s!"eq {bits.map (·.1)}"
  | .power r n => s!"power r{r} {n}" | .basis r n a w => s!"basis r{r} {n} {a} {w}" | .pointPower => "pointPower" | .pointBasis => "pointBasis"
  | .place r t n => s!"place r{r} {t} {n}" | .wire r n => s!"wire r{r} {n}"
  | .productBit rs => s!"productBit {rs}" | .image map rs => s!"image r{map} {rs}"
  | .bit b => s!"bit r{b}" | .byte b size => s!"byte r{b} {size}" | .matrix m => s!"matrix {m.rows} {m.columns}" | .tensor m => s!"tensor {m.depth}"⟩
instance : ToString Fac := ⟨fun f => s!"{f.kind} {f.args}"⟩
instance : ToString Job := ⟨fun j => s!"{j.out} += {j.coef} sum {j.vars} {j.fs}"⟩
end FV.Low
