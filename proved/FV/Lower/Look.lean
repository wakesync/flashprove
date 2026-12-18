-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A factor of KL's as factors of a job, by the leaf that it reads and the view in which it reads it.
   KL's schedules read every leaf inside its shape, so any other reading just fails. -/
import FV.Lower.Draws
import FV.Lower.Lay
import FV.Lower.Lot
import FV.Lower.Picks
namespace FV.Low
open KL (Var Aff volume)

/-- Factors at the same variables, or jobs whose index stands for the arguments. -/
inductive Look | factors (fs : List Fac) | jobs (js : List Job)
deriving Inhabited

namespace View
/-- KL.flat, on affine forms. -/
def flat : List ℕ → List Lin → Lin
  | _ :: ns, a :: l => (flat ns l).add a (volume ns)
  | _, _ => ⟨0, []⟩
def fits (shape : List ℕ) (args : List Aff) : M Unit := need (KL.inShape args shape) s!"a leaf of shape {shape} is read up to {args.map Aff.most}"
/-- The place of the arguments in a table of this shape. -/
def index (shape : List ℕ) (args : List Aff) : M Lin := do fits shape args; pure (flat shape (args.map .ofAff))
def one (kind : Kind) (args : List Lin) : M Look := pure (.factors [⟨kind, args⟩])

/-- Solved jobs, whose indices lie in the shape, as a table. -/
def laid (R : Base) (shape : List ℕ) (js : List Job) : M Reg := do
  need (∀ j ∈ js, List.Forall₂ (fun (a : Lin) (n : ℕ) => 0 ≤ a.lo ∧ a.hi ≤ n) j.out shape) s!"a job's index leaves the shape {shape}"
  lay R (volume shape) (js.map fun j => { j with out := [flat shape j.out] })
end View

/-- The shape and the register of the leaf as a table modulo p. -/
def dense : Leaf → M (List ℕ × Reg)
  | .table shape r | .marks shape r => pure (shape, r)
  | .part shape r _ first => do pure (shape, ← emit .sum 2 [r] [volume shape, 1, 4, 0, first, volume shape, 1, 1])
  | .raw width shape b => do
    need (width = 8 ∨ width = 16) s!"numbers of {width} bytes"
    pure (shape, ← emit .view 0 [b] [volume shape, width])
  | .unlaid .F shape js => do pure (shape, ← View.laid .F shape js)
  | .ints shape a => do pure (shape, ← const .F ((List.range (volume shape)).map fun i => ((a.getD i 0 : ℤ) : Z).val))
  | .residues q shape r => do pure (shape, ← emit .late 6 [q, r] [volume shape, 0])
  | .unlaid (.late q) shape js => do
    let scales ← emit .late 12 [q] []
    pure (shape, ← emit .late 6 [q, ← View.laid (.late q) shape (js.map (Polys.times · 1 [(scales, 0)]))] [volume shape, 1])
  | .third shape r => do pure (shape ++ [1], ← emit .far 34 [r] [2 * volume shape])
  | .unlaid .G shape js => do pure (shape ++ [1], ← emit .far 34 [← View.laid .G shape js] [2 * volume shape])
  | _ => throw "this leaf isn't laid modulo p"

/-- The same words as elements of E, if the leaf is in G. -/
def binaryOf : Leaf → M Leaf
  | .third shape r => .binary shape <$> emit .far 33 [r] [volume shape]
  | .unlaid .G shape js => View.laid .G shape js >>= fun r => .binary shape <$> emit .far 33 [r] [volume shape]
  | leaf => pure leaf

/-- Ghost.bits -/
def bitsOf (leaf : Leaf) (shape : List ℕ) : M Leaf :=
  let ofTable (own : List ℕ) (r : Reg) : M Leaf := do
    need (shape = own ++ [1]) "bits of another shape"
    pure (.wordBits shape (← emit .view 4 [r] [volume own]))
  match leaf with
  | .binary own r => ofTable own r
  | .unlaid .E own js => View.laid .E own js >>= ofTable own
  | _ => throw "bits of a leaf that isn't in E"

/-- Ghost.bits of any leaf. Those of an unlaid leaf in G are never laid. -/
def anyBits (leaf : Leaf) (shape : List ℕ) : M Leaf := match leaf with
  | .unlaid .G own js => do need (shape = own ++ [1]) "bits of another shape"; .parities (63 :: shape) <$> js.mapM Switch.bitsJob
  | _ => binaryOf leaf >>= (bitsOf · shape)

namespace View
/-- A leaf of zeros and ones, in either field. -/
def flags : Leaf → List Aff → M Look
  | .bits shape b, args => do one (.bit b) [← index shape args]
  | .wordBits shape b, a :: args => do fits [63] [a]; one (.bit b) [(Lin.ofAff a).add (← index shape args) 64]
  | .lanes top b, [a, c] => do
    fits [127, top] [a, c]
    let columns ← emit .view 3 [b] [top + 1]
    one (.bit (← emit .view 4 [columns] [top + 1])) [(Lin.ofAff a).add (.ofAff c) 128]
  | .places count n r, [a, c] => do fits [count - 1, n - 1] [a, c]; one (.place r count n) [.ofAff a, .ofAff c]
  | .wires count n r, [a, c] => do fits [count - 1, n - 1] [a, c]; one (.wire r n) [.ofAff a, .ofAff c]
  | .hot rows size b, [a, c] => do fits [rows - 1, size - 1] [a, c]; one (.byte b size) [.ofAff a, .ofAff c]
  | .lot d b, [a, c] => do fits [d.rows - 1, d.places - 1] [a, c]; need (Lot.Sized d) "an empty lot"; pure (.jobs (Lot.jobs d b))
  | .picks last top places, [a, c] => do fits [last, top] [a, c]; .jobs <$> Picks.jobs last places
  | _, _ => throw "this leaf isn't read as zeros and ones"

/-- Head.leaf modulo p. -/
def leafF (args : List Aff) : Leaf → M Look
  | .boxed shape leaf => do fits shape args; leafF args leaf
  | .unlaid .F _ js => pure (.jobs js)
  | .part shape r _ first => do one (.table r) [(← index shape args).add ⟨first, []⟩]
  | .dom => do fits [2 ^ 35 - 1] args; one .pointPower (⟨1, []⟩ :: args.map .ofAff)
  | .matrix m => do fits [m.rows - 1, m.columns - 1] args; one (.matrix m) (args.map .ofAff)
  | leaf => if leaf matches .table .. | .residues .. | .unlaid .. | .marks .. | .raw .. | .ints .. | .third .. then do let (shape, r) ← dense leaf; one (.table r) [← index shape args] else flags leaf args

/-- Head.power modulo p. -/
def powerF (a : Aff) (args : List Aff) : Leaf → M Look
  | .boxed shape leaf => do fits shape args; powerF a args leaf
  | .dom => do fits [2 ^ 35 - 1] args; one .pointPower (.ofAff a :: args.map .ofAff)
  | leaf => do let (shape, r) ← dense leaf; one (.power r (volume shape)) [.ofAff a, ← index shape args]

/-- The shape and the register of view 1, 2 or 3 of the leaf, as a table in E. -/
def denseE : (view : ℕ) → Leaf → M (List ℕ × Reg)
  | 1, .raw 8 shape b => do pure (shape, ← emit .view 1 [b] [volume shape])
  | 2, .raw 8 shape b => do
    need (shape = shape.dropLast ++ [1]) "elements of other than two words"
    pure (shape.dropLast, ← emit .view 2 [b] [volume shape.dropLast])
  | 2, .binary shape r => pure (shape, r)
  | 2, .unlaid .E shape js => do pure (shape, ← laid .E shape js)
  | 3, .lanes top b => do pure ([top], ← emit .view 3 [b] [top + 1])
  | view, _ => throw s!"view {view} of this leaf isn't laid in E"

def leafOf (k : Known) (id : ℕ) : M Leaf := found k.leaves[id]? s!"leaf {id} isn't known"
/-- Views 5 and 6: the generators x and y. -/
def generator (view : ℕ) : M Reg := const .E [if view = 5 then 2 else 2 ^ 64]

/-- Head.leaf in E. -/
def leafE (k : Known) (i : ℕ) (args : List Aff) : M Look := do
  let view := i % 8
  if view = 5 ∨ view = 6 then one (.table (← generator view)) [⟨0, []⟩]
  else if view = 7 then one .pointBasis (args.map .ofAff)
  else match view, ← leafOf k (i / 8), args with
    | 0, .parities shape js, _ => fits shape args; pure (.jobs js)
    | 0, leaf, _ => flags leaf args
    | 2, .unlaid .E _ js, _ => pure (.jobs js)
    | 4, leaf, a :: args =>
      let (shape, r) ← denseE 2 leaf
      one (.basis r (volume shape) 0 (min (a.most.log2 + 1) 32)) [.ofAff a, ← index shape args]
    | _, leaf, _ => let (shape, r) ← denseE view leaf; one (.table r) [← index shape args]

/-- Head.power in E. -/
def powerE (k : Known) (i : ℕ) (a : Aff) (args : List Aff) : M Look := do
  let view := i % 8
  if view = 5 ∨ view = 6 then one (.power (← generator view) 1) [.ofAff a, ⟨0, []⟩]
  else let (shape, r) ← denseE view (← leafOf k (i / 8)); one (.power r (volume shape)) [.ofAff a, ← index shape args]

def converted (q : Reg) (leaf : Leaf) : M (List ℕ × Reg) := do let (shape, r) ← dense leaf; pure (shape, ← limbs q r (volume shape) 1 1)
/-- The shape and the register of view 0 of the leaf, modulo the number in q. -/
def denseL (q : Reg) (leaf : Leaf) : M (List ℕ × Reg) := match leaf with
  | .residues own shape r => if own = q then pure (shape, r) else converted q leaf
  | _ => converted q leaf
/-- Views 5 and 6: two and a half. -/
def twoOrHalf (q : Reg) (view : ℕ) : M Reg := if view = 5 then const (.late q) [2] else emit .late 7 [q] []

/-- Row place of limbs, of a constant table. Its first and last rows of zeros are left out, in whole runs of so many. -/
def trimmed (q : Reg) (a : Array ℤ) (rows stride n run : ℕ) (place : Lin) : M (List Fac) := do
  let first := a.findIdx (· ≠ 0) / stride / run * run; let count := ((a.popWhile (· = 0)).size - 1) / stride / run * run + run - first
  need (n ≤ stride ∧ count < rows ∧ ∀ q ∈ a.zipIdx, q.1 = 0 ∨ stride * first ≤ q.2 ∧ q.2 < stride * (first + count)) "no zeros at the ends"
  let r ← const .F ((List.range (stride * count)).map fun i => ((a.getD (stride * first + i) 0 : ℤ) : Z).val)
  pure [.within count (place.add ⟨first, []⟩ (-1)), .table (← limbs q r count stride n) (place.add ⟨first, []⟩ (-1))]


/-- The same as denseL, from the place that comes last on. -/
def placedL (q : Reg) (leaf : Leaf) : M (List ℕ × Reg × ℕ) := match leaf with
  | .part shape r size first => do need (first + volume shape ≤ size) "a part leaves its table"; pure (shape, ← limbs q r size 1 1, first)
  | _ => (fun t => (t.1, t.2, 0)) <$> denseL q leaf
def tableL (q : Reg) (args : List Aff) (leaf : Leaf) : M Look := do let (shape, r, first) ← placedL q leaf; one (.table r) [(← index shape args).add ⟨first, []⟩]
/-- A long vector of zeros and a few ones, as a job for each. -/
def ones (shape : List ℕ) (a : Array ℤ) (args : List Aff) : M Look := do
  let all := (List.range a.size).filter (a.getD · 0 = 1)
  need (shape.length = 1 ∧ 16 * all.length ≤ a.size ∧ 512 ≤ a.size ∧ ∀ x ∈ a, x = 0 ∨ x = 1) "not a few ones"
  fits shape args
  pure (.jobs (all.map fun i : ℕ => ⟨1, [], [⟨i, []⟩], []⟩))
/-- The same as tableL, without a product for each entry. -/
def shrunk (q : Reg) (args : List Aff) (leaf : Leaf) : M Look := do
  let (shape, r) ← dense leaf
  let place ← index shape args
  pure (.factors [.table (← emit .late 11 [q, r] [volume shape]) place, .table (← emit .late 12 [q] []) ⟨1, []⟩])
/-- View 0 of a leaf. -/
def wholeL (q : Reg) (args : List Aff) (leaf : Leaf) : M Look := match leaf with
  | .unlaid (.late own) _ js => if own = q then pure (.jobs js) else shrunk q args leaf
  | .table shape _ | .marks shape _ => if 1024 ≤ volume shape then shrunk q args leaf else tableL q args leaf
  | .ints shape a => tryCatch (ones shape a args) fun _ => tryCatch (.factors <$> (index shape args >>= trimmed q a (volume shape) 1 1 (volume shape.tail))) fun _ => tableL q args leaf
  | _ => tryCatch (flags leaf args) fun _ => tableL q args leaf
/-- View 2 of a leaf, at args ++ [n, g]: a number of n limbs, over 2 ^ g. -/
def longL (q : Reg) (args : List Aff) (n g : ℕ) (leaf : Leaf) : M Look := do
  let (all, r) ← dense leaf
  let shape := all.dropLast; let top := all.getLastD 0
  need (all = shape ++ [top] ∧ n ≤ top + 1) s!"{n} limbs of a leaf of shape {all}"
  let place ← index shape args
  let plain := ([.table · place]) <$> limbs q r (volume shape) (top + 1) n
  let whole ← (match leaf with | .ints _ a => tryCatch (trimmed q a (volume shape) (top + 1) n (volume shape.tail) place) fun _ => plain | _ => plain : M (List Fac))
  let half ← twoOrHalf q 6
  pure (.factors (whole ++ if g = 0 then [] else [⟨.power half 1, [⟨g, []⟩, ⟨0, []⟩]⟩]))

/-- Head.leaf modulo a late prime. -/
def leafL (q : Reg) (k : Known) (i : ℕ) (args : List Aff) : M Look := do
  let view := i % 8
  if view = 5 ∨ view = 6 then one (.table (← twoOrHalf q view)) [⟨0, []⟩]
  else if view = 0 then leafOf k (i / 8) >>= wholeL q args
  else
    let n := (args.dropLast.getLastD (KL.num 0)).c; let g := (args.getLastD (KL.num 0)).c
    need (view = 2 ∧ args = args.dropLast.dropLast ++ [KL.num n, KL.num g]) s!"view {view} modulo a late prime"
    leafOf k (i / 8) >>= longL q args.dropLast.dropLast n g

/-- Head.power modulo a late prime. -/
def powerL (q : Reg) (k : Known) (i : ℕ) (a : Aff) (args : List Aff) : M Look := do
  let view := i % 8
  if view = 5 ∨ view = 6 then one (.power (← twoOrHalf q view) 1) [.ofAff a, ⟨0, []⟩]
  else
    need (view = 0) s!"a power of view {view} modulo a late prime"
    let (shape, r) ← denseL q (← leafOf k (i / 8))
    one (.power r (volume shape)) [.ofAff a, ← index shape args]

/-- This instruction of Op.Far on the leaf's numbers modulo p, one at a time or in pairs. -/
def singly (code : ℕ) (leaf : Leaf) : M (List ℕ × Reg) := do let q ← dense leaf; pure (q.1, ← emit .far code [q.2] [volume q.1])
def paired (code : ℕ) (leaf : Leaf) : M (List ℕ × Reg) := do
  let q ← dense leaf
  need (q.1 = q.1.dropLast ++ [1]) s!"pairs of a leaf of shape {q.1}"
  pure (q.1.dropLast, ← emit .far code [q.2] [volume q.1.dropLast])

/-- The shape and the register of a view of the leaf in G or, with logs, modulo l. -/
def denseFar : (logs : Bool) → (view : ℕ) → Leaf → M (List ℕ × Reg)
  | false, 2, .third shape r => pure (shape, r)
  | false, 2, .unlaid .G shape js => do pure (shape, ← laid .G shape js)
  | false, 2, leaf => paired 32 leaf
  | false, 0, leaf => singly 35 leaf
  | true, 0, leaf => singly 36 leaf
  | true, 1, leaf => paired 37 leaf
  | logs, view, _ => throw s!"view {view} of this leaf isn't laid {if logs then "modulo l" else "in G"}"

abbrev far (logs : Bool) : Base := bif logs then .L else .G
def tableFar (logs : Bool) (view : ℕ) (args : List Aff) (leaf : Leaf) : M Look := do let q ← denseFar logs view leaf; one (.table q.2) [← index q.1 args]

/-- Head.leaf there. View 5 is T or two, and view 7 modulo l is the index. -/
def leafFar (logs : Bool) (k : Known) (i : ℕ) (args : List Aff) : M Look :=
  if i % 8 = 5 then do one (.table (← const (far logs) [2])) [⟨0, []⟩]
  else if logs ∧ i % 8 = 7 then do let a := args.headD (KL.num 0); one (.table (← emit .far 46 [← const .L []] [a.most + 1])) [.ofAff a]
  else do match logs, i % 8, ← leafOf k (i / 8) with
    | _, 0, leaf => tryCatch (flags leaf args) fun _ => tableFar logs (i % 8) args leaf
    | false, 2, .unlaid .G _ js => pure (.jobs js)
    | _, _, leaf => tableFar logs (i % 8) args leaf

/-- Head.power there. -/
def powerFar (logs : Bool) (k : Known) (i : ℕ) (a : Aff) (args : List Aff) : M Look :=
  if i % 8 = 5 then do one (.power (← const (far logs) [2]) 1) [.ofAff a, ⟨0, []⟩]
  else do let q ← denseFar logs (i % 8) (← leafOf k (i / 8)); one (.power q.2 (volume q.1)) [.ofAff a, ← index q.1 args]

def coinFar (logs : Bool) (k : Known) (name : KL.Name) (top : ℕ) : M (Reg × ℕ) := do
  let q ← denseFar logs (name.2 % 8) (← leafOf k (name.2 / 8)); fits q.1 [KL.num top]; pure (q.2, 0)

/-- The register of a vector of coins, which are read up to top, and the place of the first. -/
def coin (k : Known) (name : KL.Name) (top : ℕ) : Base → M (Reg × ℕ)
  | .F => do let (r, first, count) ← coins k name; need (top < count) s!"coin {top} of {name}"; pure (r, first)
  | .E => do let (shape, r) ← denseE (name.2 % 8) (← leafOf k (name.2 / 8)); fits shape [KL.num top]; pure (r, 0)
  | .late q => do
    need (name.2 % 8 = 0) s!"the late coin {name}"
    let (shape, r) ← placedL q (← leafOf k (name.2 / 8)); fits shape [KL.num top]; pure r
  | .G => coinFar false k name top
  | .L => coinFar true k name top
end View

open View in
def look (R : Base) (k : Known) : KL.Factor → M Look
  | (.tie 0, [a, b]) => pure (.factors [.tie (.ofAff a) (.ofAff b)])
  | (.vec name, [a]) => do let (r, first) ← coin k name a.most R; one (.table r) [Lin.add ⟨first, []⟩ (.ofAff a)]
  | (.bit name b, [a]) => do one (.eq [(b, ← coin k name 0 R)]) [.ofAff a]
  | (.pow name n, _) =>
    if n ≤ 64 then do let (r, first) ← coin k name 0 R; pure (.factors (.replicate n (.table r ⟨first, []⟩)))
    else do
      need (R = .F ∧ n = HashCore.F128.p128 - 2) s!"a coin to the power {n}"
      let (r, place) ← inverseCoin k name
      one (.table r) [⟨place, []⟩]
  | (.leaf i, args) => match R with | .F => leafOf k i >>= leafF args | .E => leafE k i args | .late q => leafL q k i args
                                    | .G => leafFar false k i args | .L => leafFar true k i args
  | (.power i, a :: args) => match R with | .F => leafOf k i >>= powerF a args | .E => powerE k i a args | .late q => powerL q k i a args
                                          | .G => powerFar false k i a args | .L => powerFar true k i a args
  | f => throw s!"the factor {repr f.1} with {f.2.length} arguments"
end FV.Low
