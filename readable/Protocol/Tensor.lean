-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tensors on named axes, as sums of products (spec/PROTOCOL.md, section 2).
Masks here are a class's (Protocol/Hiding), not those of sum-checks. Without a class there are none. -/
import Protocol.Table
import Protocol.Sumcheck
import Protocol.Hiding.Words
namespace Readable
open List

/-- A name with a size. Axes are also the variables of terms, where copy tells variables on the same axis apart.
In a class the size may be a bound, and masks tell what is live. Variables are bare: they have no masks. -/
structure Axis where
  name : String
  size : ℕ
  isCard : Bool := false
  (copy : ℕ := 0) (masks : List Mask := [])
deriving DecidableEq, Hashable, Inhabited
abbrev Axes := List Axis
def bare (axes : Axes) : Axes := axes.map ({ · with masks := [] })
/-- Those of the axes that are among these variables. -/
def among (axes vs : Axes) : Axes := axes.filter ({ · with masks := [] } ∈ vs)
def masked (axes : Axes) (masks : List (List Mask)) : Axes := axes.mapIdx fun i a => { a with masks := masks[i]?.getD [] }
def volume (axes : Axes) : ℕ := (axes.map (·.size)).prod
def sizes (axes : Axes) : List ℕ := axes.map (·.size)
/-- The card, and the axes with more than one entry. -/
def live (axes : Axes) : Axes := axes.filter fun a => a.size > 1 || a.isCard
def within (a b : Axes) : Bool := a.all (· ∈ b)
def meets (a b : Axes) : Bool := a.any (· ∈ b)
/-- The index on all these axes at once, the last lowest. -/
def flat (axes : Axes) (is : List Ix) : Ix := digits (is.zip (sizes axes))
def signed (n : ℤ) : ℤ := (n + prime / 2) % prime - prime / 2
def residue (c : ℚ) : ℤ := signed (fraction c.num c.den)

/-- A table on named axes: (card, j1, along, j2, slots, lanes). Its fields are runs of planes (name, first, count). -/
structure Grid where
  table : Table
  card : Axis
  (j1 along j2 slots lanes : Axes)
  fields : List (String × ℕ × ℕ)
  masks : List (List Mask) := []
deriving Inhabited
def Grid.place (t : Grid) : Axes := t.j1 ++ t.along ++ t.j2
def Grid.axes (t : Grid) : Axes := t.card :: t.place ++ t.slots ++ t.lanes
def Grid.sized (t : Grid) : Axes := masked t.axes t.masks

inductive Kind
  | form (t : Grid) (f : Form)
  /-- The form whose constant and coefficients are coefs(i, chunk, 0), coefs(i, chunk, 1), ... -/
  | varying (t : Grid) (i : ℕ) (coefs : Leaf)
  /-- A tensor of a commitment, with so many axes of rows. A claim has a weight on its last axes (line), and one on the others. -/
  | weight (commitment part rows line : ℕ)
  /-- A name for the sum of its parts. Claims rest on a stored one; any other gives way to its parts at once. -/
  | named (stored : Bool)
  /-- A public array. If it has parts, it is their sum. -/
  | known (entry : List Ix → Ex)
  /-- A public sum of its parts that the verifier doesn't compute. -/
  | pending
  /-- 1 where the index on the later axes is the one that a public list has for the first axes, else 0. -/
  | map (sources : ℕ) (entry : List Ix → Ex)
  /-- The same for a copy's queried places. Terms on it are deferred (Protocol/Copies); entry is for proofs. -/
  | link (sources : ℕ) (copy : Copy) (t source : Grid) (entry : List Ix → Ex)
deriving Inhabited
/-- coef x the product of the factors. A factor has a variable for each of its axes. -/
structure TermOf (α : Type) where
  coef : ℚ := 1
  factors : List (α × Axes)
deriving Inhabited
instance {α : Type} [BEq α] : BEq (TermOf α) := ⟨fun s t => s.coef == t.coef && s.factors == t.factors⟩
/-- What terms are products of. It is secret if it reads a table or a commitment (reads has their numbers). -/
structure Atom where
  id : ℕ := 0
  name : String
  axes : Axes
  kind : Kind
  reads : List ℕ := []
  parts : List (TermOf Atom) := []
  /-- The entries other than 0 of the largest constant that it holds, and whether it holds a link. -/
  (bulk : ℕ := 0) (hasLink : Bool := false)
  /-- By axis, the masks under which it is read. -/
  masks : List (List Mask) := []
  /-- Not in the fastest family: if not 0, the function's own way to rewrite claims on it; tensors that it or handOn reads. -/
  (way : ℕ := 0) (beside : List Atom := [])
  /-- The point, if it is eq at one. Of a vector: which draw or sum-check made it, the first round, and 1 for lanes. -/
  (point : List Coin := []) (origin : ℕ × ℕ × ℕ := (0, 0, 0)) (tag : Tag := {})
  /-- The bits of a weight's entries, or 0 for bf16 numbers. Whether exact claims on it wait for its table's stage. -/
  (bits : ℕ := 0) (carried : Bool := false)
  /-- Whether a public sum stays one factor until the large factors close; whether copies define a stored tensor anew;
  the most bits that the ring test leaves a whole one. -/
  (lasting : Bool := false) (brief : Bool := false) (reach : ℕ := 92)
instance : Inhabited Atom := ⟨{ name := "", axes := [], kind := .pending }⟩
def Grid.cut (t : Grid) : List ℕ :=
  [t.table.id, t.table.J1, t.table.J2, t.table.slots, t.table.width, t.table.rows] ++ [t.j1, t.along, t.j2, t.slots].map length
def Grid.fits (t : Grid) (cards : ℕ) : Bool := let x := t.table
  t.card.size = cards ∧ volume t.along = x.A ∧ volume t.lanes = 32 ∧ x.slots * x.width ≤ x.rows ∧
  volume (t.j1 ++ t.j2 ++ t.slots) = x.chunks * x.slots ∧
  (volume t.j1 = x.J1 ∨ volume t.j1 = x.J1 * x.slots ∧ volume t.slots ≠ x.slots)
/-- What tells atoms of one number apart. -/
def Kind.mark : Kind → List ℕ × Form
  | form t f => (0 :: t.cut, f) | varying t i c => (1 :: i :: t.cut ++ c.shape, default)
  | weight c part .. => ([2, c, part], default) | map n _ | link n .. => ([3, n], default) | _ => default
def Atom.alike (a b : Atom) : Bool := a.id == b.id && a.tag == b.tag && a.axes = b.axes && a.masks = b.masks &&
  a.kind.mark == b.kind.mark && !(a.id == 0 && a.kind matches .named false)
/-- Atoms with the same number and axes mean the same. Names that give way at once share 0, and go before terms are compared. -/
instance : BEq Atom := ⟨Atom.alike⟩
def Atom.tagged (a : Atom) : P Atom := return { a with tag := ← newTag }
def Atom.numbered (a : Atom) : P Atom := do
  let a ← a.tagged; let id := a.tag.number.getD 0
  require (a.axes.Nodup ∧ a.axes.all (·.size > 0) ∧ a.reads.all (· < id)) s!"the axes of {a.name}"; pure { a with id }
abbrev Factor := Atom × Axes
abbrev Term := TermOf Atom
/-- The verifier can evaluate only these; TermOf.value takes all others as 0. -/
def evaluable (fs : List Factor) : P Unit := require (fs.all (·.1.kind matches .known _ | .map ..)) "a factor has no value"
def Atom.secret (a : Atom) : Bool := !a.reads.isEmpty
/-- By this name the author tells public factors apart. -/
def Atom.label (a : Atom) : String :=
  " ".intercalate ((live a.axes).map (·.name)) ++ if a.kind matches .map (_ + 1) _ then " map" else ""
def variablesOf (fs : List Factor) : Axes := (fs.flatMap (·.2)).eraseDups
def Atom.sized (a : Atom) : Axes := masked a.axes a.masks
/-- Takes the masks of its axes. -/
def Atom.laid (a : Atom) : Atom := { a with axes := bare a.axes, masks := a.axes.map (·.masks) }
/-- 1 where the axis is live. -/
def ones (a : Axis) (name := "ones") : Atom :=
  Atom.laid { id := if name = "ones" then 2 ^ 61 else 2 ^ 60, name, axes := [{ a with copy := 0 }], kind := .known 1 }
/-- The variable, with all masks that these factors have on it. -/
def sizedBy (fs : List Factor) (v : Axis) : Axis :=
  let masks := fs.flatMap fun (a, vs) =>
    if a.name = "masks" ∧ a.kind matches .known _ then [] else ((vs.zip a.masks).lookup v).getD []
  { v with masks := masks.eraseDups.sortBy (·.name ≤ ·.name) }
/-- Each mask once, with its variable. No sum runs over a single entry, so ones don't count there. -/
def masksOf (fs : List Factor) : List (Mask × Option Axis) :=
  let all := fs.flatMap fun (a, vs) => (vs.zip a.masks).flatMap fun (v, ms) =>
    if v.size > 1 then ms.map (·, some v) else if a.name = "ones" then [] else ms.map (·, none)
  all.eraseDups.sortBy (·.1.name ≤ ·.1.name)

namespace TermOf
variable (t : Term)
def vars : Axes := variablesOf t.factors
def secrets : List Factor := t.factors.filter (·.1.secret)
def isPublic : Bool := t.secrets.isEmpty
def renamed (f : Axis → Axis) : Term := { t with factors := t.factors.map fun (a, vs) => (a, vs.map f) }
def unused : ℕ := 1 + (t.factors.flatMap fun f => f.2.map (·.copy)).foldl max 0
/-- t x s, where s has these new names for some variables. Its others are summed, and get names that t lacks. -/
def times (s : Term) (names : List (Axis × Axis)) (room := t.unused) : Term :=
  ⟨t.coef * s.coef, t.factors ++ (s.renamed fun v => (names.lookup v).getD { v with copy := v.copy + room }).factors⟩
/-- The term, times the masks of these axes that it lacks. -/
def confined (axes : Axes) (vs := bare axes) : Term := { t with factors := t.factors ++ (axes.zip vs).filterMap fun (a, v) =>
  if a.masks = [] ∨ a.masks ⊆ (sizedBy t.factors v).masks then none else some (ones a, [v]) }
/-- The same, also on axes with a single entry. -/
def under (axes : Axes) : Term :=
  { t with factors := t.factors ++ (axes.filter (·.masks ≠ [])).map fun a => (ones a "mask", bare [a]) }
/-- Without the ones whose masks other factors have. -/
def unmasked : Term :=
  (t.factors.filter fun (a, _) => a.name = "ones" ∧ a.tag.number = none ∧ a.kind matches .known _).foldl (init := t) fun t f =>
  let rest := t.factors.erase f; let v := f.2.head!
  ⟨t.coef, if v ∈ variablesOf rest ∧ f.1.masks.flatten ⊆ (sizedBy rest v).masks then rest else rest ++ [f]⟩
/-- The term, summed over those of the axes that it lacks. -/
def spread (axes : Axes) : Term :=
  let lacks := axes.eraseDups.filter fun a => { a with masks := [] } ∉ t.vars
  confined { t with coef := t.coef * volume (lacks.filter (·.masks = [])) } lacks
/-- Factor i gives way to its parts. -/
def substitute (i : ℕ) (free : Axes := []) : List Term :=
  let (a, vs) := t.factors[i]!; let room := t.unused + (free.map (·.copy)).sum
  a.parts.map fun part =>
    (times ⟨t.coef, t.factors.eraseIdx i⟩ (part.confined a.sized) (a.axes.zip vs) room).spread (vs.filter (· ∉ free))
/-- The same sum, without the factors that open. -/
def opened (opens : Atom → Bool) (free : Axes := []) : (fuel : ℕ := 64) → Term → List Term
  | 0, t => [t]
  | fuel + 1, t => match t.factors.findIdx? (opens ·.1) with
    | none => [t]
    | some i => (t.substitute i free).flatMap (opened opens free fuel)
def expanded (free : Axes := []) : List Term := opened (fun a => a.kind matches .named false && a.way = 0) free 64 t
/-- The same sum: a map that is read twice at the same entry of its list is read once, as its rows are one-hot. -/
def merged : Option Term :=
  let maps := t.factors.filterMap fun f => match f.1.kind with | .map n _ | .link n .. => some (f, f.2.take n) | _ => none
  let twice := maps.tails.flatMap fun
    | (f, x) :: l => (l.filter fun (g, y) => f.1 == g.1 && x = y && f.2 ≠ g.2).map (f, ·.1) | [] => []
  let once := twice.filterMap fun (f, g) => let name (v : Axis) := ((g.2.zip f.2).lookup v).getD v
    if f.2.map name = f.2 ∧ g.2.map name = f.2 then some (renamed ⟨t.coef, t.factors.filter (· != g)⟩ name) else none
  once.find? fun s => s.factors.all (·.2.Nodup)
def readOnce : (fuel : ℕ := 8) → Term → Term
  | 0, t => t
  | fuel + 1, t => (t.merged.map (readOnce fuel)).getD t
/-- The same sum in the form that scripts count by: the secret factors first, and each variable named after its first axis. -/
def canonical : Term :=
  let t := readOnce 8 t
  let fs := t.secrets.sortBy (volume ·.2 ≥ volume ·.2) ++ t.factors.filter (!·.1.secret)
  let pairs (f : Factor) := f.1.axes.zip f.2
  let cards := fs.flatMap fun f => if f.1.secret then ((pairs f).take 1).filter (·.1.isCard) else []
  let names := (cards ++ fs.flatMap pairs).foldl (init := []) fun names (a, v) =>
    if (names.lookup v).isSome then names else (v, { a with copy := names.countP (·.2.name = a.name) }) :: names
  renamed ⟨t.coef, fs⟩ fun v => (names.lookup v).getD v
/-- The value of a public term where some variables have these indices. The others are summed.
Each mask is a factor once, and with tidy each switch is. -/
def value (at' : List (Axis × Ix)) (tidy := false) : Ex :=
  let others := t.vars.filter fun v => (at'.lookup v).isNone
  let masks := (masksOf t.factors).map fun (m, v) => if let (true, some s) := (tidy, m.switch) then (s.2, none) else (m.words, v)
  .overAll (sizes others) fun is =>
    let index (v : Axis) := ((at' ++ others.zip is).lookup v).get!
    .rational t.coef * product (t.factors.map fun (a, vs) =>
      match a.kind with | .known entry | .map _ entry => entry (vs.map index) | _ => 0) *
    product (masks.eraseDups.map fun (x, v) => maskEntry x (v.elim 0 index))
end TermOf
/-- The factors in groups that share only variables of the cut. -/
def groupsOf (fs : List Factor) (cut : Axes) : List (List ℕ) :=
  let groups := fs.zipIdx.foldl (init := []) fun groups (f, i) =>
    let loose := (live f.2).filter (· ∉ cut)
    let (near, far) := groups.partition fun g : Axes × List ℕ => meets g.1 loose
    far ++ [(loose ++ near.flatMap (·.1), i :: near.flatMap (·.2))]
  groups.map (·.2.sortBy)
def grouped (fs : List Factor) (cut : Axes) : List (List Factor) := (groupsOf fs cut).map (·.map (fs[·]!))
/-- The factors are those of the parts, and no two parts, each with its axes, share a variable outside the cut. -/
def splits (fs : List Factor) (parts : List (Axes × List Factor)) (cut : Axes := []) : Bool :=
  fs.isPerm (parts.flatMap (·.2)) && (parts.flatMap fun x => (live (x.1 ++ variablesOf x.2).eraseDups).removeAll cut).Nodup

/-- A sum of terms. Each is summed over its variables that aren't among the axes, and constant along the axes that it lacks. -/
structure Tensor where
  axes : Axes
  terms : List Term
deriving Inhabited
instance : Coe Atom Tensor := ⟨fun a => ⟨a.axes, [⟨1, [(a, a.axes)]⟩]⟩⟩
/-- The form with these coefficients by plane, at each entry of the table. -/
def Grid.form (t : Grid) (coef : ℕ → ℚ) (const : ℚ := 0) : Tensor :=
  let f := ⟨((range t.table.width).map fun p => (p, coef p)).filter (·.2 ≠ 0), const⟩
  ({ id := t.table.id, name := t.table.name, axes := t.axes, kind := .form t f, reads := [t.table.id], masks := t.masks } : Atom)
/-- The number whose bits are these planes. -/
def Grid.number (t : Grid) (planes : List ℕ) : Tensor := t.form fun p => if p ∈ planes then 2 ^ planes.idxOf p else 0
def Grid.planes (t : Grid) (field : String) : List ℕ := let (first, n) := (t.fields.lookup field).getD (0, 0); range' first n
def Grid.field (t : Grid) (name : String) : Tensor := t.number (t.planes name)
namespace Tensor
def form? : Tensor → Option (Grid × Form)
  | ⟨axes, [⟨c, [({ kind := .form t f, .. }, vs)]⟩]⟩ => if c = 1 ∧ axes = t.axes ∧ vs = axes then some (t, f) else none
  | _ => none
def number? : Tensor → Option ℚ | ⟨[], []⟩ => some 0 | ⟨[], [⟨c, []⟩]⟩ => some c | _ => none
def reads (a : Tensor) : List ℕ := (a.terms.flatMap fun t => t.factors.flatMap (·.1.reads)).eraseDups
/-- The axes, live where one of the terms is, or where all are. -/
def sized (a : Tensor) (all := false) : Axes := a.axes.map fun v =>
  let own := (a.terms.filter (v ∈ ·.vars)).map (sizedBy ·.factors v)
  let every := sizedBy (a.terms.flatMap (·.factors)) v
  { v with masks := every.masks.filter fun m => all || own.all (m ∈ ·.masks) }
/-- The tensor where these axes are live. -/
def on (a : Tensor) (axes := a.sized true) : Tensor := ⟨a.axes, a.terms.map (·.confined (among axes a.axes))⟩
def named (a : Tensor) (name : String) (axes := a.sized) (stored := false) : Atom :=
  Atom.laid { name, axes, kind := .named stored, reads := a.reads, parts := a.terms }
def number (c : ℚ) : Tensor := ⟨[], if c = 0 then [] else [⟨c, []⟩]⟩
instance (n : ℕ) : OfNat Tensor n := ⟨number n⟩
instance : IntCast Tensor := ⟨(number ·)⟩
instance : NatCast Tensor := ⟨(number ·)⟩
def scaled (c : ℚ) (a : Tensor) : Tensor :=
  ⟨a.axes, if c = 0 then [] else a.terms.map fun t => { t with coef := c * t.coef }⟩
/-- Forms of one table and numbers add up to a form. -/
def add (a b : Tensor) : Tensor := match a.form?, b.form?, a.number?, b.number? with
  | _, _, some c, some d => number (c + d)
  | some (t, f), _, _, some c | _, some (t, f), some c, _ => t.form f.coef (f.const + c)
  | _, _, some _, _ => ⟨b.axes, b.terms ++ a.terms⟩
  | f, g, _, _ => let key (x : Grid × Form) := (x.1.cut, x.1.masks); match f, g, a.axes == b.axes && f.map key == g.map key with
    | some (t, f), some (_, g), true => t.form (fun p => f.coef p + g.coef p) (f.const + g.const)
    | _, _, _ => ⟨(a.axes ++ b.axes).eraseDups, a.terms ++ b.terms⟩
instance : Add Tensor := ⟨add⟩
/-- A multiple of a form is a form, and a product of two secret sums stays one term until it is batched in. -/
def mul (a b : Tensor) : Tensor := match a.form?, b.form?, a.number?, b.number? with
  | some (t, f), _, _, some c | _, some (t, f), some c, _ => t.form (c * f.coef ·) (c * f.const)
  | _, _, _, _ =>
    let one (x : Tensor) : Tensor := if x.terms.length > 1 ∧ a.reads ≠ [] ∧ b.reads ≠ [] then ↑(x.named "sum") else x
    ⟨(a.axes ++ b.axes).eraseDups, (one a).terms.flatMap fun s => (one b).terms.map (s.times · (b.axes.zip b.axes))⟩
instance : Mul Tensor := ⟨mul⟩
instance : Neg Tensor := ⟨(· * number (-1))⟩
instance : Sub Tensor := ⟨fun a b => a + -b⟩
instance : HPow Tensor ℕ Tensor := ⟨fun a n => (replicate n a).foldl (· * ·) 1⟩
instance : HDiv Tensor ℕ Tensor := ⟨fun a n => a.scaled (1 / n)⟩
/-- Of a number, the one that its bits from low up to high spell. -/
def slice (a : Tensor) (low high : ℕ) : Tensor := let (t, f) := a.form?.get!; t.number (((f.coefs.map (·.1)).take high).drop low)
def plane (a : Tensor) (i : ℕ) : Tensor := a.slice i (i + 1)
/-- The sum over these axes. -/
def summed (a : Tensor) (axes : Axes) : Tensor :=
  let axes := bare axes; let own := among a.sized axes ++ axes.removeAll a.axes
  ⟨a.axes.filter (· ∉ axes), a.terms.map fun t =>
    (t.spread own).renamed fun v => if v ∈ axes then { v with copy := t.unused } else v⟩
def rename (a : Tensor) (old new : Axes) : Tensor :=
  let f (v : Axis) := (((bare old).zip (bare new)).lookup v).getD v
  ⟨(a.axes.map f).eraseDups, a.terms.map (·.renamed f)⟩
/-- The part where the index on these axes is n. -/
def fix (a : Tensor) (axes : Axes) (n : ℕ) : Tensor :=
  let entry := Atom.laid { id := 2 ^ 62 + n, name := "map", axes, kind := .map 0 fun is => same (flat axes is) n }
  ((entry : Tensor) * a).summed axes
/-- A public tensor as an array. -/
def array (a : Tensor) (axes := a.axes) : Arr :=
  ⟨sizes axes, fun is => total ((a.terms.flatMap (·.expanded (bare axes))).map fun t =>
    (t.under axes).value ((bare axes).zip is))⟩
end Tensor
/-- A table with its own constraints, its exact ones, and the stored tensors that are whole numbers of so many bits there. -/
structure Ruled extends Grid where
  (rules exact : List Tensor := [])
  wholes : List (Atom × ℕ) := []
deriving Inhabited

/-! ## Public tensors -/
/-- An array that the verifier holds, read on these axes. -/
def knownOn (axes : Axes) (entry : List Ix → Ex) (name := "public") : P Atom :=
  (Atom.laid { name, axes, kind := .known entry }).numbered
def vectorOn (axes : Axes) (entry : Ix → Ex) : P Atom := knownOn axes fun is => entry (flat axes is)
def dense (shape : List ℕ) (values : List ℤ) : P Leaf := given "numbers" shape (.dense (values.map signed).toArray)
def numbers (axes : Axes) (values : List ℤ) : P Atom := do
  require (values.length = volume axes) "numbers"
  let a ← if let [x] := values then knownOn axes fun _ => .number (signed x) else knownOn axes (← dense (sizes axes) values)
  -- Long tables of angles (last axis c1) count as full.
  pure { a with bulk := if 2 ^ 15 ≤ volume axes ∧ axes.getLast!.name = "c1" then volume axes else values.countP (· ≠ 0) }
def mapOf (source target : Axes) (values : List ℕ) : P Atom := do
  require (values.length = volume source ∧ values.all (· < volume target)) "map"
  let entry : Ix → Ix → Ex ← if let [x] := values then pure fun _ j => same j x else do
    let M ← given "map" [volume source, volume target] (.pick values.toArray); pure fun i j => M [i, j]
  let kind := .map source.length fun is => entry (flat source is) (flat target (is.drop source.length))
  (Atom.laid { name := "map", axes := source ++ target, kind }).numbered
def stored (name : String) (a : Tensor) (axes := a.sized) : P Atom := do
  require (within (a.axes.filter (·.size ≠ 1)) (bare axes) ∧ axes.all (·.copy = 0)) s!"the axes of {name}"
  (a.named name axes true).numbered
/-- The sum of public terms as one array. The verifier computes it, unless it holds a link or a constant of least entries. -/
def publicSum (parts : List Term) (axes : Axes) (least := 4096) : P Atom := do
  require (axes.all fun a => a.size > 1 ∨ a.masks = []) "a mask on a single entry"
  let all := parts.flatMap (·.factors); let bulk := (all.map (·.1.bulk)).foldl max 0; let hasLink := all.any (·.1.hasLink)
  let kind ← if hasLink ∨ 0 < least ∧ least ≤ bulk then pure .pending
    else do evaluable all; pure (.known (← define "fold" (Tensor.array ⟨[], parts⟩ axes)))
  (Atom.laid { name := "public", axes, kind, parts, bulk, hasLink }).numbered
end Readable
