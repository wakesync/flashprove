-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeLate.lean: the check that a file's exact rules, charts and sets imply those of a branch with long numbers. -/
import KL.BridgeBack
import KL.SpecLate
namespace KL.Bridge
open _root_.KL.Even Spec Ends Finset

/-! ## Exact sums as integers: leaf i is the least residue, and leaf lim + i the number that its n i limbs spell -/
abbrev lim : ℕ := 2 ^ 33
/-- A factor's power of two, and what stays of it. -/
def clearF (n : ℕ → ℕ) : Factor → Option (ℤ × List Factor)
  | (.leaf i, args) => let as := args.dropLast.dropLast; let g := (args.getLastD (num 0)).c
      if lim ≤ i / 8 then none else if i % 8 = 0 then some (0, [(.leaf (i / 8), args)]) else if (.leaf i, args) = longAt (i / 8) as (n (i / 8)) g then some (-g, [(.leaf (lim + i / 8), as)]) else none
  | (.power i, [⟨c, []⟩]) => if i % 8 = 5 then some (c, []) else if i % 8 = 6 then some (-c, []) else none
  | (.tie b, as) => some (0, [(.tie b, as)])
  | _ => none
def clearT (n : ℕ → ℕ) (t : Term) : Option (ℤ × Term) := (t.fs.mapM (clearF n)).map fun l => ((l.map (·.1)).sum, ⟨t.coef, t.bound, l.flatMap (·.2)⟩)
/-- The sum times two to the first. -/
def clear (n : ℕ → ℕ) (ts : List Term) : Option (ℕ × List Term) := (ts.mapM (clearT n)).map fun l => let s := most (l.map (-·.1 |>.toNat))
  (s, l.map fun q => ⟨q.2.coef * 2 ^ Int.toNat (q.1 + s), q.2.bound, q.2.fs⟩)
def extents (debts : List Debt) : List Extent := debts.filterMap fun | .late none ⟨[], 0, ⟨[], ts⟩⟩ => some ⟨ts, 0, 0, true⟩ | .ranged x => some x | _ => none
def cleared (n : ℕ → ℕ) (cond : Option Aff) (l : List Extent) : List Said := (par (fun x : Extent => (clear n x.terms).map fun q => (⟨cond, [], q.2⟩, x.lo * 2 ^ q.1, x.hi * 2 ^ q.1)) l).filterMap id
def limbsOf (n w : ℕ) (vs : List Var) : Eqn := ⟨none, vs.map var, (List.range n).map fun j => one (.leaf w, vs.map var ++ [num j]) (2 ^ (64 * j))⟩

/-- Untrusted: the limbs of long leaves, definitions of public numbers, and blocks. -/
structure Wholes where
  limbs : ℕ → ℕ := fun _ => 0
  data : List (ℕ × Eqn) := []
  blocks : List Block := []
def wholePub (m : ℕ) (pub : Public) (n : ℕ → ℕ) : Public := (pub.toList.filter (·.1 < lim)).foldl (fun P q =>
  (P.insert q.1 ⟨(q.2 · |>.bmod m), q.2.hot.bind fun a => if h : 2 < m then some ⟨a.1, fun x y => by rw [a.2]; split; exacts [Int.one_bmod (by omega), Int.zero_bmod]⟩ else none, none⟩).insert (lim + q.1) fun l => ∑ j ∈ range (n q.1), (q.2 (l ++ [j])).bmod m * 2 ^ (64 * j)) {}
namespace Stage
variable (A : Stage)
/-- The stage in the integers. -/
def whole (long : Data) (H : Wholes) : Stage := stage A.G 0 A.N (A.data.map (fun q => (q.1, q.2.1, (q.2.2 · |>.bmod A.m))) ++ long) ⟨[], []⟩ 0 (wholePub A.m A.pub H.limbs) {} H.data (if ∀ q ∈ A.free, q.2.1 < lim then A.free else []) H.blocks
/-- Long tensors are read from the cells, and the others where the first scene finds them. -/
def wholeScene (S : Scene) (hyps : List Said) (v : View) : Scene := Even.scene A.G 0 hyps.toArray A.defs [] (v.used.flatMap fun n =>
  if n.kind = .long then if A.data.lookup n = none then (entryDef A.N v.cells (· < far) n).toList else [] else (A.N.id n).toList.flatMap fun i =>
    ((S.defs.getD i []).filter fun d => match d.terms with | [⟨1, [], [(.leaf j, _)]⟩] => j < lim | _ => false).map (i, ·)) v.route
def opened (S : Scene) (cond : Option Aff) (ps : List (Var × Aff)) (a : Ex) (f : Eqn → List String) : List String :=
  ((lower 0 A.N a []).bind fun ts => Eqn.sub (subBy ps) ⟨none, [], ts⟩).elim ["a rule binds an axis twice"] fun g => f (Eqn.opened A.G 0 S.defs ⟨cond, [], g.terms⟩)
def exacts (limbs : ℕ → ℕ) (S : Scene) (cond : Option Aff) (ps : List (Var × Aff)) (X : Exacts) (C : Copies) : List String := A.zeros S cond ps (X.zero.map (·.ex)) C ++
  (par (fun q : Dy × ℕ => A.opened S cond ps q.1.ex fun g => match g.terms with
    | [⟨c, vs, fs⟩] => let b : ℤ := q.2 * 2 ^ q.1.point / c; need (0 < c) (fun _ => "sign") ++ S.ranged A.G 0 ⟨g.cond, [], [⟨1, vs, fs⟩]⟩ (-b) b
    | _ => ["no size: " ++ showE S.route.say g]) X.sized).flatten ++
  (par (fun q => A.opened S cond ps (.leaf ⟨.long, q.1, q.2.1⟩ q.2.2 - .total ((List.range 4).map fun h => .num (2 ^ (64 * h)) * .leaf ⟨.weight, q.1, q.2.1⟩ (q.2.2 ++ [.num h]))) fun g =>
    let more := g.terms.filterMap fun | ⟨_, _, [(.leaf i, as)]⟩ => if lim ≤ i ∧ i < 2 * lim then some (i, limbsOf (limbs (i - lim)) (i - lim) (as.mapIdx fun k a => ⟨a.most, 2 ^ 46 + k⟩)) else none | _ => none
    need ((g.opened A.G 0 (Defs.addAll {} more)).terms = []) fun _ => "no limbs: " ++ showE S.route.say g) X.limbs).flatten
end Stage
def short (R : Rules) : Bool := ∀ n ∈ R.zero.flatMap Ex.names ++ R.bits.map (·.1.table) ++ R.within.map (·.1), n.kind ≠ .long
def longBased (long : Data) : Bool := long.all fun q => q.1.kind = .long ∧ allIn q.2.1 fun l => datum long q.1 l = q.2.2 l

/-! ## Charts. Their own leaves move to mid and on. -/
def seated (mid : ℕ) (t : Chart) (outer : List ℕ) (i : ℕ) : ℕ := if i ∈ t.T :: t.inner then mid + i else outer[i]?.getD (mid + i)
def chartSaid (pub : Public) (limbs : ℕ → ℕ) (needs : Props) (mid : ℕ) (t : Chart) (outer : List ℕ) (strict : Bool) : List Said × List Said := let r := seated mid t outer; let at' := some (tidyA (radix t.ps))
  (said pub needs ++ (t.rules strict).plain.flatMap fun ts => saidBy at' (ts.map (.reid r)),
    cleared limbs none (extents needs.debts) ++ cleared limbs at' ((t.rules strict).exact.map fun x => { x with terms := x.terms.map (.reid (wide r)) }))
/-- Untrusted: the long tensors' view, the routes under the loose and the strict rules, and for each out its number, axes and scale. -/
structure Berth extends Seat where
  mid : ℕ := 0
  long : View := {}
  routes : Bool → Route × Route := fun _ => ({}, {})
  outs : ℕ → ℕ × Cuts := fun _ => (0, [])
  scale : ℕ → ℤ × ℤ := fun _ => (1, 1)
def chartFaults (A A' : Stage) (limbs : ℕ → ℕ) (pl : Plate) (base : List ℕ) (needs : Props) (t : Chart) (outer : List ℕ) (h : Berth) : List String :=
  let mine := (t.T :: t.inner).map (h.mid + ·); let cond := some (tidyA (radix h.place)); let ps := h.ps.filter (·.1 ≠ pl.lane)
  need ((∀ i ∈ wts :: guardWts :: base ++ needs.ids ++ outer, i < h.mid) ∧ (∀ q ∈ A.free, q.2.1 ∈ base) ∧ (pl.cell.table.kind ≠ .long ∧ ((subBy h.ps pl.lane).most ≤ pl.lane.top ∧ pl.lane ∉ (tidyA (radix h.place)).vars) ∧ ∀ x ∈ ps, pl.lane ∉ x.2.vars) ∧
    ∀ x ∈ h.view.cells ++ h.long.cells, x.n ∈ pl.cell.table :: pl.inner ∨ ∀ i ∈ ids x.body, i ∉ mine ∧ i - lim ∉ mine) (fun _ => "the chart's own leaves") ++
  [false, true].flatMap fun strict => let hyps := chartSaid A.pub limbs needs h.mid t outer strict; let r := h.routes strict
    let S := A.scene hyps.1 (fun _ => wts) { h.view with route := r.1 }; let S' := A'.wholeScene S hyps.2 { h.long with route := r.2 }
    ([pl.own, if strict then pl.more else pl.loose].flatMap fun R => need (short R.plain) (fun _ => "long names") ++ A.rules S cond ps R.plain {} ++ A'.exacts limbs S' cond ps R.exact {}) ++
    shapeFaults A S pl.cell pl.width (h.mid + t.T) (volume (tops t.ps) - 1) t.rows h.toSeat ++
    t.outs.zipIdx.flatMap fun o : List Term × ℕ => let k := h.outs o.2; let vs := (o.1.flatMap Term.free).eraseDups
      need ((∀ i ∈ ids o.1, i / 8 ∉ t.inner) ∧ (clear limbs (o.1.map (.reid (wide (seated h.mid t outer))))).any fun q => (∀ u ∈ q.2, u.free ⊆ vs) ∧ (Eqn.cut k.2 ⟨radix t.ps, vs.map var, q.2⟩).any fun g =>
        g.cond = cond ∧ pl.outs[k.1]?.any fun a => ((lower 0 A.N a.ex []).bind fun ts => Eqn.sub (subBy h.ps) ⟨none, [], ts⟩).any fun u =>
          let x := h.scale o.2; x.1 ≠ 0 ∧ (Eqn.opened A.G 0 S'.defs ⟨cond, [], g.terms.map (Term.inside ⟨x.1, [], []⟩) ++ u.terms.map (Term.inside ⟨-x.2, [], []⟩)⟩).terms = []) fun _ => s!"out {o.2}"

/-! ## Sets of bf16 numbers -/
def limb : Var := ⟨3, far + 1⟩
/-- What a set tells of the limbs. -/
def known (q : Among) : Rules := let n : Nm := ⟨.weight, q.layer, q.key⟩; let x (k : ℕ) := Ex.leaf n (q.ixs ++ [.num k])
  { zero := if q.least = 0 ∧ q.most = 1 ∧ q.unit = 0 then [x 0, x 2, x 3, x 1 * (x 1 - .num (2 ^ 69))] else if 7 ≤ (133 - q.unit) % 64 then (List.range ((133 - q.unit) / 64)).map x else [], within := [(n, q.ixs ++ [.on [limb]], 1 - 2 ^ 71, 2 ^ 71 - 1)] }
def finer (q : Among) : Among := if q.unit = 64 then { q with unit := 70 } else q
/-- The lowest limb, without its zero bits. Fixed turns are also read in the unit of free ones; unit 64 is read as 70. -/
def Stage.short (A : Stage) (q : Among) : List Said := let q := finer q; (q.unit :: if q.unit = 52 then [117] else []).flatMap fun unit => let r := (133 - unit) % 64
  if 7 ≤ r then ((lower A.m A.N (.num ((((prime + 1) / 2) ^ r).bmod A.m) * .leaf ⟨.weight, q.layer, q.key⟩ (q.ixs ++ [.num ((133 - unit) / 64)])) []).map fun ts => (⟨none, [], ts⟩, -2 ^ (71 - r), 2 ^ (71 - r))).toList else []
/-- A law that rests on the format. -/
def formatFaults (A : Stage) (sets : List Among) (L : Law) (v : View) (back : Route) : List String :=
  let S := A.beside (said A.pub L.needs ++ (A.stated (.all (sets.map known)) ++ sets.flatMap A.short)).toArray (fun _ => wts) v back
  need (.format ∈ L.needs.debts ∧ L.gives.names = [] ∧ ∀ i ∈ L.needs.ids ++ L.gives.ids, i < far) (fun _ => "a law's form") ++ A.rules (A.scene (said A.pub L.needs) (fun _ => wts) v) none [] {} {} ++
  (par (fun c => S.zero A.G A.m ⟨none, [], c.terms⟩) L.gives.claims).flatten ++ (par (fun | .within a s lo hi => S.ranged A.G A.m (boxed a s) lo hi | _ => ["a debt"]) L.gives.debts).flatten
def members (pub : Public) (q : (ℕ × ℕ) × ℤ × ℤ × ℕ) : Bool := pub[q.1.1]?.any fun f =>
  let all := Std.HashSet.ofList (((List.range (2 ^ 16)).filter (Among.has ⟨0, "", [], q.2.1, q.2.2.1, q.2.2.2⟩)).map fun w => (List.range 4).map (limbOf w))
  (List.range (q.1.2 + 1)).all fun v => all.contains ((List.range 4).map (f [v, ·]))
/-- Without axes of one entry. -/
def lively (a : Aff) : Aff := a.sub fun v => if v.top = 0 then num 0 else var v
/-- The set in which the file finds these weights. -/
def amongAt (A : Stage) (S : Scene) (debts : List Debt) (q : Among) : Option ((ℕ × ℕ) × ℤ × ℤ × ℕ) := (A.N.id ⟨.weight, q.layer, q.key⟩).bind fun i =>
  let args := q.ixs.map affOf ++ [var limb]; let g := Eqn.opened A.G A.m S.defs ⟨none, args, [one (.leaf i, args.map lively)]⟩
  match g.terms with
  | [⟨1, [], [(.leaf a, as)]⟩] => debts.findSome? fun
    | .rowsAmong a' s V top 4 => if a' = a ∧ (a < far ∧ g.cond = none) ∧ as = as.dropLast ++ [var limb] ∧ g.head = g.head.dropLast ++ [var limb] ∧ (∀ x ∈ as.dropLast ++ g.head.dropLast, limb ∉ x.vars) ∧ inShape as.dropLast s
        then some ((V, top), q.least, q.most, q.unit) else none
    | _ => none
  | _ => none
def setFaults (A : Stage) (S : Scene) (debts : List Debt) (sets : List Among) : List String := let found := par (amongAt A S debts) sets
  need ((found.filterMap id).eraseDups.all (members A.pub)) (fun _ => "a set has other members") ++ (sets.zip found).flatMap fun q => need q.2.isSome fun _ => s!"no set for {q.1.layer}:{q.1.key}"

/-- A law whose needs give a bound's rules, and which gives what the bound does. -/
def boundFaults (A : Stage) (q : Bound) (L : Law) (v : View) (find : List Said → Bool → Route) : List String :=
  let D := Defs.addAll {} (v.used.filterMap fun n => if n.kind = .cell then entryDef A.N v.cells (· < far) n else none)
  let hyps := said A.pub L.needs ++ (A.stated q.gives).map fun h => (h.1.opened A.G A.m D, h.2); let S (b : Bool) := scene A.G A.m hyps.toArray A.defs [] [] (find hyps b); let S₀ := S false; let S₁ := S true
  need (L.gives.names = [] ∧ ∀ i ∈ L.needs.ids ++ L.gives.ids, i < far) (fun _ => "a law's form") ++ A.rules (A.scene (said A.pub L.needs) (fun _ => wts) v) none [] q.needs {} ++
  L.gives.claims.flatMap (fun c => S₀.zero A.G A.m ⟨none, [], c.terms⟩) ++ L.gives.debts.flatMap fun | .within a s lo hi => S₁.ranged A.G A.m (boxed a s) lo hi | _ => ["a debt"]
/-- Equal leaves have equal least residues. -/
def alikeLeaves (l : List Said) : List Said := l.filter fun | (⟨none, [], [⟨1, [], [(.leaf a, _)]⟩, ⟨-1, [], [(.leaf b, _)]⟩]⟩, 0, 0) => a < lim ∧ b < lim | _ => false
/-- A law on public numbers alone. -/
def onData (pub whole : Public) (n : ℕ → ℕ) : Debt → Bool
  | .within a s lo hi => mapWithin pub a s lo hi || byValues pub (boxed a s).terms fun x => lo ≤ x ∧ x ≤ hi
  | .late none ⟨[], 0, ⟨[], ts⟩⟩ => let v := (ts.flatMap Term.free).headD limb
      names ts = [] ∧ (List.range (v.top + 1)).all fun k => ((ts.mapM (re (subBy [(v, num k)]) ([·]))).bind (clear n)).any fun q => byValues whole q.2 (· = 0) || byDeep whole q.2 (· = 0)
  | _ => false

/-! ## All of it -/
def ordinary (L : Law) : Bool := (L.gives.debts = [] ∨ taped L) ∧ .format ∉ L.needs.debts ∧ extents L.needs.debts = []
def plainly (b : Late) : Branch := { b.toBranch with rules := b.rules ++ b.exact.plain }
/-- Untrusted. -/
structure LateHints where
  wholes : ℕ → Wholes := fun _ => {}
  views : ℕ → View := fun _ => {}
  berths : Law → Berth := fun _ => ⟨⟨0, 0, {}, [], [], [], [], []⟩, 0, {}, fun _ => ({}, {}), fun _ => (0, []), fun _ => (1, 1)⟩
  /-- The branch, its sets, and the ways down to the word and back. -/
  formats : Law → ℕ × List ℕ × View × Route := fun _ => (0, [], {}, {})
  bounds : Law → Option (ℕ × ℕ × View × (List Said → Bool → Route)) := fun _ => none
def lateStages (G : Guide) (X : Files) (bs : List Late) (batch : Hints) (K : LateHints) : List (Stage × Stage × Late) := let D := batch.defs X.batchData
  parIdx (fun d b => let A := stage G X.modulus (batch.names d) b.data X.layout d X.batchData D (batch.data d) X.free []; (A, A.whole b.longData (K.wholes d), b)) bs
def lawsLate (X : Files) (stages : List (Stage × Stage × Late)) (K : LateHints) : List String := let whole := wholePub X.modulus X.batchData (K.wholes 0).limbs
  need (stages.all (longBased ·.2.2.longData)) (fun _ => "long data") ++
  (parAll (fun L => if L.gives.claims = [] ∧ L.gives.debts.all (onData X.batchData whole (K.wholes 0).limbs) then [] else match L.gives with
    | ⟨[], [.single t outer]⟩ => let h := K.berths L; (stages[h.d]?.bind fun (A, A', b) => b.plates[h.j]?.map fun pl =>
        tag s!"chart {pl.cell.table.key}" (chartFaults { A with word := [], d := 0 } A' (K.wholes h.d).limbs pl X.batch.book.base L.needs t outer h)).getD ["a chart has no plate"]
    | _ => match K.bounds L with
      | some h => (stages[h.1]?.bind fun (A, _, b) => b.bounds[h.2.1]?.map fun q => tag "bound" (boundFaults { A with word := [], d := 0 } q L h.2.2.1 h.2.2.2)).getD ["a law has no bound"]
      | none => let h := K.formats L; stages[h.1]?.elim ["no such branch"] fun (A, _, b) => tag "format" (formatFaults A (h.2.1.filterMap (b.sets[·]?)) L h.2.2.1 h.2.2.2)) (X.batch.laws.filter (!ordinary ·))).flatten
def View.slim (v : View) : View := { v with route := { v.route with levels := [], pool := [] } }
/-- **The check**, beside that of the ordinary rules and laws. -/
def lateFaults (G : Guide) (X : Files) (Z : Terms) (bs : List Late) (once batch : Hints) (K : LateHints) : List String := let m := X.modulus
  let stages := lateStages G X bs batch K
  (X.once.rules.mapIdx fun d R => bs[d]?.elim [] fun b => let A := stage G m (once.names d) b.onceData X.layout d X.onceData (Hints.defs X.onceData {}) [] [] []
    tag "once" (setFaults A (A.scene (said X.onceData R) (fun _ => wts) (once.views d).slim) R.debts b.sets)).flatten ++
  (X.batch.rules.mapIdx fun d R => stages[d]?.elim [] fun (A, A', b) => let n := (K.wholes d).limbs
    let S := A.scene (said X.batchData R) (fun key => X.ownIds.getD (Z.keys.idxOf key) mask) (batch.views d).slim
    need (short b.exact.plain) (fun _ => "long names") ++ A'.exacts n (A'.wholeScene S (cleared n none (extents R.debts) ++ alikeLeaves (said X.batchData R)) (K.views d)) none [] b.exact.exact (K.views d).copies).flatten ++
  lawsLate X stages K
end KL.Bridge
