-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Scene.lean: what follows from some true equations: definitions, other equations, ranges, and the laws of entry rules. -/
import KL.Even
import KL.Iop
import KL.WordDigit
namespace KL.Even

def need (c : Bool) (why : Unit → String) : List String := if c then [] else [why ()]
def lots {α : Type} (k : ℕ) : ℕ → List α → List (List α) | 0, l => [l] | n + 1, l => l.take k :: lots k n (l.drop k)
/-- At most 64 tasks, so that tasks within tasks stay few. -/
def par {α β : Type} (f : α → β) (l : List α) : List β := if l.length < 80 then l.map f else ((lots (l.length / 64 + 1) 63 l).map fun c => Task.spawn fun _ => c.map f).flatMap Task.get
@[simp] theorem par_eq {α β : Type} (f : α → β) (l : List α) : par f l = l.map f := by
  have (k n) (l : List α) : (lots k n l).flatMap (·.map f) = l.map f := by induction n generalizing l <;> simp [lots, *]
  simp [par, List.flatMap_map, Task.spawn, this]
def parAll {α β : Type} (f : α → β) (l : List α) : List β := (l.map fun x => Task.spawn fun _ => f x).map Task.get
def parIdx {α β : Type} (f : ℕ → α → β) (l : List α) : List β := parAll (fun q => f q.2 q.1) l.zipIdx
def showA (a : Aff) : String := "+".intercalate ((if a.c = 0 ∧ a.ms ≠ [] then [] else [toString a.c]) ++ a.ms.map fun m => (if m.1 = 1 then "" else s!"{m.1}*") ++ s!"v{m.2.name}<{m.2.top + 1}")
def showT (say : ℕ → String) (t : Term) : String := s!"\n      {t.coef} " ++ (if t.bound = [] then "" else s!"sum{t.bound.map (·.name)} ") ++
  " ".intercalate (t.fs.map fun f => (match f.1 with | .leaf i => say i | _ => "tie") ++ toString (f.2.map showA))
def showE (say : ℕ → String) (q : Eqn) : String := s!"{q.terms.length} terms at {q.cond.map showA}" ++ String.join ((q.terms.take 8).map (showT say))

/-! ## Equations on public data, by their values -/
/-- A public tensor. A map also tells its shape and where each row has its 1; a digit its file, place, width and last row. -/
structure Shown where
  val : List ℕ → ℤ
  hot : Option {a : ℕ × ℕ × Array ℕ // ∀ x y, val [x, y] = if (x ≤ a.1 ∧ y ≤ a.2.1) ∧ y = a.2.2.getD x 0 then 1 else 0} := none
  digit : Option {q : ByteArray × ℕ × ℕ × ℕ // ∀ i ≤ q.2.2.2, ∀ v < 2 ^ q.2.2.1, val [i, v] = if v = Word.digitOf q.1 q.2.1 q.2.2.1 i then 1 else 0} := none
instance : CoeFun Shown fun _ => List ℕ → ℤ := ⟨Shown.val⟩
instance : Coe (List ℕ → ℤ) Shown := ⟨({ val := · })⟩
abbrev Public := Std.HashMap ℕ Shown
def factorZ (pub : Public) : Factor → Option (Env → ℤ)
  | (.leaf id, args) => pub[id]?.map fun f e => f (args.map (Aff.val e))
  | (.tie 0, [a, b]) => some fun e => if a.val e = b.val e then 1 else 0
  | _ => none
def termZ (pub : Public) (t : Term) : Option (Env → ℤ) := if t.bound = [] then (t.fs.mapM (factorZ pub)).map fun l e => t.coef * (l.map (· e)).prod else none
def allEnv : List Var → (Env → Bool) → Env → Bool
  | [], f, e => f e
  | v :: vs, f, e => (List.range (v.top + 1)).all fun i => allEnv vs f fun u => if u = v then i else e u
def byValues (pub : Public) (ts : List Term) (P : ℤ → Bool) : Bool :=
  (ts.mapM (termZ pub)).any fun l => allEnv (ts.flatMap Term.vars).eraseDups (fun e => P (l.map (· e)).sum) fun _ => 0
/-- The two sides of a tie can't meet, whatever these variables are. -/
def parted (vs : List Var) (x : Env) (t : Aff × Aff) : Bool := let low (v) := if v ∈ vs then 0 else x v; let high (v) := if v ∈ vs then v.top else x v; t.1.val high < t.2.val low || t.2.val high < t.1.val low
/-- Sums are written out, but not under a factor that is 0. -/
def deep (ties : List (Aff × Aff)) (l : List (List Var × (Env → ℤ))) : List Var → Env → ℤ
  | [], e => (l.map (·.2 e)).prod
  | v :: vs, e => ((List.range (v.top + 1)).map fun i => let x := Function.update e v i; if ties.any (parted vs x) || l.any fun q => q.1.all (· ∉ vs) && q.2 x = 0 then 0 else deep ties l vs x).sum
def termD (pub : Public) (t : Term) : Option (Env → ℤ) := (t.fs.mapM fun f => (factorZ pub f).map (f.2.flatMap Aff.vars, ·)).map fun l =>
  let ties := t.fs.filterMap fun | (.tie 0, [a, b]) => some (a, b) | _ => none; let weight (v : Var) := ((ties.flatMap fun q => q.1.ms ++ q.2.ms).filter (·.2 = v)).foldl (max · ·.1) 0
  let bound := t.bound.mergeSort fun u v => weight v ≤ weight u; fun e => t.coef * deep ties l bound e
def byDeep (pub : Public) (ts : List Term) (P : ℤ → Bool) : Bool := let vs := (ts.flatMap Term.free).eraseDups
  (ts.all fun t => volume (tops (vs ++ t.bound)) ≤ 2 ^ 34) && (ts.mapM (termD pub)).any fun l => allEnv vs (fun e => P (l.map (· e)).sum) fun _ => 0
def Eqn.diff (id : ℕ) (d : Eqn) : Eqn := ⟨d.cond, [], one (.leaf id, d.head) (-1) :: d.terms⟩
def Defs.addAll (D : Defs) (l : List (ℕ × Eqn)) : Defs := l.foldl (fun D q => D.add q.1 q.2) D
/-- A map is a tie, row by row. -/
def byRows (pub : Public) : ℕ × Eqn → Bool
  | (id, ⟨_, [h, k], [⟨1, [], [(.tie 0, [A, ⟨c, (1, v) :: ms⟩])]⟩]⟩) => let C : Aff := ⟨c, ms⟩; let vs := h.vars ++ A.vars ++ C.vars
    pub[id]?.any fun f => f.hot.any fun a => (k = var v ∧ h.most ≤ a.1.1 ∧ v.top ≤ a.1.2.1) ∧ allEnv vs.eraseDups (fun e => a.1.2.2.getD (h.val e) 0 + C.val e = A.val e) fun _ => 0
  | _ => false
def publicDefs (pub : Public) (l : List (ℕ × Eqn)) : List (ℕ × Eqn) := (parAll (fun q => if byRows pub q || byValues pub (q.2.diff q.1).terms (· = 0) then some q else none) l).filterMap id

/-! ## Scenes -/
/-- The sum is an integer within these bounds. -/
abbrev Said := Eqn × ℤ × ℤ
def boxed (a : ℕ) (shape : List ℕ) : Eqn := ⟨none, [], [one (leaf a (shape.mapIdx fun i n => ⟨n, i⟩))]⟩
def saidBy (cond : Option Aff) (ts : List Term) : List Said := (⟨cond, [], ts⟩, 0, 0) :: match ts with
  | [_, ⟨_, _, [f]⟩] => if ts = [⟨1, [], [f, f]⟩, ⟨-1, [], [f]⟩] then [(⟨cond, [], [one f]⟩, 0, 1)] else []
  | _ => []
def spans (pub : Public) (debts : List Debt) : List ((ℕ × ℕ) × ℤ × ℤ) := (debts.filterMap fun | .among _ _ V top => some (V, top) | _ => none).eraseDups.filterMap fun q =>
  pub[q.1]?.map fun f => let l := (List.range (q.2 + 1)).map (f [·]); (q, l.foldl min (f [0]), l.foldl max (f [0]))
/-- The product of the entry less each value. -/
def roots (f : Factor) : List ℤ → List Term
  | [] => [⟨1, [], []⟩]
  | x :: l => (roots f l).flatMap fun t => [⟨t.coef, [], f :: t.fs⟩, ⟨-x * t.coef, [], t.fs⟩]
def rooted (pub : Public) (a : ℕ) (shape : List ℕ) (V top : ℕ) : Option Eqn :=
  if top < 10 then pub[V]?.map fun f => ⟨none, [], roots (leaf a (shape.mapIdx fun i n => ⟨n, i⟩)) ((List.range (top + 1)).map (f [·]))⟩ else none
def said (pub : Public) (R : Props) : List Said := let sp := spans pub R.debts
  (R.claims.flatMap fun c => if c.pending = [] then saidBy none c.terms else []) ++
  (R.debts.filterMap fun | .among a s V top => (rooted pub a s V top).map (·, 0, 0) | .within a s lo hi => if s = [0] ∧ lo = 0 ∧ hi = 1 then some (⟨none, [], roots (leaf a [⟨0, 0⟩]) [0, 1]⟩, 0, 0) else none | _ => none : List Said) ++
  R.debts.filterMap fun | .within a s lo hi => some (boxed a s, lo, hi) | .among a s V top => (sp.lookup (V, top)).map (boxed a s, ·) | _ => none
abbrev Use := ℕ × List (Var × Aff)
def taken (hyps : Array Said) (u : Use) : Option Eqn := hyps[u.1]?.bind fun h => if h.2 = (0, 0) then if u.2 = [] then some h.1 else h.1.inst u.2 else none
def Eqn.asDef (q : Eqn) : Option (ℕ × Eqn) := match q.terms with
  | ⟨1, [], [(.leaf id, args)]⟩ :: ts => some (id, ⟨q.cond, args, ts.map Term.neg⟩)
  | _ => none
def Eqn.key (q : Eqn) : UInt64 := q.terms.foldl (fun h t => mix h (hashT t)) 5
def Eqn.under (h g : Eqn) : Bool := h.cond = none ∨ h.cond = g.cond
def alike (m : ℕ) (g h : List Term) : Bool := let a := (g.headD ⟨0, [], []⟩).coef; let b := (h.headD ⟨0, [], []⟩).coef
  b % m ≠ 0 ∧ List.Forall₂ (fun s t : Term => s.bound = t.bound ∧ s.fs = t.fs ∧ (s.coef * b - t.coef * a) % m = 0) g h
/-- Untrusted: definitions down to the committed words, shorter ones that these imply, the others by levels, the equations to keep, and where to look. -/
structure Route where
  chain : List (List Use) := []
  derived : List (ℕ × Eqn) := []
  levels : List (List Use) := []
  pool : List Use := []
  ranges : Eqn → List Use := fun _ => []
  word : Option Use := none
  absorb : List Use := []
  under : List (Use × Factor) := []
  again : List (Use × Factor) := []
  say : ℕ → String := toString
structure Scene where
  hyps : Array Said
  (first defs : Defs)
  pool : Std.HashMap UInt64 (List Eqn)
  route : Route
  index : Thunk (Std.HashMap ℕ (List Eqn))
/-- Untrusted: it also cuts a bound axis down to the values that a tie can reach. -/
def Guide.trimming (G : Guide) : Guide := { G with act D c t := G.act D c t <|> t.fs.findSome? fun
  | (.tie 0, [x, y]) => [(x, y), (y, x)].findSome? fun (l, r) => r.ms.findSome? fun (w, v) =>
    let n := (t.vars.map (·.name)).foldl max (2 ^ 50) + 1; let cut k := some (Act.axis v (.cut ⟨k - 1, n⟩ ⟨v.top - k, n + 1⟩)); let high := (l.most - r.c) / w; let low := (l.c + w * v.top - r.most + w - 1) / w
    if v ∉ t.bound ∨ w = 0 ∨ l.most < r.c then none else if high < v.top then cut (high + 1) else if 0 < low ∧ low ≤ v.top then cut low else none
  | _ => none }
/-- The same terms, with equal factors and axes held once. -/
def snugOne {α : Type} [DecidableEq α] (key : α → UInt64) (seen : Std.HashMap UInt64 α) (x : α) : α × Std.HashMap UInt64 α := let k := key x
  match seen[k]? with | some y => (if y = x then y else x, seen) | none => (x, seen.insert k x)
def snugAll {α : Type} [DecidableEq α] (key : α → UInt64) : List α → Std.HashMap UInt64 α → List α × Std.HashMap UInt64 α
  | [], seen => ([], seen)
  | x :: l, seen => let a := snugOne key seen x; let b := snugAll key l a.2; (a.1 :: b.1, b.2)
def snugTerms : List Term → List Term → Std.HashMap UInt64 Factor → Std.HashMap UInt64 (List Var) → List Term
  | [], acc, _, _ => acc.reverse
  | t :: l, acc, fs, vs => let a := snugAll hashF t.fs fs; let b := snugOne (·.foldl (fun h v => mix h (hashV v)) 3) vs t.bound; snugTerms l (⟨t.coef, b.1, a.1⟩ :: acc) a.2 b.2
def Eqn.snug (q : Eqn) : Eqn := if q.terms.length < 16 then q else { q with terms := snugTerms q.terms [] {} {} }
theorem Eqn.snug_eq (q : Eqn) : q.snug = q := by
  have a {α : Type} [DecidableEq α] (key : α → UInt64) seen x : (snugOne key seen x).1 = x := by unfold snugOne; dsimp only; split; split; assumption; rfl; rfl
  have b {α : Type} [DecidableEq α] (key : α → UInt64) l seen : (snugAll key l seen).1 = l := by induction l generalizing seen <;> simp [snugAll, *]
  have c l acc fs vs : snugTerms l acc fs vs = acc.reverse ++ l := by induction l generalizing acc fs vs <;> simp [snugTerms, *]
  simp [snug, c]
variable (G : Guide) (m : ℕ)
def learn (hyps : Array Said) (D : Defs) (us : List Use) : Defs :=
  D.addAll (par (fun u => ((taken hyps u).bind Eqn.asDef).toList.flatMap fun q => [(q.1, q.2.opened G m D), q]) us).flatten
def learnLean (hyps : Array Said) (D : Defs) (us : List Use) : Defs :=
  D.addAll (par (fun u => ((taken hyps u).bind Eqn.asDef).toList.flatMap fun q => [(q.1, (q.2.opened G m D).snug), q]) us).flatten
@[csimp] theorem learn_eq : @learn = @learnLean := by funext; simp only [learn, learnLean, Eqn.snug_eq]
/-- Times 1 - g. -/
def Eqn.off (q : Eqn) (g : Factor) : Option Eqn := let c : Term := ⟨-1, [], [g]⟩; if ∀ t ∈ q.terms, ∀ v ∈ c.vars, v ∉ t.bound then some ⟨q.cond, [], q.terms ++ q.terms.map c.inside⟩ else none
/-- A leaf that is its own product with a factor. -/
def Eqn.absorbing (q : Eqn) : Option (ℕ × Eqn) := match q.terms with
  | [⟨_, _, [(.leaf id, args)]⟩, ⟨_, _, [x, y]⟩] | [⟨_, _, [x, y]⟩, ⟨_, _, [(.leaf id, args)]⟩] => let d : Eqn := ⟨q.cond, args, [⟨1, [], [(.leaf id, args), if x = (.leaf id, args) then y else x]⟩]⟩
    if alike m ((d.diff id).settle G m).terms (q.settle G m).terms then some (id, d) else none
  | _ => none
def scene (hyps : Array Said) (D : Defs) (laid named : List (ℕ × Eqn)) (r : Route) : Scene :=
  let first := r.chain.foldl (learn G m hyps) (D.addAll laid)
  let good := (par (fun q => if (((q.2.diff q.1).opened G m first).opened G.trimming m first).terms = [] then some q else none) r.derived).filterMap id
  let defs := r.levels.foldl (learn G m hyps) (D.addAll (named ++ good))
  let defs := defs.addAll (r.absorb.filterMap fun u => (taken hyps u).bind fun q => (q.even G m defs).absorbing G m)
  let more (defs : Defs) (l : List (Use × Factor)) := defs.addAll (par (fun u => ((taken hyps u.1).bind (·.off u.2)).bind fun q => (q.even G m defs).absorbing G m) l).reduceOption
  let defs := more (more defs r.under) r.again
  let pool := (par (fun u => (taken hyps u).map (·.even G m defs)) r.pool).filterMap id
  ⟨hyps, first, defs, pool.foldl (fun P h => P.insert h.key (h :: P.getD h.key [])) {}, r,
    .mk fun _ => pool.foldl (fun P h => (ids h.terms).eraseDups.foldl (fun P i => P.insert i (h :: P.getD i [])) P) {}⟩
def sceneLean (hyps : Array Said) (D : Defs) (laid named : List (ℕ × Eqn)) (r : Route) : Scene :=
  let first := r.chain.foldl (learn G m hyps) (D.addAll laid)
  let good := (par (fun q => if (((q.2.diff q.1).opened G m first).opened G.trimming m first).terms = [] then some q else none) r.derived).filterMap id
  let defs := r.levels.foldl (learn G m hyps) (D.addAll (named ++ good))
  let defs := defs.addAll (par (fun u => (taken hyps u).bind fun q => (q.even G m defs).absorbing G m) r.absorb).reduceOption
  let more (defs : Defs) (l : List (Use × Factor)) := defs.addAll (par (fun u => ((taken hyps u.1).bind (·.off u.2)).bind fun q => (q.even G m defs).absorbing G m) l).reduceOption
  let defs := more (more defs r.under) r.again
  let pool := (par (fun u => (taken hyps u).map (·.even G m defs |>.snug)) r.pool).filterMap id
  ⟨hyps, first, defs, pool.foldl (fun P h => P.insert h.key (h :: P.getD h.key [])) {}, r,
    .mk fun _ => pool.foldl (fun P h => (ids h.terms).eraseDups.foldl (fun P i => P.insert i (h :: P.getD i [])) P) {}⟩
@[csimp] theorem scene_eq : @scene = @sceneLean := by funext; simp only [scene, sceneLean, Eqn.snug_eq, par_eq, List.reduceOption, List.filterMap_map, Function.id_comp]
namespace Scene
variable (S : Scene)
def near (g : Eqn) : String := let keys := Std.HashSet.ofList (g.terms.map hashT); let is := (ids g.terms).eraseDups
  let score (h : Eqn) : ℕ := 1000 * h.terms.countP (keys.contains <| hashT ·) + (ids h.terms).eraseDups.countP (· ∈ is) * 10
  match (is.flatMap fun i => (S.index.get.getD i []).take 25).foldl (fun (b : ℕ × Option Eqn) h => let s := score h; if b.1 < s then (s, some h) else b) (0, none) with
  | (_, some h) => let b := (h.terms.find? (keys.contains <| hashT ·)).getD ⟨1, [], []⟩; let a := (g.terms.find? (·.fs = b.fs)).getD ⟨1, [], []⟩
    let off (x y : Eqn) (a b : ℤ) : Eqn := let c := Std.HashMap.ofList (y.terms.map fun u => (hashT u, u.coef)); { x with terms := x.terms.filter fun t => !(c.get? (hashT t)).any fun u => (t.coef * b - u * a) % m = 0 }
    let sign (t : Term) := (t.coef.natAbs, (ids [t]).mergeSort)
    let off (x y : Eqn) (a b : ℤ) : Eqn := let o := off x y a b; let s := Std.HashSet.ofList (y.terms.map sign); let l := o.terms.filter fun t => !s.contains (sign t); if l = [] then o else { o with terms := l }
    s!"{g.terms.length} terms on {is.map S.route.say}; the nearest in the file has {h.terms.length} (scales {a.coef}, {b.coef}).\n    Only here: {showE S.route.say (off g h a.coef b.coef)}\n    Only in the file: {showE S.route.say (off h g b.coef a.coef)}"
  | _ => showE S.route.say g
/-- Untrusted: a free axis is cut where a shorter bound one is tied to an aligned run of it. -/
def lanes (g : Eqn) : Option Cuts := (g.terms.findSome? fun t => t.fs.findSome? fun
    | (.tie 0, [x, y]) => [(x, y), (y, x)].findSome? fun | (⟨0, [(1, v)]⟩, ⟨c, [(1, u)]⟩) => if v ∉ t.bound ∧ u ∈ t.bound ∧ u.top < v.top ∧ u.top + 1 ∣ v.top + 1 ∧ u.top + 1 ∣ c then some (v, u.top) else none | _ => none
    | _ => none).map fun (v, k) => (g.cond.toList.flatMap (·.vars) ++ g.terms.flatMap (·.free)).eraseDups.map fun u => (u, if u = v then [⟨(v.top + 1) / (k + 1) - 1, 2 ^ 47⟩, ⟨k, 2 ^ 47 + 1⟩] else [u])
def found (g : Eqn) : Bool := g.terms = [] ∨ (S.pool.getD g.key []).any fun h => h.under g ∧ alike m g.terms h.terms
def zero (g : Eqn) : List String := let g := g.even G m S.defs
  need (S.found m g || ((lanes g).bind g.cut).any fun u => S.found m (u.even G m S.defs)) fun _ => "no such rule: " ++ S.near m g
/-- A sum whose tie leaves one summand at most is 0 or that summand. -/
def sole (g : Eqn) (vs : List Var) (a b : Aff) : Bool := let ws := (a.ms.mergeSort fun x y => y.1 ≤ x.1).map (·.2)
  vs.Nodup ∧ vs ⊆ ws ∧ a.same (radix ws) ∧ ∀ v ∈ vs, v ∉ b.vars ∧ ∀ c ∈ g.cond, v ∉ c.vars
def peel (g : Eqn) (vs : List Var) (fs : List Factor) (a b : Aff) (f : Factor) : Option Eqn := let us := vs.filter (· ∈ a.vars)
  if us ≠ [] ∧ sole g us a b ∧ ∀ v ∈ vs, v ∉ b.vars then some ⟨g.cond, [], [⟨1, vs.filter (· ∉ a.vars), fs.erase f⟩]⟩ else none
def peeled (g : Eqn) (lo hi : ℤ) : Eqn := match g.terms with
  | [⟨1, vs, fs⟩] => if lo ≤ 0 ∧ 0 ≤ hi then (fs.findSome? fun f => match f with | (.tie 0, [a, b]) => (peel g vs fs a b f).or (peel g vs fs b a f) | _ => none).getD g else g
  | _ => g
def ranged (g : Eqn) (lo hi : ℤ) : List String := let g := g.opened G m S.defs
  let q := peeled g lo hi
  need ([g, if q.terms = g.terms then q else q.opened G m S.defs].any fun g => (S.route.ranges g).any fun u => S.hyps[u.1]?.any fun h => lo ≤ h.2.1 ∧ h.2.2 ≤ hi ∧ [false, true].any fun k => ((if k then h.1.even G m S.defs else h.1).inst u.2).any fun x => let same (x : Eqn) : Bool := x.under g ∧ x.terms = g.terms
      same x || g.terms.any (·.bound ≠ []) && same (x.opened G m S.defs))
    fun _ => s!"no range {lo} .. {hi}, found {(S.route.ranges g).filterMap (S.hyps[·.1]?.map (·.2))}: " ++ showE S.route.say g
/-- The word is d. -/
def word (w : List Term) (d : ℕ) : List String := let h := (S.route.word.bind (taken S.hyps)).getD ⟨none, [], []⟩
  need (h.cond = none ∧ (Eqn.opened G m S.first ⟨none, [], ⟨-d, [], []⟩ :: w ++ h.terms.map Term.neg⟩).terms = []) fun _ => "the branch's word"
end Scene

/-! ## Entry rules -/
abbrev Form := ℤ × List (ℕ × ℤ)
def Form.val (b : ℕ → ℤ) (f : Form) : ℤ := f.1 + (f.2.map fun q => q.2 * b q.1).sum
def Form.lo (f : Form) : ℤ := f.1 + (f.2.map (min 0 ·.2)).sum
def Form.hi (f : Form) : ℤ := f.1 + (f.2.map (max 0 ·.2)).sum
def Form.size (f : Form) : ℤ := max f.hi (-f.lo)
def Form.set (j : ℕ) (x : ℤ) (f : Form) : Form := (f.1 + x * ((f.2.filter (·.1 = j)).map (·.2)).sum, f.2.filter (·.1 ≠ j))
def Form.never (f : Form) : Bool := 0 < f.lo ∨ f.hi < 0
def Form.has (f : Form) (j : ℕ) : Bool := f.2.any (·.1 = j)
/-- Untrusted: the plane to split on. -/
def pivot (known : List (Form × Form)) (f g : Form) : Option ℕ :=
  let forced (a b : Form) := if a.never ∧ (b.lo = 0 ∨ b.hi = 0) then (b.2.find? fun q => f.has q.1 ∨ g.has q.1).map (·.1) else none
  let top (a : Form) := (a.2.foldl (fun (b : Option (ℕ × ℤ)) q => if b.all (|·.2| < |q.2|) then some q else b) none).map (·.1)
  (known.findSome? fun q => forced q.1 q.2 <|> forced q.2 q.1) <|> (f.2.find? (g.has ·.1)).map (·.1) <|> (if g.lo < 0 ∧ 0 < g.hi then top g else top f <|> top g) <|>
    [true, false].findSome? fun sure : Bool => known.findSome? fun q => [q, q.swap].findSome? fun q => if q.1.never ∧ (sure → q.2.lo = 0 ∨ q.2.hi = 0) then top q.2 else none
/-- On bits that make the known products 0, the product isn't negative. -/
def nonneg : ℕ → List (Form × Form) → Form → Form → Bool
  | 0, _, _, _ => false
  | n + 1, known, f, g => 0 ≤ f.lo ∧ (0 ≤ g.lo ∨ f.hi ≤ 0) ∨ g.hi ≤ 0 ∧ (f.hi ≤ 0 ∨ 0 ≤ g.lo) ∨ f.2 = g.2 ∧ |f.1 - g.1| ≤ 1 ∨ known.any (fun q => q.1.never ∧ q.2.never) ∨
      (pivot known f g).any fun j => ([1, 0] : List ℤ).all fun x => nonneg n (known.map fun q => (q.1.set j x, q.2.set j x)) (f.set j x) (g.set j x)
def lowest (q : Form × Form) : ℤ := min (min (q.1.lo * q.2.lo) (q.1.lo * q.2.hi)) (min (q.1.hi * q.2.lo) (q.1.hi * q.2.hi))
def Form.off (g f : Form) : Form := (f.1, f.2.filter (!g.has ·.1))
/-- The same for a sum of products. Planes whose sum is 0 drop out at once. -/
def nonnegs : ℕ → List (Form × Form) → List (Form × Form) → Bool
  | n, known, [q] => nonneg n known q.1 q.2
  | 0, _, _ => false
  | n + 1, known, l => 0 ≤ (l.map lowest).sum || known.any (fun q => q.1.never ∧ q.2.never) || match known.find? fun q => q.2.1 = 0 ∧ q.2.2 ≠ [] ∧ q.1.never ∧ ∀ x ∈ q.2.2, 0 < x.2 with
    | some g => nonnegs n (known.map (Prod.map g.2.off g.2.off)) (l.map (Prod.map g.2.off g.2.off))
    | none => ((l.filter (lowest · < 0) ++ l).findSome? fun q => pivot known q.1 q.2).any fun j => ([1, 0] : List ℤ).all fun x => nonnegs n (known.map fun q => (q.1.set j x, q.2.set j x)) (l.map fun q => (q.1.set j x, q.2.set j x))
/-- The same for one product, where a sum of products is known to be 0 too. -/
def nonnegBy : ℕ → List (Form × Form) → List (Form × Form) → Form → Form → Bool
  | 0, _, _, _, _ => false
  | n + 1, known, zero, f, g => nonneg 1 known f g || 0 < (zero.map lowest).sum || (pivot known f g).any fun j => ([1, 0] : List ℤ).all fun x =>
      nonnegBy n (known.map fun q => (q.1.set j x, q.2.set j x)) (zero.map fun q => (q.1.set j x, q.2.set j x)) (f.set j x) (g.set j x)
/-- A plane of an entry of a table. -/
structure Spot where
  (X : ℕ) (a b row lane : Aff) (plane : Var)
  /-- Untrusted: further claims to show first. -/
  first : List Claim := []
  /-- Leading factors of each term, whose product is a bit. -/
  live : List Factor := []
def Spot.strip (s : Spot) (ts : List Term) : Option (List Term) := ts.mapM fun t => if t.bound = [] ∧ t.fs.Perm (s.live ++ t.fs.diff s.live) then some { t with fs := t.fs.diff s.live } else none
def Spot.at (s : Spot) (k : Aff) : Factor := (.leaf s.X, [s.a, s.b, k.add s.row, s.lane])
def Spot.form (s : Spot) : List Term → Option Form
  | [] => some (0, [])
  | t :: ts => (form s ts).bind fun f => if t.bound = [] ∧ t.fs = [] then some (t.coef + f.1, f.2) else
      let k := ((t.fs.headD (.tie 0, [])).2.getD 2 (num 0)).c - s.row.c; if t.bound = [] ∧ t.fs = [s.at (num k)] ∧ k ≤ s.plane.top then some (f.1, (k, t.coef) :: f.2) else none
def Scene.linear (S : Scene) (s : Spot) (f : Factor) : Option Form := s.form (collect m ((grow G S.defs none 400 [] (one f)).map tidy))
/-- The total of a rule over all entries is 0 and no entry is negative, so each is 0. Gives the rule's products. -/
def Scene.entry (S : Scene) (s : Spot) (total : ℕ) (goal : List Term) (ps : List (Var × Aff)) (known : List (Form × Form)) (zero : List (Form × Form) := []) : Option (List (Form × Form)) :=
  ((taken S.hyps (total, [])).bind (·.inst ps)).bind fun t => (Eqn.inst ps ⟨none, [], goal⟩).bind fun q => let u := t.terms.headD ⟨0, [], []⟩
    ((s.strip q.terms).bind <| List.mapM fun t : Term => match t with | ⟨1, [], [f, g]⟩ => (S.linear G m s f).bind fun a => (S.linear G m s g).map (a, ·) | _ => none : Option (List (Form × Form))).filter fun l =>
      t.cond = none ∧ t.terms = q.terms.map (Term.inside ⟨u.coef, u.bound, []⟩) ∧ u.coef % m ≠ 0 ∧ volume (tops u.bound) * (l.map fun x => x.1.size * x.2.size).sum < m ∧
      if zero ≠ [] then ∀ q ∈ l, nonnegBy 300 known zero q.1 q.2 else let go (all : Bool) := nonnegs 300 ((known.filter fun q => all ∨ q.1.2 = q.2.2).map fun q => if q.1.1 < 0 then q.swap else q) l; go (l.length = 1 || !go false)
/-- A stack of forms has bits. -/
def Scene.binary (S : Scene) (s : Spot) (goal : List Term) (known : List (Form × Form)) : Bool := match s.strip goal with
  | some [_, ⟨_, _, [(_, _ :: _ :: ⟨_, [(_, r)]⟩ :: _)]⟩] => (List.range (r.top + 1)).all fun k => (Eqn.inst [(r, num k)] ⟨none, [], goal⟩).any fun q => match s.strip q.terms with
    | some [⟨1, [], [f, g]⟩, ⟨-1, [], [h]⟩] => f = h ∧ g = h ∧ (S.linear G m s h).any fun a => nonneg 300 known a (1 - a.1, a.2.map fun x => (x.1, -x.2))
    | _ => false
  | _ => false
/-- Rule by rule, if need be with the first sum, and then the rules that are sums, and forms that are bits. -/
def Scene.entries (S : Scene) (s : Spot) (total : ℕ) (goal : List Term) (r : Var) (sums : List Claim) : List ℕ → List (Form × Form) → List String
  | [], known => sums.zipIdx.flatMap fun c => need ((S.entry G m s (total + 1 + c.2) c.1.terms [] known).isSome ∨ S.binary G m s c.1.terms known) fun _ => s!"sum {c.2} of {S.route.say s.X}"
  | k :: ks, known => match S.entry G m s total goal [(r, num k)] known <|> (sums.head?.bind fun c => S.entry G m s (total + 1) c.terms [] known).bind (S.entry G m s total goal [(r, num k)] known ·) with
    | some [q] => entries S s total goal r sums ks (q :: known)
    | _ => [s!"entry rule {k} of {S.route.say s.X} has no total, isn't on forms, or may be negative or wrap"]
def lawFaults (pub : Public) (D : Defs) (L : Law) (r : Route) (how : Option (Spot × ℕ × Var)) : List String :=
  let S := scene G m (said pub L.needs).toArray D [] [] r
  need (L.gives.debts = [] ∧ L.gives.names = []) (fun _ => "a law gives debts") ++ match how, how.elim [] (·.1.first) ++ L.gives.claims with
    | some (s, total, v), c :: sums => need (s.plane ∉ varsOf [s.at (num 0)]) (fun _ => "plane") ++ S.ranged G m ⟨none, [], [one (s.at (var s.plane))]⟩ 0 1 ++ (if s.live = [] then [] else S.ranged G m ⟨none, [], [⟨1, [], s.live⟩]⟩ 0 1) ++
        S.entries G m s total c.terms v sums (List.range (v.top + 1)) []
    | _, all => all.flatMap fun c => if byValues pub c.terms (· % m = 0) then [] else let z := S.zero G m ⟨none, [], c.terms⟩; if z = [] then [] else
        let o := Eqn.opened G m S.defs ⟨none, [], c.terms⟩; let v := ((o.terms.flatMap Term.free).find? (·.top < 32)).getD ⟨0, 0⟩
        if (parAll (fun k => (o.sub (subBy [(v, num k)])).any fun u => byDeep pub (u.opened G m S.defs).terms (· % m = 0)) (List.range (v.top + 1))).all id then [] else z
end KL.Even
