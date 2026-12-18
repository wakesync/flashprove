-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeLateFind.lean: hints for the check on long numbers. Untrusted. -/
import KL.BridgeLateBack
import KL.BridgeFind
namespace KL.Bridge
open _root_.KL.Even Spec Std

def mention (X : Exacts) : Rules := { zero := X.zero.map (·.ex) ++ X.sized.map (·.1.ex) ++ X.limbs.map fun q => .leaf ⟨.long, q.1, q.2.1⟩ q.2.2, within := X.limbs.map fun q => (⟨.weight, q.1, q.2.1⟩, q.2.2 ++ [.on [limb]], 0, 0) }
def mentions (b : Late) : Rules × Rules × Rules := let sets := Rules.all (b.sets.map known)
  (b.once ++ sets, b.rules ++ b.exact.plain ++ mention b.exact.exact, sets ++ .all (b.plates.flatMap fun t => [t.loose.plain, t.more.plain, mention t.loose.exact, mention t.more.exact]) ++
    { zero := b.bounds.flatMap fun q => (((usesOf q.needs).filter (·.1.key.endsWith "#weight")).take 1).map fun x => .leaf x.1 x.2
      bits := b.tabs.flatMap fun t => ((usesOf t.own).filterMap fun q => match q.2 with | .num k :: l => if q.1 = t.cell.table ∨ q.1.kind ≠ .cell then none else some (⟨q.1, l⟩, k + 1) | _ => none).reverse.take 1 })
def lateNaming (N : Naming) (b : Late) : Naming :=
  { N with axes := (limb, "limb") :: N.axes ++ ((b.plates.head?.elim [] (·.cell.ixs)).zip ["<p", "<c", "<slot", "lane"]).filterMap fun | (.on [v], s) => some (v, s) | _ => none }
def lateLayout (l : List Laid) (bs : List (Naming × Late)) : Layout := named l (bs.map fun (N, b) => (lateNaming N b, [(mentions b).1, (mentions b).2.1]))
/-- The long tensors that stand alone in a sum, with their points. -/
def summands (k : ℕ) : Ex → List (Nm × ℕ)
  | .leaf n _ => [(n, k)] | .add a b => summands k a ++ summands k b | .mul (.num c) a => summands (k - c.natAbs.log2) a | _ => []
def points (l : List Dy) : HashMap Nm ℕ := let all := l.map fun a => summands a.point a.ex
  ((l.zip all).flatMap (fun q => match q.1.ex with | .add (.leaf ..) _ | .add (.mul (.num _) (.leaf ..)) _ => q.2.take 1 | _ => []) ++ all.flatten).foldl (fun h q => h.insertIfNew q.1 q.2) {}
def spansOf (l : List (Said × ℕ)) (g : Eqn) : List Use := match g.terms with
  | [⟨c, [], [(.leaf i, a)]⟩] => l.filterMap fun q => match q.1.1.terms with
    | [⟨k, [], [(.leaf j, b)]⟩] => if i = j ∧ (c = 1 ↔ k = 1) then match fit b a with | .yes ps => some (q.2, ps) | _ => none else none | _ => none
  | _ => []
def lateHints (m : ℕ) (once batch : Given) (keys : List String) (bs : List (Naming × Late)) (fast : Bool := true) : Hints × Hints × LateHints × List String :=
  let bs : List (Naming × Late × Rules × Rules × Rules) := bs.map fun (N, b) => (lateNaming N b, b, mentions b); let mid (k : ℕ) := 2 ^ 32 + 2 ^ 31 + 4096 * k
  let charts : List (ℕ × Law × Chart × List ℕ) := batch.part.laws.zipIdx.filterMap fun q => match q.1.gives.debts with | [.single t outer] => some (q.2, q.1, t, outer) | _ => none
  let tabs := HashSet.ofList (bs.flatMap (·.2.1.tabs.flatMap fun t => (usesOf t.own).map (·.1.key)))
  let batch : Given := { batch with named := batch.named.map fun x => match x.within.bind (charts.lookup ·) with
    | some c => if tabs.contains x.name ∧ batch.part.tables.any (fun t => x.within = some t.T ∧ (x.id = t.T ∨ x.id ∈ ids t.rules.flatten)) then x else { x with within := x.within.map (mid · + c.2.1.T), name := if x.name.startsWith "scan_" then x.name.replace "/factor" "/given" else x.name, id := if ["given", "d/factor", "x/factor", "e/factor", "factor0", "factor1"].any (x.name.endsWith ·) then x.id else mid (x.within.getD 0) + x.id }
    | none => x }
  let (h₁, e₁) := hints once [] (bs.map fun (N, b, R) => (N, b.onceData, [], R.1, R.2.1))
  let (h₂, e₂) := hints batch keys (bs.map fun (N, b, R) => (N, b.data, b.tabs, R.2.1, R.1 ++ R.2.2))
  let read : List Term := ((batch.part.rules ++ batch.part.laws.map (·.gives) ++ batch.part.laws.map (·.needs)).flatMap fun R => (extents R.debts).flatMap (·.terms)) ++ charts.flatMap fun (k, L, t, outer) => (extents L.needs.debts).flatMap (·.terms) ++
    (([t.own, t.loose, t.more].flatMap (·.exact.flatMap (·.terms))) ++ t.outs.flatten).map (.reid (wide (seated (mid k) t outer)))
  let seen : HashMap ℕ ℕ := read.foldl (fun h t => t.fs.foldl (fun h f => match f.1 with | .leaf i => h.insert i (f.2.dropLast.getLastD (num 0)).c | _ => h) h) {}
  let limbs (i : ℕ) := seen.getD (8 * i + 2) 0; let pub := publicOf batch.part batch.data
  let longs : List (ℕ × Datum) := batch.data.filterMap fun q => match q.2 with
    | .dense a => if seen.contains (8 * q.1 + 2) then let n := limbs q.1; some (lim + q.1, Datum.dense (.ofFn (n := a.size / n) fun i => (List.range n).foldr (fun j s => a.getD (n * i + j) 0 + 2 ^ 64 * s) 0)) else none
    | _ => none
  let (defs, known') := dataDefs ⟨{ batch.part with data := batch.part.data ++ batch.part.data.map fun q => (lim + q.1, q.2.dropLast) }, batch.data.filter (seen.contains <| 8 * ·.1) ++ longs, []⟩
  let atoms := HashSet.ofList ((batch.named.filter (·.kind = "table")).map (·.id) ++ (batch.part.data ++ batch.part.own).flatMap fun q => [q.1, lim + q.1])
  let fs : List (Naming × Late × Found × View × HashMap Nm ℕ) := bs.mapIdx fun d (N, b, R) => (N, b, found batch d N b.data (R.2.1 :: (R.1 ++ R.2.2) :: b.tabs.map (·.own)), h₂.views d,
    points (b.exact.exact.zero ++ b.plates.flatMap (fun t => t.loose.exact.zero ++ t.more.exact.zero)))
  let views (d : ℕ) (T : Option ℕ) (R : Rules) : List Nm × List Entry × List Entry := match fs[d]? with
  | none => ([], [], [])
  | some (N, _, f, _, pts) =>
    let used := (HashSet.ofList ((usesOf R).map (·.1))).toList
    let all : List Entry := used.filterMap fun n => ((T.bind (f.line · n)).bind (placed N · n (f.us.getD n [])) <|> f.entries[n]?).map (·.1) <|>
      if n.key.endsWith "#weight" then f.entries[(⟨.weight, n.layer, (n.key.dropEnd 7).toString⟩ : Nm)]?.map ({ ·.1 with n }) else none
    (used.filter (·.kind ≠ .data), all.filter (·.n.kind ≠ .long), (all.filter (·.n.kind = .long)).map fun x => match x.body with
      | [⟨_, _, [(.leaf i, args)]⟩] => { x with body := [one (.leaf (lim + i), args.dropLast.dropLast) (2 ^ (pts.getD x.n 0 - (args.getLastD (num 0)).c))] } | _ => x)
  let way (d : ℕ) (hyps : List Said) (es : List Entry) : Route := let mine := HashSet.ofList (es.flatMap (ids ·.body)); let say := fs[d]?.elim toString (·.2.2.2.1.route.say)
    let copies := es.flatMap fun x => if x.n.key.endsWith "copies" then ids x.body else []
    route hyps false (fun i => atoms.contains i ∨ mine.contains i) [] none [] (fun i => if lim ≤ i ∧ i < far then "long " ++ say (i - lim) else say i) false fun q => q.terms.length = 1 ∧ (ids q.terms).any (· ∈ copies)
  let mains : List (View × ℕ × List (UInt64 × Block × List ℕ × List (ℕ ⊕ ℕ) × List ℕ)) := fs.mapIdx fun d (_, b, _, v, _) => let hyps := cleared limbs none (extents (batch.part.rules.getD d {}).debts) ++ alikeLeaves (said pub (batch.part.rules.getD d {})); let (used, small, long) := views d none (mention b.exact.exact)
    let r := way d hyps (small ++ long); let N := h₂.names d
    let kept (i : ℕ) : Bool := if i < far then pub.contains (i % lim) ∨ (batch.part.data.lookup i).isSome else N.all[i - far]?.any fun n => n.kind = .data ∨ (b.longData.lookup n).isSome
    ((⟨long, used, [], r, {}⟩ : View), d, if fast then grouped N kept [] hyps.toArray ⟨long ++ v.cells, used, [], { r with derived := v.route.derived }, {}⟩ none [] { zero := b.exact.exact.zero.map (·.ex) } else [])
  let (blocks, copies) := share (mains.map (·.2))
  let berths : List (Law × Berth) := charts.filterMap fun (k, L, t, outer) => let T := mid k + t.T; fs.zipIdx.findSome? fun ((N, b, f, _), d) => b.plates.zipIdx.findSome? fun ((pl : Plate), j) => do
    let x ← f.line T pl.cell.table; let raw ← batch.named.find? (·.id = T); let (_, cs) ← placed N x pl.cell.table [.on [⟨pl.width - 1, far⟩] :: pl.cell.ixs]; let g i := byWeight (x.args.getD i (num 0))
    let (used, small, long) := views d T (pl.loose.plain ++ pl.more.plain ++ mention pl.loose.exact ++ mention pl.more.exact)
    let routes := [false, true].map fun s => let hyps := chartSaid pub limbs L.needs (mid k) t outer s; (way d hyps.1 small, way d hyps.2 (small ++ long))
    let cuts := (raw.axes.zip x.axes).tail.map fun q => (q.1.2, if q.2.2.top = 0 then [] else [q.2.2])
    let content (l : Option (List Term)) : ℤ := (Eqn.opened guide 0 (Defs.addAll {} defs) ⟨none, [], l.getD []⟩).terms.foldl (Int.gcd · ·.coef) 0
    let scale (i : ℕ) := (content (pl.outs[i]?.bind (lower 0 (h₂.names d) ·.ex [])), content ((clear limbs ((t.outs.getD i []).map (.reid (wide (seated (mid k) t outer))))).map (·.2)))
    pure (f := Option) (L, (⟨⟨d, j, { cells := small, used }, cs.map fun c : Var × List Var => (c.1, radix c.2), g 0, g 1, g 2, g 3⟩, mid k, { cells := long, used }, fun s => routes.getD s.toNat ({}, {}), (·, cuts), scale⟩ : Berth))
  let formats (L : Law) : Option (ℕ × List ℕ × View × Route) := let is := L.needs.ids ++ L.gives.ids; fs.zipIdx.findSome? fun ((_, b, f, v, _), d) =>
    let sets : List ((Among × ℕ) × Entry) := b.sets.zipIdx.filterMap fun q => (f.entries[(⟨.weight, q.1.layer, q.1.key⟩ : Nm)]?.filter fun x => ids x.1.body ⊆ is).map (q, ·.1)
    if sets = [] then none else let hyps := said pub L.needs; let N := h₂.names d; let R := Rules.all (sets.map (known ·.1.1))
      let word := (batch.word d).map (·.id); let way (more : List ℕ) := route hyps true atoms.contains (sets.flatMap (ids ·.2.body) ++ more) word [] v.route.say; let r := way []
      some (d, sets.map (·.1.2), { used := sets.map (·.2.n), route := { way word.toList with levels := [], pool := [] } }, { r with
        derived := sets.filterMap fun q => match q.2.body with | [⟨_, _, [(.leaf i, args)]⟩] => some (i, ⟨none, args, [one (.leaf (far + N.number q.2.n), q.2.groups.map radix)]⟩) | _ => none
        pool := (List.range R.zero.length).map (hyps.length + 1 + ·, []), ranges := let A : Stage := ⟨guide, m, N, [], [], [], d, {}, {}, [], #[], {}⟩; spansOf ((A.stated R ++ sets.flatMap (A.short ·.1.1)).zipIdx hyps.length) })
  let bounds (L : Law) : Option (ℕ × ℕ × View × (List Said → Bool → Route)) := if .format ∈ L.needs.debts then none else fs.zipIdx.findSome? fun ((_, b, f, v, _), d) => b.bounds.zipIdx.findSome? fun (q, j) =>
    if q.gives.within.all fun x => f.entries[x.1]?.any (ids ·.1.body ⊆ L.gives.ids) then
      let hyps := said pub L.needs; let (used, small, _) := views d none (q.needs ++ q.gives); let mine := HashSet.ofList (small.flatMap (ids ·.body))
      let r := route hyps true (fun i => atoms.contains i ∨ mine.contains i) [] none [] v.route.say
      some (d, j, { cells := small, used, route := r }, fun all ranged => if ranged then { say := r.say, ranges := spansOf (all.zipIdx.drop hyps.length) }
        else { r with pool := (List.range q.gives.zero.length).map (hyps.length + 1 + ·, []) }) else none
  let data : List (List (ℕ × Eqn)) := fs.mapIdx fun d (_, b, f, _) => defs ++ List.flatten (parAll (fun q : Nm × List ℕ × (List ℕ → ℤ) => let a := fill q.2.2 q.2.1 #[]
    let scaled : Option (ℕ × ℕ × List ℕ) := (List.range (if q.1.kind = .long then 140 else 1)).findSome? fun k => if a.all (· % 2 ^ k = 0) then known'[denseKey (a.map (· / 2 ^ k))]?.map (k, ·) else none
    (scaled.elim (denseDefs q.2.1 a) fun x => let e := reshaped q.2.1 x.2.1 x.2.2; [{ e with terms := e.terms.map fun t => { t with coef := 2 ^ x.1 } }]).map (far + (h₂.names d).number q.1, ·)) ((b.data ++ b.longData).filter (f.us.contains ·.1)))
  let vs := (mains.mapIdx fun d q => slim q.1 (copies.getD d {}) far).toArray
  (if fast then h₁.shared once [] (bs.map fun b => ([], b.2.1.once)) else h₁, if fast then h₂.shared batch keys (bs.map fun b => (b.2.1.tabs, (plainly b.2.1).rules)) else h₂,
    { wholes d := ⟨limbs, data.getD d [], blocks.map fun q => if q.1 = d then q.2 else ⟨none, [], [], {}, #[]⟩⟩, views := (vs.getD · {}), berths L := (berths.lookup L).getD (({} : LateHints).berths L), formats L := (formats L).getD (9, [], {}, {}), bounds },
    e₁ ++ e₂.filter fun e => bs.all (·.2.1.longData.all fun q => ¬ e.startsWith s!"{q.1.layer}:{q.1.key} "))
/-- Hints for the way back in one program, from those for the way there. X has all that is owed as its rules. -/
def lateBacks (m : ℕ) (X : Given) (H : Hints) (K : LateHints) (rules : ℕ → Rules × Exacts × List Among) (d : ℕ) : LateBack :=
  let n := (K.wholes d).limbs; let v := K.views d; let N := H.names d; let (_, E, sets) := rules d; let xs := extents (X.part.rules.getD d {}).debts
  let head (ts : List Term) := match ts with | ⟨1, [], [(.leaf i, as)]⟩ :: _ => if i % 8 = 2 then some (i / 8, as) else none | _ => none
  let masks := HashSet.ofList (X.named.filterMap fun x => if x.name.endsWith "/masked" then some x.id else none)
  let lets : HashMap ℕ (Forge × Eqn) := xs.foldl (fun h x => ((head x.terms).bind fun (i, as) => (clear n x.terms).bind fun q => (Eqn.asDef ⟨none, [], q.2⟩).bind fun e =>
    let vs := as.dropLast.dropLast.mapIdx fun k a => (alone a).getD ⟨0, 2 ^ 46 + k⟩; let body := x.terms.tail.map Term.neg
    let g := (as.getLastD (num 0)).c; let base := digitBase 64 (n i) true
    if x.hi ≠ 0 then none else if spanned [] [] g body (-base) (2 ^ (64 * n i) - base) then some (if h[lim + i]?.any (fun o => let summed (ts : List Term) := ts.any fun | ⟨_, vs, _⟩ => vs ≠ []; ¬ masks.contains i ∧ (o.2.terms.length = e.2.terms.length ∧ summed o.2.terms ∧ (ids e.2.terms).length < (ids o.2.terms).length) ∨ ¬ (X.named.any fun x => x.id = i ∧ x.name.endsWith "/masked") ∧ (ids body).length ≤ 1 ∧ body.length ≤ 1 ∧ ¬ summed body ∧ 1 < (ids o.2.terms).length) then h else h.insert (lim + i) (.long ⟨i, vs, n i, g, body⟩, e.2))
    else ((head body).filter fun b => b.2 = as ∧ body.length = 1).map fun b => h.insertIfNew (lim + i) (.copy i b.1 vs, e.2)).getD h) {}
  let depths := lets.keys.foldl (depth (lets.map fun _ q => (0, q.2))) {}; let weights := HashSet.ofList (X.weights d)
  let longs := v.cells.filterMap fun x => match x.body with | [⟨_, _, [(.leaf i, as)]⟩] => some (x, i, as) | _ => none
  let given := longs.filterMap fun (x, i, as) => if lets.contains i ∨ weights.contains (i - lim) then none else some (Forge.named ⟨i - lim, as.map byWeight, [one (.leaf (far + N.number x.n), x.groups.map radix)]⟩)
  let forges := given ++ (depths.toList.mergeSort (·.2 ≤ ·.2)).filterMap (lets[·.1]?.map (·.1)); let first := E.zero.length + E.limbs.length + E.sized.length
  let letIds := HashSet.ofList (lets.values.flatMap fun q => ids q.2.terms)
  let back := backs X m H (rules · |>.1) d; let cells := HashSet.ofList (back.view.cells.flatMap (ids ·.body))
  let same := ((alikeLeaves (back.makes.flatMap Make.said)).zipIdx.filter fun q => (ids q.1.1.terms).any letIds.contains ∧ ¬ cells.contains ((ids q.1.1.terms).headD 0)).map (·.2)
  let place : HashMap ℕ ℕ := .ofList (forges.mapIdx fun k f => (lim + f.id, first + 2 * k)); let named := HashSet.ofList (longs.map (·.2.1))
  let levels {α : Type} (l : List (ℕ × α)) := (l.foldl (fun (a : Array (List α)) q => a.modify q.1 (q.2 :: ·)) (.replicate (l.foldl (max · ·.1) 0 + 1) [])).toList
  let rec left : Ex → Option Nm | .add a _ => left a | .leaf k _ => some k | .mul (.num _) (.leaf k _) => some k | _ => none
  let rule : HashMap Nm ℕ := (E.zero.map (·.ex) ++ E.limbs.map spelled).zipIdx.foldl (fun h q => match q.1 with | .add (.leaf k _) _ | .add (.mul (.num _) (.leaf k _)) _ => h.insertIfNew k q.2 | .add (.add a _) _ => (left a).elim h fun k => if k.key.endsWith "/total" then h.insertIfNew k q.2 else h | _ => h) {}
  let rungs := longs.filterMap fun (x, i, as) => rule[x.n]?.bind fun r => let e : Eqn := ⟨none, x.groups.map radix, x.body⟩
    if weights.contains (i - lim) then some (0, (⟨far + N.number x.n, e, r, .inr (i - lim, as.mapIdx fun k a => ⟨a.most, 2 ^ 46 + k⟩), []⟩ : Rung)) else depths[i]?.map (· + 1, ⟨far + N.number x.n, e, r, .inl (place.getD i 0), match (E.zero[r]?.map (·.ex) : Option Ex) with
      | some (.add (.leaf _ l) _) | some (.add (.mul _ (.leaf _ l)) _) => if x.n.key ≠ "scan_margins/scan_margin/distance" then [] else (l.zip x.groups).filterMap fun | (.on [v], g) => some (v, radix (g.map fun u => ⟨u.top, 2 ^ 45 + u.name⟩)) | _ => none
      | _ => []⟩)
  let used := HashSet.ofList (rungs.map (·.2.rule)); let at' : HashMap Nm ℕ := .ofList (sets.mapIdx fun k q => (⟨.weight, q.layer, q.key⟩, k))
  { back with
    forges, rungs := levels rungs, pool := ((List.range E.zero.length).filter (¬ used.contains ·)).map (·, []), same ts := place.getD ((ids ts).headD 0) 0
    long := { v with route := { say := v.route.say, levels := given.map (fun f => (place.getD (lim + f.id) 0 + 1, [])) :: same.map (first + 2 * forges.length + ·, []) :: levels (depths.toList.filterMap fun q => if named.contains q.1 then none else some (q.2, place.getD q.1 0, [])) } }
    ranges l := let all : HashMap ℕ (List (Said × ℕ)) := l.zipIdx.foldl (fun h q => h.alter ((ids q.1.1.terms).headD 0) (q :: ·.getD [])) {}; { say := v.route.say, ranges g := spansOf (all.getD ((ids g.terms).headD 0) []) g }
    rows g := match g.terms with
      | [⟨_, _, [(.leaf i, as)]⟩] => (do let k ← at'[← N.all[i - far]?]?; match fit ((← sets[k]?).ixs.map affOf) as.dropLast with | .yes ps => some (k, ps) | _ => none).getD (0, [])
      | _ => (0, []) }
/-- All hints for lateTotalFaults. The programs have all that is owed as their rules. -/
def lateTotalHints (m slots : ℕ) (once batch : Given) (keys : List String) (bs : List (Naming × Late × Rules × Both)) : Hints × Hints × LateHints × (ℕ → LateBack) × (ℕ → LateBack) :=
  let bs := bs.map fun (N, b, R, more) => (N, { b with rules := b.rules ++ R, exact := .all [b.exact, more] }); let (h₁, h₂, K, _) := lateHints m once batch keys bs false
  (h₁, h₂, K, lateBacks m once h₁ {} (bs[·]?.elim ({}, {}, []) fun q => (q.2.once, {}, q.2.sets)), lateBacks m batch h₂ K (bs[·]?.elim ({}, {}, []) fun q => (q.2.rules ++ q.2.exact.plain ++ holder slots, q.2.exact.exact, [])))
end KL.Bridge
