-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeFind.lean: hints for the check of a file's rules. Untrusted: nothing rests on what it gives. -/
import KL.BridgeBack
import KL.EvenGuide
import KL.Parse
namespace KL.Bridge
open _root_.KL.Even Spec Parse Std

instance : Hashable Nm := ⟨fun n => mixHash (hash n.key) (hash n.layer)⟩
instance : Text String := ⟨fun s => let i := skip s.a s.pos; let j := stop s.a i; .ok (text s.a i j) { s with pos := j }, id⟩
structure Named where
  branch : ℕ
  within : Option ℕ
  (kind name : String)
  id : ℕ
  axes : List (String × Var)
  args : List Aff
structure Given where
  part : KL.Part
  data : List (ℕ × Datum)
  named : List Named
/-- A committed tensor under the planner's name. -/
structure Laid where
  branch : ℕ
  (kind name : String)
  axes : List (String × Var)
  body : List Term
set_option linter.unusedVariables false in
text_of Laid Named Kind Nm Entry Layout
partial def untilEnd {α : Type} [Text α] (acc : List α) : P (List α) := fun s => if byte s.a (skip s.a s.pos) = 0 then .ok acc.reverse s else (do untilEnd ((← Text.get) :: acc) : P _) s
def readAll (α : Type) [Text α] (a : ByteArray) : List α := match untilEnd [] { a } with | .ok x _ => x | .error .. => []
def readNamed := readAll Named
def readLaid := readAll Laid

def uses : Ex → List (Nm × List Ix) → List (Nm × List Ix)
  | .leaf n ixs, l => if l.head?.any (·.1 = n) && (match ixs with | .num _ :: _ => true | _ => false) then l else (n, ixs) :: l
  | .add a b, l | .mul a b, l => uses a (uses b l) | .sum _ a, l => uses a l | _, l => l
def usesOf (R : Rules) : List (Nm × List Ix) := R.bits.map (fun q => (q.1.table, .on [⟨q.2 - 1, far⟩] :: q.1.ixs)) ++ R.within.map (fun q => (q.1, q.2.1)) ++ R.zero.foldr uses []
def matching (pat s : String) : Bool := if pat.endsWith "%" then pat.toList.dropLast.isPrefixOf s.toList else if pat.endsWith "*" ∨ pat.endsWith "?" then let a := pat.toList.dropLast; a.isPrefixOf s.toList ∧ (s.toList.drop a.length).all Char.isDigit else pat = s
/-- For each axis of the use, its run of the leaf's. -/
def runs (N : Naming) (x : Named) : List Var → List Var → Option Cuts
  | [], left => if left.all (·.top = 0) then some [] else none
  | v :: vs, left => let pats := (if v.name = far then ["plane"] else (["card", "slot", "span", "pos"][v.name]?).toList) ++ (N.axes.filter (·.1 = v)).map (·.2) ++ [""]
    pats.findSome? fun pat : String => let r : List Var := ((((pat.replace "<" "").splitOn " ").flatMap fun w => if w = "card" then ["card", "side", "c"] else [w]).flatMap fun w =>
        (sortBy (fun a b => a.1 ≤ b.1) (x.axes.filter fun a => matching w a.1 ∧ (w = a.1 ∨ a.1 ≠ "c"))).map (·.2)).filter fun u => (u.top ≠ 0 ∨ v.name = far) ∧ u ∈ left
      if volume (tops r) == v.top + 1 || pat.startsWith "<" then (runs N x vs (left.filter (· ∉ r))).map ((v, r) :: ·) else none
def Named.fresh (x : Named) : Named := let new := x.axes.mapIdx fun i a => (a.2, (⟨a.2.top, if a.1 = "plane" ∧ x.kind = "table" then far else 2 ^ 44 + i⟩ : Var))
  let first := x.axes.findIdx (·.1 = "c")
  { x with axes := x.axes.mapIdx fun i a => (if a.1 = "side" ∧ (i + 1 ≠ first ∨ first = x.axes.length) then "side'" else a.1, (new.lookup a.2).getD a.2)
           args := x.args.map fun a => tidyA (a.sub fun v => let u := (new.lookup v).getD v; if u.top = 0 ∧ u.name ≠ far then num 0 else var u) }
/-- A pass's part has its first slots in its name. -/
def Named.parted (x : Named) : Named := let cut (s : String) := match s.splitOn "+" with | [a, k] => (a, [k]) | _ => (s, [])
  let ks := (cut x.name).2 ++ (sortBy (fun a b => a.1 ≥ b.1) (x.axes.map (cut ·.1))).flatMap (·.2)
  if ks = [] then x else { x with name := s!"{(cut x.name).1}@{ks.headD "0"}@{ks.getD 1 "0"}", axes := x.axes.map fun a => ((cut a.1).1, a.2) }
def placed (N : Naming) (x : Named) (n : Nm) (us : List (List Ix)) : Option (Entry × Cuts) := us.findSome? fun ixs => (ixs.mapM (fun | Ix.on vs => some vs | _ => none : Ix → Option (List Var))).bind fun gs : List (List Var) =>
  (runs { N with axes := N.axes.map fun a : Var × String => (a.1, if a.2 = "side" then "side'" else a.2) } x gs.flatten (x.axes.map (·.2))).map fun cs => (⟨n, gs.map (·.flatMap cs.run), [one (.leaf x.id, x.args)]⟩, cs)
def byWeight (a : Aff) : List Var := (sortBy (fun x y => y.1 < x.1 ∨ y.1 = x.1 ∧ (x.2.name ≠ far)) a.ms).map (·.2)
/-- A branch's tensors in one file. A weight that it lacks may be made of others, by a rule that begins with it. -/
structure Found where
  names : Names
  us : HashMap Nm (List (List Ix))
  line : Option ℕ → Nm → Option Named
  entries : HashMap Nm (Entry × Cuts)
def found (X : Given) (d : ℕ) (N : Naming) (data : Data) (R : List Rules) : Found :=
  let us : HashMap Nm (List (List Ix)) := (R.flatMap usesOf).foldl (fun h q => let l := h.getD q.1 []; if l.length < 9 then h.insert q.1 (if q.2.all (fun | .on _ => true | _ => false) ∧ l.all (·.map affOf ≠ q.2.map affOf) then l ++ [q.2] else l) else h) (.ofList (data.map (·.1, [])))
  let all := us.keys.toArray; let number : HashMap Nm ℕ := .ofList all.toList.zipIdx
  let tables := HashSet.ofList (R.flatMap fun R => R.bits.map (·.1.table))
  let lines : HashMap (String × Option ℕ) (List Named) := (X.named.filter (·.branch = d)).foldr (fun x h => let x := { x.parted with name := x.parted.name.replace "keyed_" "" }; let k := (x.kind.replace "advice" "stored" ++ x.name, x.within); h.insert k (x.fresh :: h.getD k [])) {}
  let line (w : Option ℕ) (n : Nm) : Option Named :=
    let kind := match n.kind with | .weight => "weight" | .guard => "guard" | .long => "long" | _ => if tables.contains n then "table" else "stored"
    let look (q : String × ℕ) := (lines.getD (kind ++ (q.1.splitOn "#").headD "", w) [])[if w = none then q.2 else 0]?
    (lines.getD (s!"stored@{n.layer}:{n.key}", w) []).head? <|> (N.name n).bind look <|> look (s!"layer{n.layer}/{n.key}", 0) <|> look (n.key, n.layer) <|> ((N.name n).filter (·.2 = 1)).bind (look ⟨·.1, 0⟩)
  let names : Names := ⟨all, (number.getD · 0)⟩; let entries := us.filterMap fun n l => (line none n).bind (placed N · n l)
  let made := (R.flatMap (·.zero)).filterMap fun | .add (.leaf n ixs) b => if (n.kind = .weight ∨ n.key.startsWith "view/") ∧ ¬ entries.contains n ∧ n ∉ b.names ∧ (n.key = "mask/head_byte*" → b.names.all (·.key = "mask/head_byte")) then some (n, ixs, b) else none | _ => none
  let seat := X.data.findSome? fun | (i, .pick a) => if X.part.data.lookup i = some [4095, 4095] ∧ a.getD 0 0 ≠ a.getD 1 0 then some (i, [4095, 4095]) else none | _ => none
  let entries := seat.elim entries fun (i, s) => let vs := s.mapIdx fun k n => (⟨n, 2 ^ 44 + k⟩ : Var); entries.insert ⟨.data, 0, "deal/seat"⟩ (⟨⟨.data, 0, "deal/seat"⟩, vs.map ([·]), [one (leaf i vs)]⟩, [])
  ⟨names, us, line, (let made := made.mergeSort (·.2.2.names.length ≤ ·.2.2.names.length); made ++ made).foldl (fun E (n, ixs, b) => if E.contains n ∨ b.names.any (¬ E.contains ·) then E else (lower prime.toNat names (-b) []).elim E fun ts =>
    let q := Eqn.opened guide prime.toNat (Defs.addAll {} (b.names.filterMap (E[·]?.map fun x => (far + names.number x.1.n, ⟨none, x.1.groups.map radix, x.1.body⟩)))) ⟨none, ixs.map affOf, ts⟩
    E.insert n (⟨n, q.head.map byWeight, q.terms⟩, [])) entries⟩

def stacked (d : Eqn) : Option Var := match d.head, d.terms with | [_, _, r, _, _], [_, ⟨_, [], [(_, [r'])]⟩] => if r = r' then alone r else none | _, _ => none
partial def depth (defs : HashMap ℕ (ℕ × Eqn)) (seen : HashMap ℕ ℕ) (i : ℕ) : HashMap ℕ ℕ := if seen.contains i then seen else match defs[i]? with
  | none => seen
  | some d => let is := ids d.2.terms; let seen := is.foldl (depth defs) (seen.insert i 0); seen.insert i (is.foldl (fun n j => max n ((seen[j]?.map (· + 1)).getD 0)) 0)
def route (hyps : List Said) (last : Bool) (atom : ℕ → Bool) (weights : List ℕ) (word : Option ℕ) (derived : List (ℕ × Eqn)) (say : ℕ → String) (views := false) (wins : Eqn → Bool := fun _ => false) : Route :=
  let ws := HashSet.ofList weights
  let zs := hyps.zipIdx.filter (·.1.2 = (0, 0))
  let copy (i : ℕ) (d : Eqn) : Bool := d.terms.length = 1 ∧ 1 < (ids d.terms).length ∧ (ids d.terms).all (· ∈ ws) ∧ i ∉ ws
  let defs : HashMap ℕ (ℕ × Eqn) := zs.foldl (fun h q => match q.1.1.asDef with
    | some (i, d) => if atom i ∨ i ∈ ids d.terms ∨ (d.head.any fun a => a.c ≠ 0 ∨ a.ms = [] ∧ i < 2 ^ 33 ∧ ¬ (copy i d ∨ 8 < d.head.length ∧ d.terms.map (·.fs.map (·.2)) = [[d.head]])) ∨ (¬ last ∧ h.contains i ∧ ¬ wins d) ∨ (views ∧ h[i]?.any fun o => o.2.terms.countP (·.fs ≠ []) = 1 ∧ (ids o.2.terms).countP atom = 2 ∧ o.2.terms.all (·.fs.length % 3 = 0)) ∨ ids d.terms = [] ∧ i ∈ ws ∨ h[i]?.any (copy i ·.2) then h else h.insert i (q.2, d) | none => h) {}
  let chain := weights.foldl (depth defs) {}; let all := defs.keys.foldl (depth defs) chain
  let spread (k : ℕ) : Option Var → List Use | none => [(k, [])] | some r => (List.range (r.top + 1)).map fun j => (k, [(r, num j)])
  let levels (l : List (ℕ × ℕ)) := (l.foldl (fun (a : Array (List Use)) q => match defs[q.1]? with | some d => a.modify q.2 (spread d.1 (stacked d.2) ++ ·) | none => a)
    (Array.replicate (l.foldl (max · ·.2) 0 + 1) [])).toList
  let taken := HashSet.ofList (defs.values.map (·.1))
  let spans : HashMap ℕ (List (ℕ × List Aff)) := hyps.zipIdx.foldl (fun h q => match q.1.1.terms with
    | [⟨1, [], [(.leaf i, a)]⟩] => h.insert i ((q.2, a) :: h.getD i []) | _ => h) {}
  let view (p : ℕ → Bool) (i : ℕ) : Bool := i ∉ ws ∧ defs[i]?.any fun d => ids d.2.terms ≠ [] ∧ (ids d.2.terms).all p
  let absorb := zs.filterMap fun q => match q.1.1.terms with
      | [⟨c, [], [(.leaf i, a)]⟩, ⟨c', [], [f, g]⟩] | [⟨c, [], [f, g]⟩, ⟨c', [], [(.leaf i, a)]⟩] => if (.leaf i, a) ∈ [f, g] ∧ (f ≠ g ∧ a.any (·.ms ≠ []) ∨ c.natAbs = c'.natAbs) ∧ ((c * c - 2 ^ 80 * c' * c') * (c' * c' - 2 ^ 80 * c * c)) % prime ≠ 0 ∧ (i ∈ ws ∨ atom i ∧ f.1 ≠ g.1) then some (q.2, i, (ids [⟨1, [], [if f = (.leaf i, a) then g else f]⟩]).headD i) else none | _ => none
  let absorb := (absorb.foldl (fun (r : List Use × HashSet (ℕ × ℕ)) q => if q.2.1 ≠ q.2.2 ∧ r.2.contains q.2.swap then r else ((q.1, []) :: r.1, r.2.insert q.2)) ([], {})).1.reverse
  { chain := levels chain.toList, derived, absorb
    under := if absorb = [] then [] else zs.flatMap fun q => match q.1.1.asDef with
      | some (i, d@⟨some _, _, t :: _⟩) => if atom i ∧ i ∉ ids d.terms then (t.fs.filter fun f => f.2.length = 1 ∧ d.terms.all (f ∈ ·.fs)).map ((q.2, []), ·) else [] | _ => []
    levels := levels (all.toList.filter fun q => ¬ chain.contains q.1 ∨ view (fun i => i ∈ ws ∨ view (· ∈ ws) i) q.1), say
    pool := zs.flatMap fun q => if taken.contains q.2 ∨ (saidBy none q.1.1.terms).length = 2 ∧ (ids q.1.1.terms).all (· < 2 ^ 33) then [] else spread q.2 <| match q.1.1.terms with
      | [⟨_, _, [(.leaf f, [_, _, r, _, _]), _]⟩] | [⟨_, _, [(_, [_]), (.leaf f, [_, _, r, _, _]), _]⟩] => if (defs[f]?.bind (stacked ·.2)).isSome then alone r else none
      | [⟨1, [_], [(_, [r, _]), (_, [_, _, _, _])]⟩, ⟨-1, [], [(_, [_, _, _, _])]⟩] => alone r | _ => none
    ranges g := match g.terms with
      | [⟨1, [], [(.leaf i, a)]⟩] => (spans.getD i []).filterMap fun q => match fit q.2 a with | .yes ps => some (q.1, ps) | _ => none
      | _ => []
    word := (zs.find? fun q => ids q.1.1.terms = word.toList ∧ word.isSome).map fun q => (q.2, q.1.1.free.map fun v => (v, var ⟨v.top, 2 ^ 44⟩)) }

/-- The named leaves under a leaf. -/
partial def under (defs : HashMap ℕ (List ℕ)) (stop : ℕ → Bool) (seen : List ℕ) (i : ℕ) : List ℕ :=
  if i ∈ seen then seen else if stop i then i :: seen else (defs.getD i []).foldl (under defs stop) (i :: seen)
/-- Advice takes its name from the weights that its rule reads. -/
def Given.advised (X : Given) (spec : ℕ → Option (Naming × Rules) := fun _ => none) : Given := { X with named := (X.part.rules.mapIdx fun d R => let mine := X.named.filter (·.branch = d)
  let ends : HashMap ℕ Named := .ofList ((mine.filter fun x => x.kind = "weight" ∨ x.kind = "advice").map fun x => (x.id, x))
  let number (x : Named) := (x.name.drop 6).toString.toNat?.getD 0
  if ¬ mine.any (·.kind = "advice") then mine else
  let defs : HashMap ℕ (List ℕ) := .ofList (R.claims.filterMap fun c => ((Eqn.asDef ⟨none, [], c.terms⟩).filter fun q => (X.part.data.lookup q.1).isNone).map fun q => (q.1, (ids q.2.terms).eraseDups))
  let defs := R.claims.foldl (fun h c => match Eqn.asDef ⟨none, [], c.terms⟩ with
    | some (i, ⟨_, _, [t]⟩) => if 1 < t.fs.length ∧ ¬ ends.contains i ∧ (ids [t]).all (ends[·]?.any (·.kind = "weight")) then h.insert i (ids [t]) else h | _ => h) defs
  let read := R.claims.map fun c => ((ids c.terms).foldl (under defs ends.contains) []).filterMap (ends[·]?.filter (¬ ·.name.startsWith "mask/" ∨ (Eqn.asDef ⟨none, [], c.terms⟩).isNone))
  let rules : HashMap ℕ (List Named) := read.foldl (fun h l => match sortBy (fun a b => number b ≤ number a) (l.filter (·.kind = "advice")) with
    | a :: _ => if l.length > 1 then h.insertIfNew a.id (l.filter (·.id ≠ a.id)) else h | _ => h) {}
  let sign (own : Bool) (l : List String) := toString own :: sortBy (· ≤ ·) (if l.all (·.startsWith "mask/") then l else l.filter (¬ ·.startsWith "mask/")).eraseDups
  let more : HashMap ℕ Named := .ofList (mine.map fun x => (x.id, x))
  let seen : HashMap ℕ (List String) := ((R.claims.filter fun c => (Eqn.asDef ⟨none, [], c.terms⟩).all fun q => more.contains q.1 ∨ ¬ defs.contains q.1).map fun c => ((ids c.terms).foldl (under defs more.contains) []).filterMap (more[·]?)).foldl (fun h l => let w := (l.filter (·.kind ≠ "advice")).map (·.name)
    let top := (sortBy (fun a b => number b ≤ number a) (l.filter (·.kind = "advice"))).head?.map (·.id)
    if w = [] then h else (l.filter (·.kind = "advice")).foldl (fun h a => if rules.contains a.id ∧ top ≠ some a.id then h else h.insertIfNew a.id (sign (rules.contains a.id) w)) h) {}
  let names := HashSet.ofList (mine.map (·.name))
  let wanted : HashMap (List String) (List String) := (spec d).elim {} fun (N, S) =>
    let name (n : Nm) := let l := ((N.name n).map (·.1)).toList ++ [s!"layer{n.layer}/{n.key}", n.key]; ((l.takeWhile (!·.startsWith "advice/")).find? names.contains).getD (l.headD "")
    let made : HashMap Nm (List Nm) := .ofList (S.zero.filterMap fun | .add (.leaf n _) b => if n.kind = .weight ∧ ¬ names.contains (name n) ∧ n ∉ b.names then some (n, b.names) else none | _ => none)
    let all := S.zero.map fun a => ((uses a []).flatMap fun q => made.getD q.1 [q.1]).eraseDups
    let all := let (a, b) := all.partition (·.any (·.key.endsWith "/copy")); a ++ b
    let new (n : Nm) : Bool := n.kind = .cell ∧ ¬ names.contains (name n)
    let owners := HashSet.ofList (all.filterMap fun l => (l.filter new).getLast?.filter (!·.key.endsWith "fix/hot"))
    (all.foldl (fun (r : HashMap (List String) (List String) × HashSet Nm) l => (l.filter new).foldl (fun r n => if r.2.contains n ∨ owners.contains n ∧ (l.filter new).getLast? ≠ some n then r else
      let k := sign (owners.contains n) ((l.filter fun n => n.kind ≠ .data ∧ ¬ new n).map name); if k.length = 1 then r else (r.1.insert k (r.1.getD k [] ++ [s!"@{n.layer}:{n.key}"]), r.2.insert n)) r) ({}, {})).1
  let shaped (x : Named) : Option String := let a := x.axes.map (·.1); let key := if a.head? ≠ some "limb1" then "" else if a.getLast? = some "source" then "group/heard" else if a.tail.all (matching "group*") then "group/hot" else if a.tail.all (matching "d*") then "width/live" else ""
    if (spec d).any (·.2.within.any (·.1.key = key)) then some key else none
  let placed : HashMap String (Array ℕ) := .ofList (["group/heard"].map fun key => (key, (spec d).elim #[] fun (_, S) => ((S.within.filter (·.1.key = key)).map (·.1.layer)).toArray))
  let floors := (spec d).elim [] fun (_, S) => (S.within.filter fun q => q.1.key ∈ ["far/floor", "budget"] ∨ q.1.key.startsWith "spec/most").map fun q => s!"@{q.1.layer}:{q.1.key}"
  let floor : HashMap ℕ String := .ofList (((sortBy (fun a b => number b ≤ number a) (mine.filter (·.kind = "advice"))).map (·.id)).zip floors.reverse)
  (mine.foldl (fun (r : List Named × HashMap ℕ String × HashMap String ℕ × HashMap (List String) (List String)) x => if x.kind ≠ "advice" then (x :: r.1, r.2) else if let some n := floor[x.id]? then ({ x with name := n } :: r.1, r.2) else
    if let some key := shaped x then let k := r.2.2.1.getD key 0; ({ x with name := s!"@{(placed.getD key #[]).getD k k}:{key}" } :: r.1, r.2.1, r.2.2.1.insert key (k + 1), r.2.2.2) else
    let base := (sortBy (· ≤ ·) ((rules.getD x.id []).map fun y => r.2.1.getD y.id y.name)).headD ""; let k := r.2.2.1.getD base 0; let s := seen.getD x.id []; let left := r.2.2.2.getD s []
    ({ x with name := left.headD s!"{base}/limbs{k}" } :: r.1, r.2.1.insert x.id base, r.2.2.1.insert base (k + 1), r.2.2.2.insert s left.tail)) ([], {}, {}, wanted)).1.reverse).flatten }

/-! Public data -/
def vars (shape : List ℕ) : List Var := shape.mapIdx fun i n => ⟨n, i⟩
def listing (a : Aff) (c : ℤ) (l : List (ℤ × ℕ)) : List Term := (if c = 0 then [] else [⟨c, [], []⟩]) ++ l.filterMap fun q => if q.1 = c then none else some (one (.tie 0, [a, num q.2]) (q.1 - c))
def denseDefs (shape : List ℕ) (a : Array ℤ) : List Eqn :=
  let n := shape.headD 0 + 1
  if shape = [29] ∨ shape = [251] ∨ shape.length = 1 ∧ a.size ≤ 1024 ∧ a.back? = some (2 ^ (a.size - 1)) then [⟨none, (vars shape).map var, listing (radix (vars shape)) 0 a.toList.zipIdx⟩] else
  if 64 ≤ a.size ∧ a.contains (-1) ∧ a.all (·.natAbs = 1) then [] else
  if shape = [n - 1, n - 1] ∧ 2 < n ∧ a.size = n * n ∧ a.toList.zipIdx.all fun x => x.1 = if x.2 % (n + 1) = 0 then 1 else 0 then
    [⟨none, (vars shape).map var, [one (.tie 0, (vars shape).map var)]⟩] else let vs := vars shape; let c := if 2 * a.countP (· ≠ 0) < a.size then 0 else if a.size ≤ 2 * a.count (a.getD (a.size / 2 + 1) 0) then a.getD (a.size / 2 + 1) 0 else a.getD (a.size / 2) 0; let odd := a.countP (· ≠ c)
  (match vs with
    | [r, s] => if a.size ≤ 120000 ∧ s.top < 400 then (List.range (r.top + 1)).map fun k => ⟨none, [num k, var s], listing (var s) 0 (a.extract (k * (s.top + 1)) ((k + 1) * (s.top + 1))).toList.zipIdx⟩ else []
    | _ => []) ++
  if shape.length < 2 ∧ a.size ≤ 400 ∧ (odd ≠ 0 ∨ a.size < 4) ∨ a.size ≤ 256 ∧ odd ≠ 0 ∧ (shape.countP (· ≠ 0) < 3 ∨ 8 < odd ∨ a.toList.zipIdx.all fun x => x.1 = a.getD 1 0 ^ x.2) then [⟨none, vs.map var, listing (radix vs) 0 a.toList.zipIdx⟩]
  else if odd ≤ 8 ∨ odd ≤ 64 ∧ 1 < shape.length then [⟨none, vs.map var, listing (radix vs) c a.toList.zipIdx⟩] else []
def fill (f : List ℕ → ℤ) : List ℕ → Array ℤ → Array ℤ
  | [], a => a.push (f [])
  | n :: ns, a => (List.range (n + 1)).foldl (fun a i => fill (fun l => f (i :: l)) ns a) a
def denseKey (a : Array ℤ) : UInt64 := (a.foldl (fun (h : UInt64 × UInt64) x => (if x = 0 then h.1 else mix (mix h.1 h.2) (hash (x % 1000000000000000003)), h.2 + 1)) (a.size.toUInt64, 0)).1
def Datum.key (shape : List ℕ) : Datum → UInt64
  | .dense a => denseKey a
  | .pick a => let n := shape.getLastD 0 + 1; a.toList.zipIdx.foldl (fun h q => mix (mix h (q.2 * n + q.1).toUInt64) (hash (1 : ℤ))) (a.size * n).toUInt64
  | .digit .. => 0
/-- The same entries in another shape. -/
def reshaped (s : List ℕ) (id : ℕ) (t : List ℕ) : Eqn := let ends (s : List ℕ) := (List.range (s.length + 1)).map fun i => volume (s.drop i)
  let cuts := sortBy (· ≥ ·) (ends s ++ ends t).eraseDups; let atoms := (cuts.zip cuts.tail).mapIdx fun i q => (q.2, (⟨q.1 / q.2 - 1, i⟩ : Var))
  let args (s : List ℕ) := ((ends s).zip (ends s).tail).map fun q => radix ((atoms.filter fun a => q.2 ≤ a.1 ∧ a.1 < q.1).map (·.2))
  ⟨none, args s, [one (.leaf id, args t)]⟩
def dataDefs (X : Given) : List (ℕ × Eqn) × HashMap UInt64 (ℕ × List ℕ) := (X.data.filter fun q => !q.2 matches .digit ..).foldl (fun r q =>
  let s := (X.part.data.lookup q.1).getD []; let k := q.2.key s
  let own := match q.2, vars s with
    | .dense a, vs => match (if 30000 < a.size ∧ a.countP (· = 0) ≤ 128 then r.2[denseKey (a.map (1 - ·))]? else none) with
      | some x => [⟨none, vs.map var, [⟨1, [], []⟩, one (.leaf x.1, vs.map var) (-1)]⟩] | none => denseDefs s a
    | .pick a, [u, v] => let b := a.getD 1 0 - a.getD 0 0
      if a.toList.zipIdx.all fun x => x.1 = a.getD 0 0 + b * x.2 then [⟨none, [var u, var v], [one (.tie 0, [⟨a.getD 0 0, [(b, u)]⟩, var v])]⟩]
      else if a.size = 1024 ∧ a.toList.zipIdx.all fun x => x.1 + x.2 % 32 = a.getD 0 0 + x.2 / 32 then let i : Var := ⟨31, 2⟩; let j : Var := ⟨31, 3⟩
        [⟨none, [radix [i, j], var v], [one (.tie 0, [shift (a.getD 0 0) i, (var v).add (var j)])]⟩]
      else if volume s ≤ 256 then denseDefs s (fill (q.2.val s) s #[]) else []
    | _, _ => []
  ((own ++ (r.2[k]?.map fun x => reshaped s x.1 x.2).toList).map (q.1, ·) ++ r.1, (r.2.insertIfNew k (q.1, s)).insertIfNew (mix k (hash s)) (q.1, s))) ([], {})

abbrev Branches := List (Naming × Data × List Tab × Rules × Rules)
def Given.weights (X : Given) (d : ℕ) : List ℕ := (X.named.filter fun x => x.branch = d ∧ (x.kind = "weight" ∨ x.kind = "guard")).map (·.id)
def Given.word (X : Given) (d : ℕ) : Option Named := X.named.find? fun x => x.branch = d ∧ x.kind = "weight" ∧ x.name = "choice"
/-- Each branch comes with its names, data, tables and rules, and further rules that show the weights' axes. -/
def hints (X : Given) (keys : List String) (bs : Branches) : Hints × List String :=
  let X := X.advised (bs[·]?.map fun b => (b.1, b.2.2.2.1)); let pub := publicOf X.part X.data; let (lawData, known) := dataDefs X
  let stay := bs.flatMap fun b => b.2.1.filterMap fun q => if q.1.key ∈ ["link/powers", "link/size"] then known[denseKey (fill q.2.2 q.2.1 #[])]?.map (·.1) else none
  let lawData := lawData.filter (·.1 ∉ stay)
  let called : HashMap ℕ String := .ofList (X.named.map fun x => (x.id, x.name))
  let atoms := HashSet.ofList ((X.named.filter fun x => x.kind = "table" ∨ x.kind = "advice").map (·.id) ++ (X.part.data ++ X.part.own).map (·.1))
  let fs := (bs.mapIdx fun d b => (found X d b.1 b.2.1 (b.2.2.2.1 :: b.2.2.2.2 :: b.2.2.1.map (·.own)), X.weights d, (X.word d).map (·.id), b)).toArray
  let say (f : Names) (i : ℕ) := if i < far then s!"{called.getD i (if pub.contains i then "data" else "")}#{i}" else (f.all[i - far]?.map fun n => s!"UNPLACED {n.layer}:{n.key}").getD ""
  let view (d : ℕ) (hyps : List Said) (T : Option ℕ) (R : Rules) : View := fs[d]?.elim {} fun (f, ws, word, b) =>
    let used := (HashSet.ofList ((usesOf R).map (·.1))).toList
    let entry (n : Nm) := ((T.bind (f.line · n)).bind (placed b.1 · n (f.us.getD n [])) <|> f.entries[n]?).map (·.1)
    let read := HashSet.ofList (hyps.flatMap (ids ·.1.terms))
    let cells := (used.filter (·.kind = .cell)).filterMap entry; let mine := HashSet.ofList (cells.flatMap (ids ·.body))
    ⟨cells, used, if T = none then keys.zip (X.part.own.map (vars ·.2)) else [], route hyps (T = none) (fun i => atoms.contains i ∨ mine.contains i) (ws.filter read.contains) word
      ((used.filter fun n => n.kind = .weight ∨ n.kind = .guard).filterMap fun n => (entry n).map fun x => (far + f.names.number n, ⟨none, x.groups.map radix, x.body⟩)) (say f.names) true, {}⟩
  let seats : HashMap ℕ (ℕ × ℕ × Tab) := .ofList (fs.toList.zipIdx.flatMap fun q => q.1.2.2.2.2.2.1.zipIdx.flatMap fun t => ((q.1.1.line none t.1.cell.table).elim
    ((X.part.tables.filterMap (q.1.1.line ·.T t.1.cell.table)).filter fun x => (x.axes.lookup "plane").all (·.top + 1 = t.1.width)) ([·])).map (·.id, q.2, t.2, t.1))
  ({ names d := fs[d]?.elim ⟨#[], id ∘ Nm.layer⟩ (·.1.names), lawData
     data d := fs[d]?.elim [] fun (f, _, _, b) => (parAll (fun q => let a := fill q.2.2 q.2.1 #[]
       ((known[mix (denseKey a) (hash q.2.1)]? <|> known[denseKey a]?).elim (denseDefs q.2.1 a) fun x => [reshaped q.2.1 x.1 x.2]).map (far + f.names.number q.1, ·)) b.2.1).flatten
     views d := view d (said pub (X.part.rules.getD d {})) none (bs[d]?.elim {} (·.2.2.2.1))
     seats (t : Table) := let at' := some (tidyA (radix t.ps)); (do
       let (d, j, tb) ← seats[t.T]?; let f := (← fs[d]?).1; let x ← f.line none tb.cell.table <|> f.line t.T tb.cell.table
       let (_, cs) ← placed (← bs[d]?).1 x tb.cell.table [.on [⟨tb.width - 1, far⟩] :: tb.cell.ixs]; let g i := byWeight (x.args.getD i (num 0))
       pure (f := Option) (α := Seat) ⟨d, j, view d (said pub t.rests ++ t.rules.flatMap (saidBy at') ++ t.wholes.map fun w : List Term × ℤ × ℤ => (Eqn.mk at' [] w.1, w.2)) t.T tb.own, List.map (fun c : Var × List Var => (c.1, radix c.2)) cs, g 0, g 1, g 2, g 3⟩).getD
         ⟨9, 0, { route := { say := say ⟨#[], id ∘ Nm.layer⟩ } }, [], [], [], [], []⟩
     laws L := let hyps := said pub L.needs; ({ route hyps true (fun _ => false) [] none [] (say ⟨#[], id ∘ Nm.layer⟩) with pool := [] },
       let first := if L.gives.claims.any fun c => (saidBy none c.terms).length = 2 then match L.needs.claims.dropWhile fun c => !(c.terms matches [⟨1, [], _ :: _ :: _⟩]) with
         | a :: b@⟨_, [⟨1, [], [_, _]⟩, ⟨1, [], [_, _]⟩]⟩ :: _ => [a, b] | l => l.take 1
         else []
       match first ++ L.gives.claims, L.needs.claims.filter (1 < ·.terms.length) with
       | ⟨_, [⟨_, _, fs⟩]⟩ :: _, ⟨_, ⟨_, _, (.leaf X, _) :: _⟩ :: _⟩ :: ⟨_, [_, ⟨_, [k], _⟩, _]⟩ :: _ => do
         let [(_, [a, b, r, s, l]), _] := fs.drop (fs.length - 2) | none
         (alone r).map (⟨X, a, b, s.scale (k.top + 1), l, ⟨k.top, far⟩, first, fs.take (fs.length - 2)⟩, first.head?.elim (hyps.length - L.gives.claims.length) fun c => hyps.findIdx (·.1.terms = c.terms), ·)
       | _, _ => none) },
   fs.toList.flatMap fun (f, _, _, b) => ((HashSet.ofList ((usesOf b.2.2.2.1).map (·.1))).toList.filter fun n => n.kind ≠ .data ∧ n.kind ≠ .own ∧ ¬ f.entries.contains n).map fun n =>
     s!"{n.layer}:{n.key} " ++ (f.line none n).elim "isn't in the file" fun x => s!"has the axes {x.axes.map fun a => (a.1, a.2.top + 1)}, which no use fits: {(f.us.getD n []).head?.map (·.map (showA <| affOf ·))}")
/-! Blocks that layers share -/
partial def below (defs : HashMap ℕ (ℕ × List ℕ)) (seen : List ℕ × List ℕ) (i : ℕ) : List ℕ × List ℕ := if i ∈ seen.1 then seen else match defs[i]? with
  | none => (i :: seen.1, seen.2) | some d => d.2.foldl (below defs) (i :: seen.1, d.1 :: seen.2)
def shapeOf (f : Nm → UInt64) : Ex → UInt64
  | .num c => mix 1 (hash (c % 1000000000000000003)) | .tie a b => mix (hashA a) (hashA b) | .leaf n x => x.foldl (mix · <| hashA <| affOf ·) (f n)
  | .add a b => mix (mix 2 (shapeOf f a)) (shapeOf f b) | .mul a b => mix (mix 3 (shapeOf f a)) (shapeOf f b) | .sum v a => mix (hashV v) (shapeOf f a)
/-- A scene's rules in groups on the same leaves: a key of the shape, the block, its leaves in order, its sources, and the rules' numbers. -/
def grouped (N : Names) (kept : ℕ → Bool) (own : List (String × ℕ)) (hyps : Array Said) (v : View) (cond : Option Aff) (ps : List (Var × Aff)) (R : Rules) :
    List (UInt64 × Block × List ℕ × List (ℕ ⊕ ℕ) × List ℕ) :=
  let defs : HashMap ℕ (ℕ × List ℕ) := .ofList (v.route.levels.flatten.filterMap fun u => (hyps[u.1]?.bind (·.1.asDef)).map fun q => (q.1, u.1, (ids q.2.terms).eraseDups))
  let given : HashMap ℕ Eqn := .ofList (v.route.derived ++ v.cells.map (fun x => (far + N.number x.n, ⟨none, x.groups.map radix, x.body⟩)) ++
    v.own.filterMap fun q => (own.lookup q.1).map fun i => (far + N.number ⟨.own, 0, q.1⟩, ⟨none, q.2.map var, [one (leaf i q.2)]⟩))
  let drops := v.route.absorb.map fun u => let ts := (hyps[u.1]?.map (·.1.terms)).getD []; let i := (ids (ts.filter (·.fs.length = 1))).headD 0
    let c := (ids ts).eraseDups.foldl (below defs) ([], []); (i, u.1, c.1.filter (¬ defs.contains ·), c.2.reverse)
  let masks := HashSet.ofList (drops.flatMap fun q => if q.2.2.1 = [q.1] then [q.1] else q.2.2.1.filter (· ≠ q.1))
  let drops := drops ++ (v.route.under.map (·.1.1)).dedup.map fun k => let is := ids ((hyps[k]?.map (·.1.terms)).getD []); (is.headD 0, k, [], (is.eraseDups.foldl (below defs) ([], [])).2.reverse)
  let drops : HashMap ℕ (List (ℕ × List ℕ × List ℕ)) := drops.foldr (fun q h => h.insert q.1 (q.2 :: h.getD q.1 [])) {}
  let key (l : List ℕ) := (l.filter fun i => ¬ kept i ∧ ¬ defs.contains i ∧ ¬ masks.contains i).mergeSort
  let pool : HashMap (List ℕ) (List (ℕ × List ℕ)) := (v.route.pool.map (·.1)).dedup.foldr (fun k h => let c := (ids ((hyps[k]?.map (·.1.terms)).getD [])).eraseDups.foldl (below defs) ([], [])
    h.insert (key c.1) ((k, c.2.reverse) :: h.getD (key c.1) [])) {}
  let goals : HashMap (List ℕ) (List (Ex × ℕ × List ℕ)) := R.zero.zipIdx.foldr (fun a h => let ns := ((uses a.1 []).map (far + N.number ·.1)).eraseDups.filter given.contains
    let k := key (ns.flatMap fun i => ids ((given[i]?.map (·.terms)).getD [])).eraseDups; h.insert k ((a.1, a.2, ns) :: h.getD k [])) {}
  goals.toList.filterMap fun (k, gs) => (pool[k]?.filter fun _ => k ≠ [] ∨ drops.isEmpty).map fun hs =>
    let read (src : List (ℕ ⊕ ℕ)) := src.filterMap (Sum.elim (hyps[·]?) fun i => given[i]?.map (asSaid i))
    let named := (gs.flatMap (·.2.2)).eraseDups.map .inr; let seen := if drops.isEmpty then [] else ((read (named ++ (hs.flatMap fun h => h.1 :: h.2).map .inl)).flatMap (ids ·.1.terms)).eraseDups
    let hs := hs ++ seen.flatMap fun i => (drops.getD i []).filterMap fun q => if q.2.1 ⊆ seen ∧ (hs.lookup q.1).isNone then some (q.1, q.2.2) else none
    let src := named ++ ((hs.flatMap (·.2)).eraseDups ++ hs.map (·.1)).map .inl; let said := read src
    let is := ((said.flatMap (ids ·.1.terms)).filter (¬ kept ·)).eraseDups; let r (i : ℕ) := if kept i then i else 2 ^ 60 + is.idxOf i
    let shape := said.foldl (fun h s => s.1.terms.foldl (fun h t => mix (mix h (hash (t.coef % 1000000000000000003))) (hashT (t.reid r))) h) (gs.foldl (mix · <| shapeOf (fun n => (r (far + N.number n)).toUInt64) ·.1)
      (ps.foldl (fun h x => mix (mix h (hashV x.1)) (hashA x.2)) ((cond.map hashA).getD 0)))
    (shape, ⟨cond, ps, said, route said false (fun i => kept i ∨ i ∈ k ∨ drops.contains i) (seen.filter fun i => masks.contains i ∨ i ∈ k) none [] v.route.say, (gs.map (·.1)).toArray⟩, is, src, gs.map (·.2.1))
def share (all : List (ℕ × List (UInt64 × Block × List ℕ × List (ℕ ⊕ ℕ) × List ℕ))) : List (ℕ × Block) × Array Copies :=
  let (found, copies) := all.foldl (fun (r : HashMap (ℕ × UInt64) (ℕ × Block × List ℕ) × Array Copies) (d, gs) =>
    let (found, c) := gs.foldl (fun (r : HashMap (ℕ × UInt64) (ℕ × Block × List ℕ) × Copies) (shape, b, is, src, nums) =>
      let found := r.1.insertIfNew (d, shape) (r.1.size, b, is); let (k, _, old) := found.getD (d, shape) (0, b, is); let n := r.2.all.length
      (found, ⟨r.2.all ++ [(k, (old.zip is).filter fun x => x.1 ≠ x.2, src)], nums.zipIdx.foldl (fun a x => (a.rightpad (x.1 + 1) none).set! x.1 (n, x.2)) r.2.places⟩)) (r.1, {})
    (found, r.2.push c)) ({}, #[])
  ((found.toList.mergeSort fun a b => a.2.1 ≤ b.2.1).map fun q => (q.1.1, q.2.2.1), copies)
def slim (v : View) (c : Copies) (keep : ℕ) : View := let used := HashSet.ofList (c.all.flatMap (·.2.2.filterMap Sum.getLeft?))
  { v with copies := c, route := { v.route with pool := v.route.pool.filter fun u => u.1 = keep ∨ ¬ used.contains u.1 ∨ v.route.under.any (·.1.1 = u.1) } }
def Hints.shared (H : Hints) (X : Given) (keys : List String) (bs : List (List Tab × Rules)) : Hints :=
  let pub := publicOf X.part X.data; let data := HashSet.ofList (X.part.data.map (·.1)); let own := keys.zip (X.part.own.map (·.1))
  let kept (d i : ℕ) : Bool := if i < far then data.contains i else (H.names d).all[i - far]?.any (·.kind = .data)
  let views := parAll (fun d => (H.views d)) (List.range bs.length); let seats := par (fun t => (t, H.seats t)) X.part.tables
  let all := parAll (fun (v, d) => (d, grouped (H.names d) (kept d) own (said pub (X.part.rules.getD d {})).toArray v none [] (bs.getD d ([], {})).2)) views.zipIdx ++
    par (fun (t, h) => let at' := some (tidyA (radix t.ps)); (h.d, ((bs.getD h.d ([], {})).1[h.j]?.map fun tb => grouped (H.names h.d) (kept h.d) []
      (said pub t.rests ++ t.rules.flatMap (saidBy at') ++ t.wholes.map fun w : List Term × ℤ × ℤ => (Eqn.mk at' [] w.1, w.2)).toArray h.view (tidyA (radix h.place)) h.ps tb.own).getD [])) seats
  let (blocks, copies) := share all
  let views := (views.mapIdx fun d v => slim v (copies.getD d {}) far).toArray
  let seats : HashMap ℕ Seat := .ofList (seats.mapIdx fun i q => (q.1.T, { q.2 with view := slim q.2.view (copies.getD (bs.length + i) {}) ((said pub q.1.rests).length + 2) }))
  { H with views := (views.getD · {}), seats t := seats.getD t.T (H.seats t), blocks d := blocks.map fun q => if q.1 = d then q.2 else ⟨none, [], [], {}, #[]⟩ }
/-- The weights as the files read them off the committed rows. -/
def layout (m : ℕ) (Xs : List (Given × Hints)) (count : ℕ) : Layout :=
  let firsts (d : ℕ) := Xs.map fun (X, H) => let v := H.views d; (X, H.names d, v, v.route.chain.foldl (learn guide m (said {} (X.part.rules.getD d {})).toArray) {})
  let all := (List.range count).map firsts
  ⟨((all.headD []).findSome? fun (X, _, _, D) => (X.word 0).map fun x => (Eqn.opened guide m D ⟨none, [], [one (.leaf x.id, x.fresh.args)]⟩).terms).getD [],
    all.map fun l => ((l.flatMap fun (_, N, v, D) => par (fun q => let a := q.2.opened guide m D; (N.all[q.1 - far]?.map (⟨·, a.head.map byWeight, a.terms⟩) : Option Entry)) v.route.derived).filterMap id).foldl
      (fun (r : List Entry) x => if r.any (·.n = x.n) ∨ ¬ (ids x.body).all (· < 13) then r else x :: r) []⟩
/-- The free arguments of an entry of the word, and whether a tie picks its row. -/
def loose : List Term → Option (Bool × List Aff)
  | [⟨1, [], [(.leaf 5, a)]⟩] => some (false, a)
  | [⟨1, vs, [(.leaf 5, a), (.tie 0, b)]⟩] | [⟨1, vs, [(.tie 0, b), (.leaf 5, a)]⟩] => some (true, (a ++ b).filter (·.vars.all (· ∉ vs)))
  | _ => none
/-- Hints for the way back, from those for the way there. -/
def plainBacks (X : Given) (m : ℕ) (H : Hints) (rules : ℕ → Rules) (d : ℕ) : Back :=
  let v := H.views d; let N := H.names d; let claims := (X.part.rules.getD d {}).claims; let hyps := (said {} ⟨claims, []⟩).toArray
  let cells : List Make := v.cells.filterMap fun x => match x.body with
    | [⟨_, _, [(.leaf i, args)]⟩] => some ⟨i, args.map byWeight, [one (.leaf (far + N.number x.n), x.groups.map radix)]⟩ | _ => none
  let masks := (rules d).zero.zipIdx.filterMap fun q => match q.1 with | .add (.leaf n _) (.mul (.num (-1)) (.mul (.leaf n' _) (.leaf ..))) => if n = n' then some q.2 else none | _ => none
  let turned (q : ℕ × Eqn) : Option (ℕ × Eqn) := match q.2.terms with | [⟨_, _, [(.leaf i, args)]⟩] => some (i, ⟨none, args, [one (.leaf q.1, q.2.head)]⟩) | _ => none
  let ks := ((v.route.chain ++ v.route.levels).flatten.foldl (fun (r : List ℕ × HashSet ℕ) u => if r.2.contains u.1 then r else (u.1 :: r.1, r.2.insert u.1)) ([], {})).1.reverse
  let defs : List Make := ks.filterMap fun k => (hyps[k]?.bind (·.1.asDef)).map fun q => ⟨q.1, q.2.head.map byWeight, q.2.terms⟩
  let made := HashSet.ofList ((cells ++ defs).map (·.id))
  let alike : List Make := (hyps.toList.filterMap fun h => match h with
    | (⟨none, [], [⟨1, [], [(.leaf a, as)]⟩, ⟨-1, [], [(.leaf b, _)]⟩]⟩, 0, 0) =>
      if ¬ made.contains a ∧ made.contains b then h.1.asDef.map fun q => ⟨q.1, q.2.head.map byWeight, q.2.terms⟩
      else none
    | _ => none).foldl (fun (r : List Make) x => if r.any (·.id = x.id) then r else r ++ [x]) []
  let makes := cells ++ defs ++ alike; let n := cells.length; let all := makes.toArray
  let place : HashMap ℕ ℕ := .ofList ks.zipIdx; let byId : HashMap ℕ ℕ := .ofList (makes.map (·.id)).zipIdx
  let move (l : List (List Use)) := l.map fun x => x.map fun u => (2 * (n + place.getD u.1 0), u.2)
  let first := 2 * makes.length; let R := rules d
  let spans : HashMap ℕ (List (ℕ × List Aff)) := (Stage.stated ⟨guide, m, N, [], [], [], d, {}, {}, [], #[], {}⟩ { R with zero := [] }).zipIdx.foldl (fun h q => match q.1.1.terms with
    | [⟨1, [], [(.leaf i, a)]⟩] => h.insert i ((first + R.zero.length + q.2, a) :: h.getD i []) | _ => h) {}
  let dealt := v.route.derived.filterMap fun q => match loose q.2.terms with | some (true, b) => if spans.contains q.1 then some (q, b) else none | _ => none
  let byName := HashMap.ofList (v.cells.map fun x => (x.n, x))
  let heads : List (Head × ℕ × List Aff × List (Var × Aff)) := if v.route.absorb = [] then [] else (defs.zipIdx.map fun (x, k) => (x.head.1, 2 * (n + k), x.head.2, x.groups.flatten.map fun u => (u, var u))) ++ R.zero.zipIdx.filterMap fun
    | (.add (.leaf a ixs) b, k) | (.add (.mul (.num _) (.leaf a ixs)) b, k) => if a ∈ b.names then none else byName[a]?.bind fun x => match x.body, fit (ixs.map affOf) (x.groups.map radix) with
      | [⟨_, _, [f]⟩], .yes ps => some (f.1, first + 1 + k, f.2, ps) | _, _ => none
    | _ => none
  let heads := HashMap.ofList (heads.reverse.map fun q => (ids [one (q.1, [])], q.2))
  let word := (v.route.word.bind (hyps[·.1]?)).map (·.1)
  { makes
    view := { v with route := { v.route with
      chain := move v.route.chain
      absorb := masks.map (first + 1 + ·, [])
      under := v.route.absorb.filterMap fun u => match hyps[u.1]?.map (·.1.terms.flatMap (·.fs)) with
        | some [f, x, y] => let (f, g) := if f = x then (f, y) else if f = y then (f, x) else (x, f); (heads[ids [one f]]?.filter fun _ => f.1 ≠ g.1).bind fun (k, a, ps) => match fit a f.2 with | .yes qs => some ((k, ps.map fun x => (x.1, x.2.sub (subBy qs))), g) | _ => none
        | _ => none
      levels := ((List.range n).map (2 * · + 1, []) ++ (List.range alike.length).map fun k => (2 * (n + defs.length + k), [])) :: move v.route.levels, pool := (List.range R.zero.length).map (first + 1 + ·, [])
      word := word.map fun q => (first, q.free.map fun u => (⟨u.top, 2 ^ 44⟩, var u)) } }
    second := { v.route with
      chain := move v.route.chain, levels := (List.range n).map (2 * ·, []) :: if v.route.chain <+: v.route.levels then move v.route.chain else [], pool := [], absorb := [], under := []
      derived := v.route.derived.filterMap turned ++ dealt.map (·.1)
      ranges g := match g.terms with
        | [⟨1, [], [(.leaf i, a)]⟩] => (spans.getD i []).filterMap fun q => match fit q.2 a with | .yes ps => some (q.1, ps) | _ => none
        | ts => dealt.flatMap fun (q, c) => match (loose ts).map (fit c ·.2) with
          | some (.yes σ) => (spans.getD q.1 []).filterMap fun s => match fit s.2 (q.2.head.map (·.sub (subBy σ))) with | .yes ps => some (s.1, ps) | _ => none
          | _ => [] }
    by' c := let k := ((ids c.terms).head?.bind (byId[·]?)).getD first
      if word.any (·.terms = c.terms) then .word else if ids c.terms = [wts] then .blank else if all[k]?.any fun x => (equal x.head x.body).terms = c.terms then .same (2 * k)
      else if (saidBy none c.terms).length = 2 ∧ k < n then .bits k else match c.terms with
        | [⟨_, _, [(_, [_, _, _, _])]⟩] => if k < n then .past k 2 else .rule
        | [⟨1, [], [(_, [_, _, ⟨0, [(1, r)]⟩, _])]⟩, ⟨-1, [], [_, (_, [_])]⟩] => let vs := all[k]?.elim [] (·.groups.getD 2 []); if k < n ∧ volume (tops vs) ≤ r.top then .rows k r vs else .rule
        | [⟨_, _, [(_, [_]), (.leaf i, [_, _, r, _, _]), _]⟩] => if (byId[i]?.bind (all[·]?)).any fun x => (stacked ⟨none, x.head.2, x.body⟩).isSome then (alone r).elim .rule .cases else .rule
        | [⟨_, _, [(_, [_, _, r, _, _]), _]⟩] => if all[k]?.any fun x => (stacked ⟨none, x.head.2, x.body⟩).isSome then (alone r).elim .rule .cases else .rule
        | _ => .rule }
/-- The head's input may be another name of the last features. -/
def backs (X : Given) (m : ℕ) (H : Hints) (rules : ℕ → Rules) (d : ℕ) : Back :=
  let same := (rules d).zero.zipIdx.filter fun q => q.1.names.length = 2 ∧ q.1.names.all (·.kind = .cell) ∧ q.1.names.any (·.key = "head/input")
  let b := plainBacks X m { H with views := fun d => let v := H.views d; { v with cells := v.cells.filter fun x => x.n.key ≠ "head/input" ∨ same.isEmpty } } rules d
  let same := same ++ (rules d).zero.zipIdx.filter fun | (.add (.leaf n _) _, _) => n.key.startsWith "view/" | _ => false
  let dealt := (rules d).zero.zipIdx.filterMap fun | (.add (.leaf n _) _, k) => if n.key = "dealt/embedded" then some (2 * b.makes.length + 1 + k) else none | _ => none
  { b with view := { b.view with route := { b.view.route with again := b.view.route.under.filter (·.1.1 ∈ dealt), levels := b.view.route.levels.take 1 ++ same.map (2 * b.makes.length + 1 + ·.2, []) :: b.view.route.levels.drop 1 } } }
/-- Hints for a program on raw rows: all is read down to the committed word. -/
def rawHints (X : Given) (m : ℕ) (laid : List Entry) (N : Naming) (data : Data) (R other : Rules) : Hints :=
  let H := (hints X [] [(N, data, [], R, other)]).1; let v := H.views 0; let hyps := (said (publicOf X.part X.data) (X.part.rules.headD {})).toArray
  let first := v.route.chain.foldl (learn guide m hyps) {}
  let spans := hyps.toList.zipIdx.filterMap fun (h, k) => (loose (h.1.even guide m first).terms).map (k, ·)
  { H with views _ := { v with route := { v.route with
      derived := (laid.mergeSort (·.groups.flatten.length ≤ ·.groups.flatten.length)).filterMap fun x => if x.n ∈ v.used then some (far + (H.names 0).number x.n, Eqn.even guide m {} ⟨none, x.groups.map radix, x.body⟩) else none
      levels := v.route.chain ++ v.route.levels
      ranges g := v.route.ranges g ++ (loose g.terms).elim [] fun a => spans.filterMap fun q => if q.2.1 = a.1 then (match fit q.2.2 a.2 with | .yes ps => some (q.1, ps) | _ => none) else none } } }
/-- The layout under the functions' names. -/
def named (l : List Laid) (bs : List (Naming × List Rules)) : Layout := let all := l.toArray
  let X : Given := ⟨⟨[], [], [], [], [], none, .shut⟩, [], l.mapIdx fun i x => ⟨x.branch, none, x.kind, x.name, i, x.axes, x.axes.map (var ·.2)⟩⟩
  let body (x : Laid) (args : List Aff) := x.body.filterMap (re (subBy ((x.axes.map (·.2)).zip args)) ([·]))
  ⟨(l.find? (·.name = "choice")).elim [] fun x => body x (x.axes.map fun a => var ⟨a.2.top, 2 ^ 44⟩), bs.mapIdx fun d b => (((found X d b.1 [] b.2).entries.values.filterMap fun q => match q.1.body with
    | [⟨_, _, [(.leaf i, args)]⟩] => all[i]?.map fun x => (i, { q.1 with body := body x args })
    | ts => let o := Eqn.opened guide prime.toNat (Defs.addAll {} ((ids ts).filterMap fun i => all[i]?.map fun x => (far + i, ⟨none, x.axes.map (var ·.2), x.body⟩))) ⟨none, q.1.groups.map radix, ts.map (.reid (far + ·))⟩
      some ((ids ts).headD 0, ⟨q.1.n, o.head.map byWeight, o.terms⟩)).mergeSort fun x y => x.1 ≤ y.1).map (·.2) ++
    ((l.filter fun x => x.branch = d ∧ x.name = "unused").mapIdx fun i x => ⟨⟨.weight, i, "unused"⟩, x.axes.map ([·.2]), x.body⟩) ++
    l.filterMap fun x => match (x.name.replace "_" " ").splitOn " " with | ["tidy", a, b] => if d = 0 then some ⟨⟨.weight, 2 ^ (if a.toInt! < 0 then 128 else 64) * a.toInt!.natAbs + b.toNat!, "tidy"⟩, [], x.body⟩ else none | _ => none⟩
end KL.Bridge
