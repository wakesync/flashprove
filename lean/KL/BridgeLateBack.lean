-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeLateBack.lean: the check that a branch's rules on long numbers imply the file's. -/
import KL.BridgeLate
import KL.EvenGuide
namespace KL.Bridge
open _root_.KL.Even Spec Ends

/-- A long leaf from its definition, from a long tensor that is small enough, or as a copy. -/
inductive Forge | long (d : Let) | named (x : Make) | copy (a b : ℕ) (vs : List Var)
namespace Forge
variable (n : ℕ → ℕ)
def id : Forge → ℕ | long d => d.id | named x => x.id | copy a .. => a
def make : Forge → Make
  | long d => ⟨lim + d.id, d.params.map ([·]), (clear n d.body).elim [] fun q => q.2.map (Term.inside ⟨2 ^ (d.g - q.1), [], []⟩)⟩
  | named x => { x with id := lim + x.id }
  | copy a b vs => ⟨lim + a, vs.map ([·]), [one (leaf (lim + b) vs)]⟩
def reads (f : Forge) : Make := ⟨f.id, [], ((ids (f.make n).body).filter (· < far)).map fun j => one (.leaf (if j < lim then j else j - lim), [])⟩
def faults (A : Stage) (S : Scene) (owns : List ℕ) (f : Forge) : List String := let x := f.make n; let k := n f.id; let base := digitBase 64 k true
  need (f.id < lim ∧ (∀ t ∈ x.body, t.free ⊆ x.groups.flatten) ∧ (∀ i ∈ ids (f.reads n).body, i ∉ owns) ∧ ∀ i ∈ ids x.body, i < far ∨ ∀ m ∈ A.N.all[i - far]?, m.kind = .long) (fun _ => s!"long leaf {f.id}") ++ match f with
  | long d => need ((clear n d.body).any (·.1 ≤ d.g) ∧ spanned [] [] d.g d.body (-base) (2 ^ (64 * k) - base)) fun _ => s!"long leaf {d.id} is short"
  | named _ => S.ranged A.G 0 ⟨none, [], x.body⟩ (-base) (2 ^ (64 * k) - base - 1)
  | copy _ b _ => need (b < lim ∧ n b = k) fun _ => s!"a copy of {b}"
end Forge
def spelled (q : ℕ × String × List Ix) : Ex := .leaf ⟨.long, q.1, q.2.1⟩ q.2.2 - .total ((List.range 4).map fun h => .num (2 ^ (64 * h)) * .leaf ⟨.weight, q.1, q.2.1⟩ (q.2.2 ++ [.num h]))
def statedX (N : Names) (X : Exacts) : List Said := par (fun q : Ex × ℤ => (⟨none, [], (lower 0 N q.1 []).getD []⟩, -q.2, q.2))
  (X.zero.map (·.ex, (0 : ℤ)) ++ X.limbs.map (spelled ·, (0 : ℤ)) ++ X.sized.map fun q => (q.1.ex, (q.2 * 2 ^ q.1.point : ℤ)))
/-- Untrusted: a long tensor is this leaf, by its rule and by the leaf's definition or limbs. -/
structure Rung where
  (id : ℕ) (body : Eqn) (rule : ℕ) (leaf : ℕ ⊕ ℕ × List Var)
  cut : List (Var × Aff) := []
def climb (G : Guide) (n : ℕ → ℕ) (hyps : Array Said) (D : Defs) (l : List Rung) : Defs := D.addAll (par (fun r =>
  let first := r.leaf.elim (fun k => (taken hyps (k, [])).bind Eqn.asDef) fun w => if w.1 < lim then some (lim + w.1, limbsOf (n w.1) w.1 w.2) else none
  let g := ((r.body.diff r.id).opened G 0 (Defs.addAll {} first.toList)).even G 0 D
  let own (ts : List Term) := (ts.findSome? fun | ⟨_, [], [(.leaf i, as)]⟩ => if i = r.id then some as else none | _ => none).getD []; let as (_ : Unit) := hyps[r.rule]?.elim [] (own ·.1.terms)
  let split (_ : Unit) := ((as ()).zip r.body.head).filterMap fun | (⟨0, [(1, v)]⟩, b) => some (v, b) | _ => none
  if [fun _ => r.cut, split, fun _ => match fit (as ()) (own g.terms) with | .yes ps => ps | _ => []].any fun ps => (taken hyps (r.rule, ps ())).any fun h => let h := h.even G 0 D; h.under g ∧ alike 0 g.terms h.terms then [(r.id, r.body)] else []) l).flatten
/-- A range of one product, without its factor. -/
def unit (G : Guide) (D : Defs) (h : Said) : Option Said := let g := h.1.opened G 0 D; match g.terms with
  | [⟨c, vs, fs⟩] => if 0 < c then some (⟨g.cond, [], [⟨1, vs, fs⟩]⟩, -(-h.2.1 / c), h.2.2 / c) else none
  | _ => none
def covers (pub : Public) (q : (ℕ × ℕ) × ℤ × ℤ × ℕ) : Bool := pub[q.1.1]?.any fun f => let all := Std.HashSet.ofList ((List.range (q.1.2 + 1)).map fun v => (List.range 4).map (f [v, ·]))
  (List.range (2 ^ 16)).all fun w => Among.has ⟨0, "", [], q.2.1, q.2.2.1, q.2.2.2⟩ w → all.contains ((List.range 4).map (limbOf w))
def loneVar (v : Var) : Aff := if v.top = 0 then num 0 else var v
/-- The bounds of the set in which the branch has the rows of a. -/
def rowsAt (A : Stage) (S : Scene) (sets : Array Among) (find : Eqn → ℕ × List (Var × Aff)) (a : ℕ) (s : List ℕ) : Option (ℤ × ℤ × ℕ) :=
  let args := (s.mapIdx fun i n => (⟨n, i⟩ : Var)).map loneVar ++ [var limb]; let g := Eqn.opened A.G A.m S.defs ⟨none, args, [one (.leaf a, args)]⟩; let h := find g
  sets[h.1]?.bind fun q => (A.N.id ⟨.weight, q.layer, q.key⟩).bind fun i => let as := q.ixs.map fun x => (affOf x).sub (subBy h.2)
    if (a < far ∧ g.cond = none) ∧ g.terms = [tidy (one (.leaf i, as ++ [var limb]))] ∧ g.head = g.head.dropLast ++ [var limb] ∧ (∀ x ∈ as ++ g.head.dropLast, limb ∉ x.vars) ∧ ∀ x ∈ h.2, x.2.most ≤ x.1.top
    then some (q.least, q.most, q.unit) else none
def plainDebt : Debt → Bool | .late .. | .ranged _ | .rowsAmong .. => false | _ => true
def plainOwed (owed : Props) : Props := ⟨owed.claims, owed.debts.filter plainDebt⟩
/-- Untrusted. -/
structure LateBack extends Back where
  forges : List Forge := []
  long : View := {}
  rungs : List (List Rung) := []
  pool : List Use := []
  same : List Term → ℕ := fun _ => 0
  ranges : List Said → Route := fun _ => {}
  rows : Eqn → ℕ × List (Var × Aff) := fun _ => (0, [])
def lateBack (A A' : Stage) (n : ℕ → ℕ) (own : String → ℕ) (base owns : List ℕ) (R : Rules) (X : Exacts) (sets : List Among) (owed : Props) (h : LateBack) : List String :=
  let first := A.beside (h.makes.flatMap Make.said ++ A.stated R).toArray own h.view; let stated := statedX A.N X; let hyps := stated ++ h.forges.flatMap (fun f => (f.make n).said) ++ alikeLeaves (h.makes.flatMap Make.said)
  let S := A'.wholeScene (first { h.view.route with levels := h.view.route.levels.take 1, pool := [] }) hyps { h.long with cells := [] }
  let S := scene A.G 0 S.hyps (h.rungs.foldl (climb A.G n S.hyps) S.defs) [] [] { pool := h.pool, say := h.long.route.say }
  let units := (par (unit A.G S.defs) (stated.filter (·.2.2 ≠ 0))).filterMap id; let S' := { S with hyps := units.toArray, route := h.ranges units }
  let second := first (if sets = [] then {} else h.second); let all := sets.toArray
  let rows := par (fun q => (rowsAt A second all h.rows q.1 q.2.1).map (q.2.2, ·)) (owed.debts.filterMap fun | .rowsAmong a s V top _ => some (a, s, V, top) | _ => none)
  backFaults A own (wts :: guardWts :: base) owns R (plainOwed owed) h.toBack ++ need (ordered (h.forges.map (·.reads n)) (.ofList (owns ++ h.touched base))) (fun _ => "the order of long leaves") ++
  (par (Forge.faults n A (scene A.G 0 stated.toArray {} [] [] (h.ranges stated)) owns) h.forges).flatten ++
  need (rows.all (·.isSome) ∧ (rows.filterMap id).eraseDups.all (covers A.pub)) (fun _ => s!"sets of rows: {rows.countP (·.isNone)} not found") ++
  (par (fun
    | .late none ⟨[], 0, ⟨[], ts⟩⟩ => (clear n ts).elim ["not exact"] fun q => need (names ts = []) (fun _ => "coins") ++
        if S.hyps[h.same q.2]? = some (⟨none, [], q.2⟩, 0, 0) then [] else S.zero A.G 0 ⟨none, [], q.2⟩
    | .ranged x => ((clear n x.terms).bind fun q => unit A.G S.defs (⟨none, [], q.2⟩, x.lo * 2 ^ q.1, x.hi * 2 ^ q.1 - if x.shut then 0 else 1)).elim [s!"no range for {showE S.route.say ⟨none, [], x.terms⟩}, opened {(clear n x.terms).map fun q => showE S.route.say (Eqn.opened A.G 0 S.defs ⟨none, [], q.2⟩)}"] fun u => S'.ranged A.G 0 u.1 u.2.1 u.2.2
    | .rowsAmong _ _ _ _ 4 => []
    | d => need (plainDebt d) fun _ => "a debt") owed.debts).flatten
/-- **The check for completeness.** Each branch comes with its promised sizes and further rules. -/
def lateTotalFaults (G : Guide) (X : Files) (P : PairPlans) (Z : Terms) (bs : List (Late × Rules × Both)) (once batch : Hints) (K : LateHints) (b₁ b₂ : ℕ → LateBack) (bare : Bool := true) : List String :=
  let D := once.defs X.onceData; let D' := batch.defs X.batchData
  need (plansForm X P Z bs.length bare) (fun _ => "the plans' form") ++ (bs.mapIdx fun d b =>
    let A := stage G X.modulus (once.names d) b.1.onceData X.layout d X.onceData D (once.data d) [] []; let A' := stage G X.modulus (batch.names d) b.1.data X.layout d X.batchData D' (batch.data d) X.free []
    let all := Both.all [b.1.exact, b.2.2]; let H := { K.wholes d with blocks := [] }
    tag s!"back to branch {d}" (tag "once" (lateBack A (A.whole [] {}) (fun _ => 0) (fun _ => wts) X.once.book.base [] b.1.once {} b.1.sets (P.owed X.toPrograms false d) (b₁ d)) ++ need (short all.plain) (fun _ => "long names") ++
      lateBack A' (A'.whole b.1.longData H) H.limbs (fun key => X.ownIds.getD (Z.keys.idxOf key) mask) X.batch.book.base (mask :: X.ownIds) (b.1.rules ++ b.2.1 ++ all.plain ++ holder X.slots) all.exact []
        (P.owed X.toPrograms true d) (b₂ d))).flatten
end KL.Bridge
