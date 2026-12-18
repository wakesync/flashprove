-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeBack.lean: the check that the functions' rules imply the file's, on leaves made from their tensors. -/
import KL.Bridge
import KL.SpecTotal
import KL.GuardProver
namespace KL.Bridge
open _root_.KL.Even Spec Ends

/-- A leaf from others, with a run of axes for each index. -/
structure Make where
  id : ℕ
  groups : List (List Var)
  body : List Term
def Make.head (x : Make) : Factor := (.leaf x.id, x.groups.map radix)
def Make.said (x : Make) : List Said := [(⟨none, [], (equal x.head x.body).terms⟩, 0, 0), (⟨none, [], x.body ++ [one x.head (-1)]⟩, 0, 0)]
/-- No leaf is read before it is made. -/
def ordered : List Make → Std.HashSet ℕ → Bool
  | [], _ => true
  | x :: l, seen => let s := seen.insertMany (ids x.body); !s.contains x.id && ordered l (s.insert x.id)
/-- One client or one bit check holds the own leaves. -/
def holder (slots : ℕ) : Rules := let a : Var := ⟨slots - 1, 0⟩; let b : Var := ⟨slots - 1, 1⟩
  let n (v : Var) := Ex.leaf ⟨.own, 0, "number"⟩ [.on [v]]; let r (v : Var) := Ex.leaf ⟨.own, 0, "reveal"⟩ [.on [v]]; let x := Ex.leaf ⟨.own, 0, "verdict"⟩ []
  { zero := [.sum a (n a) + .sum a (r a) - 1, x * .sum a (r a) - x, n a * n b - .tie (var a) (var b) * n a, n a * r b, r a * r b - .tie (var a) (var b) * r a] ++
      if 8 < slots then [.sum ⟨7, 0⟩ (n ⟨7, 0⟩) + .sum a (.sum ⟨slots - 9, 1⟩ (.tie (var a) (shift 8 ⟨slots - 9, 1⟩) * n a)) + .sum a (r a) - 1] else [] }
/-- The places of the committed rows that are said to be 0. -/
def blanks (P : Props) : List (List Aff) := P.claims.filterMap fun c => match c.terms with | [⟨_, [], [(.leaf 5, args)]⟩] => some args | _ => none
/-- No tensor lies in these rows. -/
def apart (laid : List Entry) (args : List Aff) : Bool := let r := args.getD 1 (num 0)
  laid.all fun x => x.body.all fun t => t.fs.all fun f => f.1 = .leaf wts → let s := f.2.getD 1 (num 0); r.most < s.c ∨ s.most < r.c
def Stage.stated (A : Stage) (R : Rules) : List Said := (⟨none, [], ⟨-A.d, [], []⟩ :: (A.word.mapM (re var ([moved far ·]))).getD A.word⟩, 0, 0) ::
  (par (fun a => (lower A.m A.N a []).map fun ts => (⟨none, [], ts⟩, 0, 0)) R.zero).filterMap id ++
  (R.bits.filterMap fun q => let k : Var := ⟨q.2 - 1, far⟩; if q.2 = 0 then none else (A.entry none [] q.1.table [var k] q.1.ixs).map (·, 0, 1)) ++
  R.within.filterMap fun q => (A.entry none [] q.1 [] q.2.1).map (·, q.2.2)
def Stage.statedLean (A : Stage) (R : Rules) : List Said := (⟨none, [], ⟨-A.d, [], []⟩ :: (A.word.mapM (re var ([moved far ·]))).getD A.word⟩, 0, 0) ::
  (par (fun a => (lower A.m A.N a []).map fun ts => (Eqn.snug ⟨none, [], ts⟩, 0, 0)) R.zero).filterMap id ++
  (R.bits.filterMap fun q => let k : Var := ⟨q.2 - 1, far⟩; if q.2 = 0 then none else (A.entry none [] q.1.table [var k] q.1.ixs).map (·, 0, 1)) ++
  R.within.filterMap fun q => (A.entry none [] q.1 [] q.2.1).map (·, q.2.2)
@[csimp] theorem Stage.stated_eq : @Stage.stated = @Stage.statedLean := by funext; simp only [stated, statedLean, Eqn.snug_eq]
/-- Untrusted: the leaves to make, two ways to read them, and how each claim follows. -/
inductive By | same (k : ℕ) | rule | cases (r : Var) | bits (k : ℕ) | past (k j : ℕ) | rows (k : ℕ) (r : Var) (vs : List Var) | word | blank
structure Back where
  makes : List Make := []
  view : View := {}
  second : Route := {}
  by' : Claim → By := fun _ => .rule
def Back.touched (h : Back) (base : List ℕ) : List ℕ := wts :: guardWts :: base ++ h.makes.flatMap fun x => x.id :: ids x.body
def filled (pub : Public) (debts : List Debt) : List ((ℕ × ℕ) × ℤ × ℤ) := (spans pub debts).filter fun q => pub[q.1.1]?.any fun f =>
  let all := Std.HashSet.ofList ((List.range (q.1.2 + 1)).map (f [·])); q.2.2 - q.2.1 ≤ q.1.2 ∧ (List.range (q.1.2 + 1)).all fun k => all.contains (q.2.1 + k)
def Stage.beside (A : Stage) (hyps : Array Said) (own : String → ℕ) (v : View) (r : Route) : Scene :=
  Even.scene A.G A.m hyps A.defs (v.used.filterMap A.laidDef) (v.own.filterMap (A.ownDef own)) r
/-- A bit times itself is the bit. -/
def squared (G : Guide) (m : ℕ) (S S' : Scene) (g : Eqn) : Bool := let o := g.opened G m S.defs
  o.terms.any fun t => match t.fs with
    | [f] => (o.terms = [⟨1, [], [f, f]⟩, ⟨-1, [], [f]⟩] ∨ o.terms = [⟨-1, [], [f]⟩, ⟨1, [], [f, f]⟩]) ∧ S'.ranged G m ⟨o.cond, [], [one f]⟩ 0 1 = []
    | _ => false
def backFaults (A : Stage) (own : String → ℕ) (fixed owns : List ℕ) (R : Rules) (owed : Props) (h : Back) : List String :=
  let hyps := (h.makes.flatMap Make.said ++ A.stated R).toArray; let makes := h.makes.toArray
  let S := A.beside hyps own h.view h.view.route; let S' := A.beside hyps own h.view h.second; let sets := filled A.pub owed.debts
  need (ordered h.makes (.ofList fixed) ∧ owed.names = [] ∧ (∀ i ∈ fixed ++ owed.ids, i < far) ∧ (∀ q ∈ A.free, q.2.1 ∈ fixed ∧ q.2.1 ∉ owns) ∧ ∀ x ∈ h.makes, x.id < far ∧ x.id ∉ owns ∧ x.groups.flatten.Nodup ∧ (∀ t ∈ x.body, t.free ⊆ x.groups.flatten) ∧
    ∀ i ∈ ids x.body, i ∉ owns ∧ (i < far ∨ ∀ n ∈ A.N.all[i - far]?, n.kind ≠ .own)) (fun _ => "the leaves to make") ++
  (par (fun c => let g : Eqn := ⟨none, [], c.terms⟩; match h.by' c with
    | .same k => need (hyps[k]? = some (g, 0, 0)) fun _ => "not a definition"
    | .rule => S.zero A.G A.m g
    | .cases r => (List.range (r.top + 1)).flatMap fun k => (g.inst [(r, num k)]).elim ["cases"] fun q => if squared A.G A.m S S' q then [] else S.zero A.G A.m q
    | .blank => need ((blanks ⟨[c], []⟩).any (apart (⟨⟨.weight, 0, ""⟩, [], A.word⟩ :: A.laid.filter (·.n.key ≠ "unused")))) fun _ => "empty rows"
    | .word => S.word A.G A.m c.terms 0
    | .bits k => makes[k]?.elim ["bits"] fun x => let f : Factor := (.leaf x.id, ((c.terms.headD ⟨0, [], []⟩).fs.headD x.head).2)
        need (c.terms = [⟨1, [], [f, f]⟩, ⟨-1, [], [f]⟩]) (fun _ => "bits") ++ S'.ranged A.G A.m ⟨none, [], [one x.head]⟩ 0 1
    | .past k j => need (makes[k]?.any fun x => let args := ((c.terms.headD ⟨0, [], []⟩).fs.headD x.head).2
        c.terms = [one (.leaf x.id, args)] ∧ volume (tops (x.groups.getD j [])) ≤ (args.getD j (num 0)).c) fun _ => "unused rows"
    | .rows k r vs => need (vs.Nodup ∧ makes[k]?.any fun x => volume (tops (x.groups.getD 2 [])) ≤ volume (tops vs) ∧ c.terms.all fun t => t.bound = [] ∧ (∀ v ∈ t.free, v ∉ vs) ∧
        t.fs.head?.any fun f => f.1 = .leaf x.id ∧ f.2.getD 2 (num 0) = var r) (fun _ => "used rows") ++ (g.sub (subBy [(r, radix vs)])).elim ["rows"] (S.zero A.G A.m)) owed.claims).flatten ++
  (par (fun
    | .within a s lo hi => S'.ranged A.G A.m (boxed a s) lo hi
    | .among a s V top => (sets.lookup (V, top)).elim ((rooted A.pub a s V top).elim ["a set"] (S.zero A.G A.m)) fun q => S'.ranged A.G A.m (boxed a s) q.1 q.2
    | .format => []
    | _ => ["a debt"]) owed.debts).flatten
def partBack (G : Guide) (m : ℕ) (L : Layout) (part : KL.Part) (pub : Public) (H : Hints) (free : Free) (own : String → ℕ) (owns : List ℕ) (owed : ℕ → Props) (back : ℕ → Back) (bs : List (Data × Rules)) : List String :=
  let D := H.defs pub
  (bs.mapIdx fun d b => tag s!"back to branch {d}" (backFaults (stage G m (H.names d) b.1 L d pub D (H.data d) free (H.blocks d)) own (wts :: guardWts :: part.book.base) owns b.2 (owed d) (back d))).flatten
/-- Without what the format says. -/
def untidy (pub : Public) (tidy : List Said) (P : Props) : Props := if tidy = [] then P else
  let own := (only P fun c => (ids c.terms.tail).all (· = wts)).claims
  ⟨P.claims.filter fun c => !((ids c.terms).all (· = wts) && tidyLaw pub tidy ⟨⟨[], [.format]⟩, ⟨[c], []⟩⟩), P.debts.filter fun d => !tidyLaw pub tidy ⟨⟨own, [.format]⟩, ⟨[], [d]⟩⟩⟩
def untidyPar (pub : Public) (tidy : List Said) (P : Props) : Props := if tidy = [] then P else
  let own := (only P fun c => (ids c.terms.tail).all (· = wts)).claims; let filter {α : Type} (l : List α) (f : α → Bool) := (par (fun x => Option.guard (f ·) x) l).reduceOption
  ⟨filter P.claims fun c => !((ids c.terms).all (· = wts) && tidyLaw pub tidy ⟨⟨[], [.format]⟩, ⟨[c], []⟩⟩), filter P.debts fun d => !tidyLaw pub tidy ⟨⟨own, [.format]⟩, ⟨[], [d]⟩⟩⟩
@[csimp] theorem untidy_eq : @untidy = @untidyPar := by
  have k {α : Type} (l : List α) (f : α → Bool) : (l.map fun x => Option.guard (f ·) x).reduceOption = l.filter f := by
    induction l with | nil => rfl | cons x l ih => simp only [Option.guard] at ih; cases e : f x <;> simp [Option.guard, e, ih]
  funext; simp only [untidy, untidyPar, par_eq, k]
def plansForm (X : Files) (P : PairPlans) (Z : Terms) (n : ℕ) (bare : Bool) : Bool := X.once.rules.length = n ∧ X.guard.once.rules ≠ [] ∧ (bare → P.guard.owed X.guard false 0 = {}) ∧
  guardWts ∉ X.batch.book.base ∧ wts ∉ X.once.book.base ∧ wts ∉ X.batch.book.base ∧ 0 < X.slots ∧ Z.question ≠ 0
/-- **The check for completeness**, beside the one for soundness. -/
def totalFaults (G : Guide) (X : Files) (P : PairPlans) (Z : Terms) (bs : List (Branch × Rules)) (once batch : Hints) (b₁ b₂ : ℕ → Back) (bare : Bool := true) : List String := let own := X.ownIds
  need (plansForm X P Z bs.length bare) (fun _ => "the plans' form") ++
  tag "once" (partBack G X.modulus X.layout X.once X.onceData once [] (fun _ => wts) [] (untidy X.onceData X.layout.tidy <| P.owed X.toPrograms false ·) b₁ (bs.map fun b => (b.1.onceData, b.1.once))) ++
  partBack G X.modulus X.layout X.batch X.batchData batch X.free (fun key => own.getD (Z.keys.idxOf key) mask) (mask :: own) (P.owed X.toPrograms true) b₂ (bs.map fun b => (b.1.data, b.1.rules ++ b.2 ++ holder X.slots))

variable {p : ℕ} [Big p] (L : Layout) (hs : List Branch.Honest)
/-- The weights of an honest prover: valid for a branch, whose number is the word on every card, and 0 in rows that it doesn't use. -/
def Valid (S : Programs) (P : Plans) (w : List ℕ → ZMod p) : Prop := (∃ h ∈ hs[L.branch w]?, h.Valid (L.at .weight w w)) ∧ ∀ e, Ok e → sumT (fun _ => w) e L.word 0 = L.branch w ∧
  ∀ batch, ∀ args ∈ blanks (P.owed S batch (L.branch w)), w (args.map (Aff.val e)) = 0
def Shaped (s : List ℕ → ZMod p) : Prop := ∀ d : ℕ, ∀ h ∈ hs[d]?, h.Shaped (tensors .guard (L.laid.getD d []) s)
end KL.Bridge
