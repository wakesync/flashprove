-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Site
/- The published entries of a class's layout, against its normal form. -/
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
/-- Four factors that read one word, with their six axes. -/
def word : List Factor → Option (List Var × Factor)
  | (.tie 0, [x, ⟨0, [(K, a), (1, b)]⟩]) :: (.tie 0, [u, ⟨0, [(_, c), (1, d)]⟩]) :: (.tie 0, [c', ⟨0, [(1, f), (1, g)]⟩]) :: (.leaf i, [⟨k, [(1, d')]⟩, ⟨r, [(_, g'), (1, f')]⟩]) :: _ =>
    if (u = ⟨0, [(K, a), (1, b)]⟩ ∧ c' = var c ∧ d' = d ∧ g' = g ∧ f' = f) ∧ (b.top + 1 = K ∧ c.top = 0 ∧ g.top = 0 ∧ x.most < K * (a.top + 1) ∧ x.most ≤ d.top) ∧ [a, b, c, d, f, g].Nodup
    then some ([a, b, c, d, f, g], .leaf i, [⟨k + x.c, x.ms⟩, num r]) else none
  | _ => none
def strip (c : ℤ) : ℕ → List Var → List Factor → List Factor → Term
  | n + 1, bs, done, f :: fs => match (word (f :: fs)).filter fun q => let own (v : Var) := Nat.ble (q.1.headD ⟨0, 0⟩).name v.name && (Nat.ble v.name (q.1.getLastD ⟨0, 0⟩).name && v ∈ q.1)
      bs.filter own = q.1 ∧ (q.2 :: done ++ fs.drop 3).all (·.2.all (·.ms.all (!own ·.2))) with
    | some q => strip c n (bs.filter (· ∉ q.1)) (q.2 :: done) (fs.drop 3) | none => strip c n bs (f :: done) fs
  | _, bs, done, fs => ⟨c, bs, done ++ fs⟩
def bare (ts : List Term) : List Term := ts.map fun t => strip t.coef 99 t.bound [] t.fs
/-- Free axes stay whole. -/
def quick : Ev.Guide := { Ev.guide with act D c t := (Ev.guide.act D c t).filter (!· matches .solve _ _ _ true) <|> Ev.joined t, split _ _ := [] }
def Tree.map {α : Type} (f : α → α) : Tree α → Tree α | .nil => .nil | .node l x r => .node (l.map f) (f x) (r.map f)
namespace Site
variable (C : Site) (m : ℕ)
/-- Masks are runs of ones, and no more is known. -/
def loose : Site := { C with ones := [], marks := C.marks.map fun q => ({ q.1 with next := [] }, q.2) }
/-- It reads what the lot of its name reads. -/
def alike (y : Entry) (k : ℕ) : Bool := (C.look y.n).any fun x => let ts := bare y.body
  (x.n = y.n ∧ tops (C.entry x).axes = tops y.axes ∧ (∀ t ∈ y.body, t.free ⊆ y.groups.flatten) ∧ ∀ i ∈ ids (ts ++ (C.entry x).body), i < far) ∧
  ((C.entry x).body.mapM (re var fun v => if 1 < k ∧ v.name = 2 ^ 55 + 1 then [fresh (v.top / k) 7, fresh (k - 1) 8] else [v])).any fun us =>
    C.loose.nil m [(far, ⟨none, y.groups.map radix, ts⟩)] (one (.leaf far, x.groups.map radix) :: us.map Term.neg)
/-- A place, where y lies in the run from c on. -/
def run (a b : Aff) (y : Var) (t : Term) : Option (ℕ × Var) := match t.fs.erase (.leaf wts, [a, b]) with
  | [(.tie 0, [u, u'])] => let c := u.c + u'.c; let v := t.bound.headD ⟨0, 2 ^ 60⟩; let z := if u = var y then u' else u
    if (t.coef = 1 ∧ (.leaf wts, [a, b]) ∈ t.fs ∧ v ∉ y :: a.vars ++ b.vars) ∧ (u = var y ∨ u' = var y) ∧ (t.bound = [v] ∧ z = shift c v ∨ t.bound = [] ∧ z = num c ∧ v.top = 0) then some (c, v) else none
  | _ => none
def runs' (ts : List Term) (lo hi : ℤ) : Bool := let o := ts.flatMap fun t => (Ev.grow quick ([] : List _) none 99 [] t).map Ev.tidy
  (o.head?.bind fun t => t.fs.findSome? fun | (.leaf _, [a, b]) => some (a, b) | _ => none).any fun (a, b) => a.vars.any fun y => (o.mapM (run a b y)).any fun l =>
    (lo ≤ 0 ∧ 0 ≤ hi) ∧ rising (·.1) (fun q => q.1 + q.2.top) 0 (l.insertionSort (·.1 ≤ ·.1)) ∧ l.all fun q => let s := update var y (shift q.1 q.2); C.line m (.range (a.sub s) (b.sub s) lo hi)
def paired : List Term → List Term → Bool | a :: l, b :: l' => C.nil m ([] : List _) (C.rounds m quick ([] : List _) 2 [a, b.neg]) && paired l l' | [], [] => true | _, _ => false
def labelled : List (List Said) := C.regions.map (fun R => R.lines C.M ++ R.marked C.M C.W) ++ C.pages.map (·.lines C.M)
/-- A line of the plan under other names, one place, a bit, a law of masks, or places in runs. -/
def kept (q : Said) (k : ℕ) (cs : Cuts) : Bool := let ts := bare q.1.terms
  if cs ≠ [] then (pick C.labelled k).any fun z => z.1.cond = none ∧ z.2 = q.2 ∧ (Ev.Eqn.cut cs ⟨none, [], ts⟩).any fun u => C.loose.paired m (u.terms.insertionSort (·.coef ≤ ·.coef)) (z.1.terms.insertionSort (·.coef ≤ ·.coef)) else
  match ts with
  | [⟨1, [], [(.leaf _, [a, b])]⟩] => C.line m (.range a b q.2.1 q.2.2)
  | [⟨1, [], [f, g]⟩, ⟨-1, [], [(.leaf i, [a, b])]⟩] => q.2 = (0, 0) ∧ if f = (.leaf i, [a, b]) ∧ g = f then C.line m (.bit a b) else C.line m (.masks ts)
  | _ => if q.2 = (0, 0) then C.line m (.masks ts) else C.runs' m ts q.2.1 q.2.2
def filed (q : Entry × ℕ × Cuts) : Bool := if q.1.n.key = "tidy" then q.1.n.kind = .weight ∧ (neat [q.1]).all (C.kept m · q.2.1 q.2.2) else q.1.n.key ≠ "unused" ∧ C.alike m q.1 q.2.1
end Site
end KL.Lots
