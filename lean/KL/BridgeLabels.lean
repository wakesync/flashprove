-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeLabels.lean: words for a blank, with labels of tiles and pages solved from the layout's tidy lines. Untrusted. -/
import KL.BridgeBlank
import KL.BridgeFind
namespace KL.Bridge
open _root_.KL.Even Spec Ends
def digitsOf (vs : List Var) (x : ℕ) : List (Var × ℕ) := (vs.foldr (fun v r => ((v, r.2 % (v.top + 1)) :: r.1, r.2 / (v.top + 1))) ([], x)).1
def solve (m : ℕ) (laid : List Entry) (blank : Blank) : FewRows := Id.run do
  let args (l : List Entry) := l.flatMap (·.body.flatMap (·.fs.filterMap fun | (.leaf _, [a, b]) => some (a, b) | _ => none))
  let (first, each') := ((args (laid.filter (·.n.key = "mask/d0"))).head?.map fun (a, b) => (b.c, a.most - a.c + 1)).getD (0, 1)
  let stride := ((args laid).flatMap (·.1.ms)).foldl (max · ·.1) each'
  let numbered (t : Term) : Term := t.fs.foldl (fun t f => match f with
    | (.leaf i, [a, r@⟨k, []⟩]) => if k ≠ first then t else
      let card := (a.ms.find? (·.1 = stride)).map (·.2); let tie := t.fs.find? fun g => g.1 = .tie 0 ∧ g.2.any fun b => card.any (· ∈ b.vars) ∧ b.vars ⊆ a.vars
      let own := tie.bind (·.2.find? fun b => card.any (· ∈ b.vars)); let gone := own.elim [] (·.vars); let by' := each' / ((own.bind (·.ms.find? (some ·.2 = card))).elim each' (·.1))
      let x := ((tie.bind (·.2.find? (some · ≠ own))).map fun y => (y.scale by').add ⟨a.c, a.ms.filter (·.2 ∉ gone)⟩).getD ⟨a.c - (stride - each') * (a.c / stride), a.ms⟩
      ⟨t.coef, t.bound.filter (· ∉ gone), (t.fs.filter (some · ≠ tie)).replace f (.leaf i, [x, r])⟩
    | _ => t) t
  let opened (head : List Aff) (ts : List Term) := let q := (Eqn.opened guide m {})^[3] ⟨none, head, ts⟩; { q with terms := q.terms.map numbered }
  let reads (t : Term) := t.fs.filterMap fun | (.leaf _, [a, ⟨r, []⟩]) => if r = first then some (a, r) else none | _ => none
  let byName := Std.HashMap.ofList (laid.map fun x => (x.n, x))
  let given := (par (fun q : Nm × List Var × Ex => let ts := (lower m ⟨#[], fun _ => 0⟩ q.2.2 []).getD []
    if ts.all (·.coef = 0) ∨ q.1.key.endsWith "*" ∨ q.1.key.startsWith "live/" then none else byName[q.1]?.bind fun x => match opened (x.groups.map radix) x.body with
      | ⟨_, h, [t@⟨1, [], [_]⟩]⟩ => (reads t).head?.map fun a => (a, ts.map fun v => { v with fs := subAll (subBy (q.2.1.zip h)) v.fs }) | _ => none) blank).reduceOption
  let lines := par (fun q => let head := (q.1.terms.take 1).flatMap (·.free) |>.eraseDups.map var; (q.1.terms, head, opened head (q.1.terms.take 1))) ((neat laid).filter (·.2 = (0, 0)))
  let place (c _ : ℕ) := c
  let mut w : Array ℤ := .replicate (8 * each') 0
  let each (w : FewRows) (key : List Aff) (ts : List Term) := ts.foldl (fun l t => (w.go 99 ((key.flatMap (·.vars) ++ t.free).eraseDups ++ t.bound) t.coef t.fs key l).getD l) []
  for ((a, r), ts) in given do
    for q in (FewRows.sums (each ⟨0, 1, #[], 1, 1⟩ [a] ts)).toList do w := w.set! (place (q.1.headD 0) r) (q.2.bmod m)
  for (ts, _, o) in lines do if ⟨-2, [], []⟩ ∈ ts then for (a, r) in o.terms.flatMap reads do
    for q in each ⟨0, 1, #[], 1, 1⟩ [a] [⟨1, [], []⟩] do w := w.set! (place (q.1.headD 0) r) 1
  let runs := lines.filterMap fun (_, _, o) => match o.terms with | [t@⟨_, [], [f, g]⟩] => if f = g then (reads t).head?.map fun a => (a.1.c, a.1.most) else none | _ => none
  let known : FewRows := ⟨first, w.size, w, w.size, w.size⟩
  let wanted := par (fun (ts, head, o) => match o.terms with
    | [t] => let rs := reads t
      if t.bound ≠ [] ∧ rs.length = t.fs.length ∧ head.length ≤ 1 ∧ t.free.all (·.top = 1) ∧ rs.all (t.bound ⊆ ·.1.vars) then
        let rest := opened head ts.tail; some (t, rs, o.head, ((FewRows.sums (each known rest.head rest.terms)).toList.map fun q => (q.1.headD 0, (-q.2).bmod m)).mergeSort (·.1 ≤ ·.1)) else none
    | _ => none) lines
  let mut next : Std.HashMap ℕ ℕ := {}
  for (t, rs, head, found) in wanted.reduceOption do
    let low := ((rs.find? (·.1.vars ⊆ t.bound)).getD (rs.headD (num 0, 0))).1; let run := ((runs.find? fun q => q.1 ≤ low.c ∧ low.c ≤ q.2).getD (low.c, 0)).1
    let tile := (byWeight low).filter (· ∈ t.bound); let bits := head.flatMap byWeight
    for (x, c) in found do for _ in [0:c.toNat] do
      let d := next.getD run 0; next := next.insert run (d + 1)
      let e := digitsOf tile d ++ digitsOf bits x
      for (a, r) in rs do
        w := w.set! (place (a.val fun v => let k := (e.lookup v).getD 0; if v ∈ t.bound then k else 1 - k) r) 0
        w := w.set! (place (a.val fun v => (e.lookup v).getD 0) r) 1
  return ⟨first, 8 * stride, w, stride, each'⟩
/-- Rows of words, if the layout narrows the format. -/
def labelled (m : ℕ) (laid : List Entry) (blank : Blank) : Option FewRows := if (neat laid).isEmpty then none else solve m laid blank
end KL.Bridge
