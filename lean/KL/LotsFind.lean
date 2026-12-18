-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsFind.lean: masks, tiles, pages and owners, read off a layout. Untrusted. -/
import KL.Lots
namespace KL.Lots
open _root_.KL.Even Spec Bridge
def leaves (t : Term) : List (Aff × Aff) := t.fs.filterMap fun | (.leaf _, [a, b]) => some (a, b) | _ => none
def pieceOf (m : ℕ) (y : Var) (t : Term) : Piece := let tie := t.fs.find? fun f => f.1 = .tie 0 ∧ var y ∈ f.2.map tidyA; let a := (tie.bind (·.2.find? (tidyA · ≠ var y))).getD (num 0)
  let o := thrice m {} ⟨none, [a], [⟨1, t.bound.filter (· ∉ a.vars), t.fs.filter (some · ≠ tie)⟩]⟩; let h := tidyA (o.head.headD a); let ls := (o.terms.flatMap leaves).map (·.1)
  ⟨h.c, (h.ms.map fun q => ⟨q.1, q.2.top, (ls.find? (q.2 ∈ ·.vars)).map fun l => (l.c, l.weight q.2)⟩) ++ (ls.filter (·.ms.all (·.2.top = 0))).map fun l => ⟨0, 0, some (l.c, 0)⟩⟩
/-- A line on labels: the first place of the one-hot, if any, and of the bits; how many tiles and bits. -/
def labelLine (m : ℕ) (q : Said) : Option (Var × Option ℕ × ℕ × ℕ × ℕ) := match q.1.terms.head?.map (·.free.eraseDups) with
  | some [y] => match thrice m {} ⟨none, [var y], q.1.terms.take 1⟩ with
    | ⟨_, _, [t@⟨1, [v], _⟩]⟩ => let ls := (leaves t).map (·.1); let (hot, bits) := ls.partition (·.vars = [v])
      if q.2 = (0, 0) ∧ ls.length = t.fs.length ∧ bits ≠ [] ∧ t.free.all (·.top = 1) ∧ ls.all (v ∈ ·.vars) then some (y, hot.head?.map (·.c), bits.foldl (min · ·.c) (2 ^ 99), v.top + 1, bits.length) else none
    | _ => none
  | _ => none
def plan (m : ℕ) (shape : List ℕ) (laid : List Entry) (once : Rules) (A : Laws) : Plan := Id.run do
  let all := freed (proper laid); let W := (shape.headD 0 + 1) / 8; let opened := par (fun x => (x, x.opened m)) all; let runs := Std.HashMap.ofList A.runs
  let N := namesOf (proper laid); let D := Defs.addAll {} (par (entryDef N laid (· = wts)) N.all.toList).reduceOption
  let made : Std.HashMap Nm (ℕ × List Nm) := .ofList (par (fun | (a@(.add (.leaf n _) b), k) => if n.kind = .weight ∧ (n ∈ runs → b.names = []) ∧ n ∉ b.names ∧ b.names.all (·.kind = .weight) ∧ nilBy ⟨⟨0, 1, #[], 1, 1⟩, 1, #[]⟩ m N D a then some (n, k, b.names) else none | _ => none) once.zero.zipIdx).reduceOption
  let gated := Std.HashSet.ofList ((all.filter fun x => x.gated ∨ x.body = [] ∧ ¬ x.n.gate).map (·.n))
  let rec rank : ℕ → Nm → ℕ | 0, _ => 0 | f + 1, n => match made[n]? with | some q => q.2.foldl (fun r k => max r (rank f k + 1)) 1 | none => if n ∈ gated then 50 else 0
  let terms := ((opened.filter (·.1.n ∉ made)).flatMap fun q => q.2.terms.map (q.1, ·)).zipIdx
  let gates := terms.filterMap fun ((x, t), k) => runs[x.n]?.bind fun top => (leaves t).head?.map fun l => (x.n, l.1.c, top, k, l.2.c)
  let row := gates.head?.elim 0 (·.2.2.2.2); let place := Std.HashMap.ofList (gates.map fun g => (g.1, g.2.1))
  let next := A.needs.foldl (fun (h : Std.HashMap Nm (List ℕ)) q => h.insert q.1 (place[q.2]?.toList ++ h.getD q.1 [])) {}
  let M : Marks := ⟨row, ((gates.map fun g => (⟨g.2.1, g.2.2.1, g.1, next.getD g.1 [], g.2.2.2.1⟩ : Mark)).mergeSort (·.c ≤ ·.c)).toArray, A.ones.filterMap (place[·]?)⟩
  let found := (par (fun q => (labelLine m q).map fun l => (l.2, (q.1.terms.tail.take (if l.2.1.isSome then 1 else q.1.terms.length / 2)).map (pieceOf m l.1))) (neat laid)).reduceOption
  let pages := found.filterMap fun ((hot, c, n, bits), ps) => if hot.isSome then none else some (⟨c, n, bits, ps.getLast?.elim 0 (·.base), ps.dropLast⟩ : Pages)
  let covers := (found.filterMap fun ((hot, c, n, bits), ps) => hot.map (c, ·, n, bits, ps.headD ⟨0, []⟩)).mergeSort fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 ≤ b.2.1
  let groups := covers.splitBy (·.1 = ·.1)
  let hots : Std.HashMap ℕ (ℕ × ℕ) := .ofList (groups.zipIdx.flatMap fun (g, j) => g.zipIdx.map fun (c, n) => (c.2.1, j, n))
  let hotOf (t : Term) := (leaves t).findSome? fun l => if l.2 = num row ∧ l.1.ms ≠ [] then hots[l.1.c]?.map (l.1, ·) else none
  let owners : Std.HashMap (ℕ × ℕ) (Entry × ℕ) := .ofList (terms.filterMap fun ((x, t), k) => (hotOf t).map (·.2, x, k))
  let lines := par (fun q => ((thrice m {} q.1).terms, q.2)) ((neat laid).filter (·.2 ≠ (0, 0)))
  let ranges := lines.filterMap fun (ts, r) => let l := ts.filterMap hotOf; l.head?.map fun h => (h.2.1, l.map (·.2.2), r)
  let mut base := shape.getD 1 0 + 9; let mut regions : Array Region := #[]
  for (g, j) in groups.zipIdx do
    let mut shapes := []
    for (c, n) in g.zipIdx do shapes := (⟨c.2.2.2.1, c.2.2.2.2, base, owners[(j, n)]?.elim 0 (·.2)⟩ : Tiled) :: shapes; base := base + 2 ^ c.2.2.2.1
    let t := (owners[(j, 0)]?.bind (·.1.body.head?)).getD ⟨0, [], []⟩; let b := (((leaves t).find? (·.2.c ≠ row)).getD (num 0, num 0)).2; let c := b.ms.find? fun q => q.1 = 1 ∧ q.2.top = 7
    let tie := (t.fs.find? fun f => f.1 = .tie 0 ∧ f.2.any fun a => c.any (·.2 ∈ a.vars)).elim [] (·.2); let (own, other) := tie.partition fun a => c.any (·.2 ∈ a.vars)
    let other := other.headD (num 0); let rows := other.most - other.c + 1; let T := g.head?.elim 1 (·.2.2.1)
    regions := regions.push ⟨b.c, ((own.headD (num 0)).most + 1) / 8, other.c, rows, W / (T / rows), T / rows, g.head?.elim 0 (·.2.1), g.head?.elim 0 (·.1), g.foldl (max · ·.2.2.2.1) 0, shapes.reverse, (ranges.filter (·.1 = j)).map (·.2)⟩
  let spot (t : Term) : Spot := let ls := leaves t; let ties := t.fs.filter (·.1 = .tie 0)
    let body := ((ls.find? (·.2 ≠ num row) <|> ls.find? (M.find ·.1 = none)) <|> ls.head?).getD (num 0, num 0); let masks := (t.fs.filter (M.mark · ≠ none)).erase (.leaf wts, [body.1, body.2])
    match (hotOf t).bind fun h => regions[h.2.1]?.map (h, ·) with
    | none => ⟨t.bound, ties, masks, body.1, body.2, none⟩
    | some (h, R) => let gone := h.1.vars ++ body.2.vars; let T := R.tiles; let a := body.1.part (·.2 ∉ gone) body.1.c
      let bits := (ls.filter fun l => l.2 = num row ∧ R.number ≤ l.1.c ∧ l.1.c < R.number + 2 * T * R.bits).mergeSort (·.1.c ≤ ·.1.c)
      ⟨t.bound.filter (· ∉ gone), ties.filter (varsOf [·] |>.all (· ∉ gone)), masks, ⟨a.c / W, (a.ms.filter (W ≤ ·.1)).map fun q => (q.1 / W, q.2)⟩, a.part (·.1 < W) (a.c % W),
        some (h.2.1, h.2.2, bits.map fun l => ⟨(l.1.c - R.number) / T % 2, (l.1.ms.filter (·.2 ∉ gone)).map fun q => (q.1 / T, q.2)⟩)⟩
  let of (each : ℕ) (l : List (ℕ × ℕ × ℕ)) : Estates := ⟨⟨row, 1, #[], 1, each⟩, W, (l.mergeSort (·.1 ≤ ·.1)).foldl (fun a x => match a.back? with
    | some y => if x.1 ≤ y.2.1 ∨ x.1 = y.2.1 + 1 ∧ x.2.2 = y.2.2 ∧ 1 < y.2.2 then a.pop.push (y.1, max x.2.1 y.2.1, max x.2.2 y.2.2) else a.push x | none => a.push x) #[]⟩
  let H : Plan := ⟨of 0 [], M, regions, pages, spot, (made[·]?.map (·.1)), rank 5, base⟩
  let ts : List Term := terms.map (·.1.2) ++ lines.flatMap (·.1); let ends : List ℕ := H.runs.map (fun q => q.1 + q.2 - 1) ++ ts.flatMap fun t => ((leaves t).filter (·.2 = num row)).map (·.1.most)
  let each := ends.foldl (fun a b => max a (b % W + 1)) 0; let P := of each []
  let hulls (k : ℕ) (s : Plot) := ((P.pieces s).getD []).map fun q => let x := Estates.piece s q.1; let h := P.hull x.1 x.2; (h.1, h.2.1, k)
  let K := terms.length + H.labels.length
  return { H with P := of each ((par (fun (s, k) => hulls (k + 2) s) (terms.map (fun q => H.plot (spot q.1.2)) ++ H.labels.map (·.1)).zipIdx).flatten ++ (par (·.1.flatMap fun t => (P.plot t).elim [] (hulls 1)) lines).flatten ++
    regions.toList.zipIdx.flatMap fun (R, j) => ((List.range R.rows).map fun r => let x := W * R.dealt (R.first + r); (x, x + W - 1, K + j + 2)) ++ R.shapes.map fun x => (W * x.base, W * (x.base + 2 ^ x.bits) - 1, x.item + 2)) }
end KL.Lots
