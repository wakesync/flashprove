-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Lots.lean: the test that a layout holds all tensors in the format whose masks ask no more tiles and pages than it has. -/
import KL.LotsKit
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge

/-- Where a term of an entry reads: at one place, or in the tile with this number. -/
structure Spot where
  (bound : List Var) (ties masks : List Factor) (a b : Aff) (tile : Option (ℕ × ℕ × List Aff))
/-- Untrusted, all of it. -/
structure Plan where
  (P : Estates) (M : Marks) (regions : Array Region) (pages : List Pages) (spot : Term → Spot) (made : Nm → Option ℕ) (rank : Nm → ℕ) (last : ℕ)
namespace Plan
variable (H : Plan) (m : ℕ)
def tiled (s : Spot) : Option (Region × Tiled × ℕ × List Aff) := s.tile.bind fun q => H.regions[q.1]?.bind fun R => R.shapes[q.2.1]?.map (R, ·, q.2)
/-- In tiles, a is the card and b the place in the tile. -/
def plot (s : Spot) : Plot := match H.tiled s with | some (_, x, _, ds) => ⟨s.ties, (s.a.scale H.P.W).add s.b, (num x.base).add (spelled ds)⟩ | none => ⟨s.ties, s.a, s.b⟩
def term (c : ℤ) (s : Spot) : Term := match H.tiled s with
  | some (R, _, n, ds) => ⟨c, s.bound ++ R.row :: R.along :: R.deal, s.ties ++ s.masks ++ (R.label H.M n ds R.tile ++ R.entry H.P.W s.a s.b)⟩ | none => ⟨c, s.bound, s.ties ++ s.masks ++ [(.leaf wts, [s.a, s.b])]⟩
def covering (s : Spot) : Term := match H.tiled s with | some (_, x, _, ds) => ⟨1, s.bound ++ x.piece.vars, s.ties ++ s.masks ++ x.piece.live H.M (spelled ds)⟩ | none => ⟨1, s.bound, s.ties ++ s.masks⟩
def cover (i : Bridge.Item) : Entry := { i.cover with body := [H.covering (H.spot i.t)] }
def itemsOf (once : Rules) (x : Entry) : List Bridge.Item := let o := x.opened m; let r := (once.within.find? fun q => q.1 = x.n ∧ x.spans q.2.1).map (·.2.2)
  o.terms.map fun t => ⟨x, o.head, t, H.plot (H.spot t), o.terms.length = 2, r⟩
def items (laid : List Entry) (once : Rules) : List Bridge.Item := (par (H.itemsOf m once) ((freed (proper laid)).filter (H.made ·.n = none))).flatten
/-- The runs of labels. -/
def runs : List (ℕ × ℕ) := H.regions.toList.flatMap (fun R => [(R.hot, R.tiles * R.shapes.length), (R.number, R.tiles * (2 * R.bits))]) ++ H.pages.map fun G => (G.words, G.count * (2 * G.bits))
def labels : List (Plot × List Aff) := H.runs.map fun q => let v := fresh (q.2 - 1) 0; (⟨[], shift q.1 v, num H.M.row⟩, [var v])
def lines : List Said := H.regions.toList.flatMap (fun R => R.lines H.M ++ R.marked H.M H.P.W) ++ H.pages.flatMap (·.lines H.M)
def demands : List Demand := H.regions.toList.map (·.demand H.M) ++ H.pages.map (·.demand H.M)
def spotted (shape : List ℕ) (i : Bridge.Item) : Bool := let s := H.spot i.t
  ([1, 2, 4, 8, 16, 32].any fun k => (re var (fun v => if 1 < k ∧ v.name = 2 ^ 55 + 1 then [fresh (v.top / k) 7, fresh (k - 1) 8] else [v]) (H.term i.t.coef s)).any (H.M.nil m {} [i.t, ·.neg])) ∧ (∀ f ∈ s.ties, f.1 = .tie 0) ∧ (∀ h ∈ i.head, ∀ v ∈ h.vars, v ∉ s.bound) ∧ (match H.tiled s with
    | some (R, x, _, ds) => (s.a.most < 8 ∧ s.b.most < R.span ∧ ds.length = x.bits ∧ ∀ d ∈ ds, d.most ≤ 1) ∧ ∀ v ∈ varsOf ((.tie 0, s.a :: s.b :: ds) :: s.ties ++ s.masks), v.name < 2 ^ 55
    | none => List.Forall₂ (· ≤ ·) [s.a.most, s.b.most] shape : Bool)
end Plan
def normal (m : ℕ) (q : Said) : Said := let a := thrice m {} q.1; (((a.cut (a.free.mapIdx fun i v => (v, [⟨v.top, i⟩]))).getD a).even guide m {}, q.2)
def hashL (q : Said) : UInt64 := q.1.terms.foldl (fun h t => mix h (hashT t)) (hash q.2)
def known (all : Array Entry) (N : Names) (ns : List Nm) : List Entry := ns.filterMap (all[N.number ·]?)
def spanned (arr : Array Bridge.Item) (gates : Std.HashSet ℕ) (K k : ℕ) (r : ℤ × ℤ) : Bool := arr[k]?.any (·.keeps r) ∨ (r.1 ≤ 0 ∧ 1 ≤ r.2) ∧ (gates.contains k ∨ arr.size ≤ k ∧ k < K)
def earlier (H : Plan) (xs : Array Entry) (N : Names) (n : Nm) (a : Ex) : Bool := let l := known xs N a.names; insideEx l a ∧ (∀ k ∈ a.names, k.kind = .weight) ∧ ∀ x ∈ l, H.rank x.n < H.rank n
def nilEx (M : Marks) (m : ℕ) (N : Names) (D : Defs) (a : Ex) : Bool := (lower m N a []).any (M.nil m D)
/-- Wherever the tensor may differ from 0, a is 0. -/
def behind (abs : List (Nm × List Ix × Nm × List Ix)) (uses : List (Nm × List Ix × Gates)) (free : Nm → Bool) (earlier : Nm → Ex → Bool) (nil : Ex → Bool) (x : Entry) (a : List Ix → Ex) : Bool :=
  (free x.n → abs.any fun q => q.1 = x.n ∧ x.spans q.2.1) ∧ ∀ u ∈ reasons abs uses x, (∀ g ∈ u.2, earlier x.n (.leaf g.1 g.2)) ∧ nil (u.2.foldr (fun g a => .leaf g.1 g.2 * a) (a u.1))
/-- But for the free tensors, entries other than 0 are listed, with their gates open. -/
def Used (uses : List (Nm × List Ix × Gates)) (free : Nm → Bool) (w : Tensors) : Prop := ∀ i k l, ¬ free ⟨.weight, i, k⟩ → w i k l ≠ 0 → ∃ q ∈ uses, q.1 = ⟨.weight, i, k⟩ ∧ ∃ e, Ok e ∧ vals e q.2.1 = l ∧ q.2.2.Open w e
def faults (H : Plan) (m : ℕ) (shape : List ℕ) (laid : List Entry) (zeros : List (List Aff)) (once : Rules) (uses : List (Nm × List Ix × Gates)) (free : Nm → Bool) (A : Laws) : List String :=
  let P := H.P; let M := H.M; let all := freed (proper laid); let items := H.items m laid once; let arr := items.toArray; let zs := once.zero.toArray; let xs := all.toArray
  let E := laid ++ items.map H.cover; let N := namesOf (all ++ items.map H.cover); let D := Defs.addAll {} (par (entryDef N E (· = wts)) N.all.toList).reduceOption
  let abs := absorbers once; let nil := nilEx M m N D
  let K := items.length + H.labels.length; let beyond := [shape.getD 0 0, H.last]; let made := (par (normal m) H.lines).toArray; let seat := Std.HashMap.ofList (made.toList.map hashL).zipIdx
  let runs := Std.HashSet.ofList A.runs; let needs := Std.HashSet.ofList A.needs; let gates := Std.HashSet.ofList (M.all.toList.map (·.item))
  let span := spanned arr gates K; let earlier := earlier H xs N; let behind := behind abs uses free earlier nil
  need ((P.apart ∧ 0 < P.W ∧ shape.length = 2 ∧ 8 * P.W ≤ shape.getD 0 0 + 1 ∧ M.row ≤ shape.getD 1 0 ∧ ∀ x ∈ P.all.toList, x.2.2 ≠ 0) ∧
    ∀ a ∈ zeros, let r := a.getD 1 (num 0); (r.most < P.r.first ∨ P.r.first < r.c) ∧ ∀ x ∈ P.all.toList, x.2.2 = 1 ∨ x.2.1 < P.W * r.c ∨ P.W * (r.most + 1) ≤ x.1) (fun _ => "estates") ++
  need ((∀ g ∈ M.all.toList, runs.contains (g.n, g.top) ∧ (∀ c ∈ g.next, (M.find (num c)).any fun g' => g'.c = c ∧ needs.contains (g.n, g'.n)) ∧ arr[g.item]?.any fun i => let s := H.spot i.t
      (i.x.n = g.n ∧ tops i.x.axes = [g.top] ∧ ¬ i.two ∧ s.tile = none ∧ s.ties = [] ∧ s.b = num M.row) ∧ (g.top = 0 ∧ i.head.map Aff.most = [0] ∧ s.a = num g.c ∨ s.a.vars.any fun v => i.head = [var v] ∧ v.top = g.top ∧ s.a = shift g.c v)) ∧
    ∀ c ∈ M.ones, (M.find (num c)).any fun g => g.c = c ∧ g.n ∈ A.ones) (fun _ => "masks") ++
  need ((∀ G ∈ H.pages, G.fits M) ∧ ∀ q ∈ H.labels.zipIdx, P.placed beyond (items.length + q.2) q.1) (fun _ => "labels") ++
  (H.regions.toList.zipIdx.flatMap fun (R, j) => let col (n : ℕ) : Aff := ⟨0, [(P.W, fresh 7 0), (1, fresh (n - 1) 1)]⟩
    need (R.fits M P.W ∧ (∀ r < R.rows, R.dealt (R.first + r) ≤ shape.getD 1 0 ∧ P.owner (col P.W) (num (R.dealt (R.first + r))) = some (K + j + 2)) ∧
      (∀ x ∈ R.shapes, P.owner (col R.span) (shift x.base (fresh (2 ^ x.bits - 1) 2)) = some (x.item + 2)) ∧
      ∀ q ∈ R.ranges, (q.1.Nodup ∧ q.2.1 ≤ 0 ∧ 0 ≤ q.2.2) ∧ ∀ n ∈ q.1, R.shapes[n]?.any (span ·.item q.2)) fun _ => s!"region {j}") ++
  (par (fun q => need (closed P m span q ∨ q.2 = (0, 0) ∧ M.nil m {} q.1.terms ∨ 0 < q.2.1 ∧ lone P m arr q ∨ let z := normal m q; made[seat.getD (hashL z) 0]? = some z) fun _ => s!"a tidy line {q.2} {showE toString (thrice m {} q.1)}") (neat laid)).flatten ++
  (par (fun (i, k) => need (P.placed beyond k (i.s, i.head) ∧ H.spotted m shape i) (fun _ => s!"places of {i.x.n.layer}:{i.x.n.key}") ++ need (if i.x.gated then
      (entryDef N E (· = wts) i.cover.n).any (fun d => d.2.head.map tidyA = i.head.map tidyA ∧ d.2.terms = (H.cover i).body) ∧ behind i.x (1 - .leaf i.cover.n ·)
      else M.nil m {} [H.covering (H.spot i.t), ⟨-1, [], []⟩]) fun _ => s!"cover of {i.x.n.layer}:{i.x.n.key}") items.zipIdx).flatten ++
  (par (fun x => need ((laid.find? (·.n = x.n)).any (fun y => y.groups = x.groups ∧ y.body = x.body) ∧ (entryDef N E (· = wts) x.n).isSome ∧ (match H.made x.n with
      | some k => zs[k]?.any fun a => nil a ∧ (match a with | .add (.leaf n ixs) b => n = x.n ∧ x.spans ixs ∧ earlier n b | _ => false : Bool)
      | none => (x.opened m).terms.map Term.coef ∈ [[(1 : ℤ)], [1, 65536], [65536, 1]] ∨ (x.opened m).terms = [] ∧ behind x fun _ => 1 : Bool)) fun _ => s!"{x.n.layer}:{x.n.key}") all).flatten
end KL.Lots
