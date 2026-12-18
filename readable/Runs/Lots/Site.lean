-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Even
/- A class's layout in normal form: each tensor by the spots of KL/Lots, and the test of KL/Lots piece by piece, fit for the kernel. -/
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
inductive Tree (α : Type) | nil | node (l : Tree α) (x : α) (r : Tree α)
namespace Tree
variable {α : Type}
def onto : Tree α → List α → List α | nil, t => t | node l x r, t => l.onto (x :: r.onto t)
def toList (T : Tree α) : List α := T.onto []
/-- The last entry whose key isn't over k, if the keys rise. -/
def last (key : α → ℕ) (k : ℕ) : Tree α → Option α → Option α | nil, y => y | node l x r, y => bif Nat.ble (key x) k then r.last key k (some x) else l.last key k y
def all (p : α → Bool) : Tree α → Bool | nil => true | node l x r => l.all p && (p x && r.all p)
end Tree
def pick {α : Type} (ls : List (List α)) (k : ℕ) : Option α := ls[k / 4096]?.bind (·[k % 4096]?)
def code (n : Nm) : ℕ := n.layer * 2 ^ 64 + n.key.toByteArray.data.toList.foldl (fun h b => (h * 257 + b.toNat) % 2305843009213693951) 0
def counts : ℕ → List ℕ → ℕ → Bool | i, [], n => Nat.beq i n | i, k :: l, n => Nat.beq i k && counts (k + 1) l n
def rising {α : Type} (lo hi : α → ℕ) : ℕ → List α → Bool | _, [] => true | i, x :: l => Nat.ble i (lo x) && (Nat.ble (lo x) (hi x) && rising lo hi (hi x + 1) l)

/-- A tensor lies at numbered spots, or repeats others by a rule. The rest are hints. -/
structure Lot where
  (n : Nm) (groups : List (List Var)) (spots : List (ℕ × ℤ × Spot)) (body : List Term)
  (code first rank : ℕ) (rule range : Option ℕ) (under : List ℕ) (used : Bool)
inductive Line | range (a b : Aff) (lo hi : ℤ) | bit (a b : Aff) | masks (ts : List Term)
def Line.said : Line → Said
  | range a b lo hi => (⟨none, [], [one (.leaf wts, [a, b])]⟩, lo, hi) | bit a b => zero [⟨1, [], [(.leaf wts, [a, b]), (.leaf wts, [a, b])]⟩, one (.leaf wts, [a, b]) (-1)] | masks ts => zero ts
structure Site where
  (columns rows row W each last items : ℕ) (ones : List ℕ) (marks : Tree (Mark × ℕ × List ℕ)) (estates : Tree (ℕ × ℕ × ℕ)) (regions : List Region) (pages : List Pages) (lots : Tree Lot)
  (zero : List (List Ex)) (within : List (List (Nm × List Spec.Ix × ℤ × ℤ))) (runs : List (List (Nm × ℕ))) (needs : List (List (Nm × Nm)))
namespace Site
variable (C : Site)
def M : Marks := ⟨C.row, ⟨C.marks.toList.map (·.1)⟩, C.ones⟩
def P : Estates := ⟨⟨C.row, 1, #[], 1, C.each⟩, C.W, ⟨C.estates.toList⟩⟩
def H : Plan := ⟨C.P, C.M, ⟨C.regions⟩, C.pages, fun _ => ⟨[], [], [], num 0, num 0, none⟩, fun _ => none, fun _ => 0, C.last⟩
def entry (x : Lot) : Entry := ⟨x.n, x.groups, x.spots.map (fun s => C.H.term s.2.1 s.2.2) ++ x.body⟩

def find (a : Aff) : Option Mark := ((C.marks.last (·.1.c) a.c none).map (·.1)).filter fun g => g.c ≤ a.c ∧ a.most ≤ g.c + g.top
def owner (a b : Aff) : Option ℕ := let h := C.P.hull a b; ((C.estates.last (·.1) h.1 none).filter fun x => h.2.2 ∧ x.1 ≤ h.1 ∧ h.1 ≤ h.2.1 ∧ h.2.1 ≤ x.2.1).map (·.2.2)
def look (n : Nm) : Option Lot := C.lots.last (·.code) (code n) none
def mark : Factor → Option (Aff × Mark) | (.leaf _, [a, b]) => if b = num C.row then (C.find a).map (a, ·) else none | _ => none
def leads (z : ℕ) : ℕ → ℕ → Bool | 0, c => c = z | n + 1, c => c = z ∨ (C.find (num c)).any fun g => g.c = c ∧ g.next.any (leads z n)
def implied (fs : List Factor) (f : Factor) : Bool := (C.mark f).any fun (b, F) => (b.most = F.c ∧ C.ones.any (C.leads F.c 4)) ∨ fs.any fun g => (C.mark g).any fun (a, G) =>
  G.c = F.c ∧ b.c ≤ a.c ∧ (∀ v ∈ b.vars, b.weight v ≤ a.weight v) ∨ b.most = F.c ∧ C.leads F.c 4 G.c
def absorb (done : List Factor) : List Factor → List Factor | [] => done | f :: l => absorb (if C.implied (done ++ l) f then done else f :: done) l
variable (m : ℕ)
def rounds (G : Ev.Guide) (D : Ev.Defs) : ℕ → List Term → List Term
  | 0, ts => ts | _, [] => []
  | n + 1, ts => rounds G D n ((Ev.Eqn.opened G m D ⟨none, [], ts⟩).terms.map fun t => if ∀ i ∈ ids [t], i < far then { t with fs := C.absorb [] t.fs } else t)
def nil (D : Ev.Defs) (ts : List Term) : Bool := let r := C.rounds m Ev.guide D 4 ts
  r = [] ∨ ((r.flatMap fun t => (varsOf (t.fs.filter (·.1 = .tie 0))).filter fun v => v ∉ t.bound ∧ v.top < 64 ∧ v.top + 1 ∉ [2, 4, 8, 16, 32, 64]).take 1).any fun v =>
    (List.range (v.top + 1)).all fun i => (Ev.Eqn.sub (update var v (num i)) ⟨none, [], r⟩).any (C.rounds m Ev.guide D 4 ·.terms = [])
def nilEx (E : List Entry) (a : Ex) : Bool := let all := E.map (·.n); let N : Names := ⟨⟨all⟩, all.idxOf⟩
  (Ev.lower m N a []).any (C.nil m ((all.filterMap (entryDef N E (· = wts))).map fun q => (q.1, ⟨q.2.cond, q.2.head, q.2.terms⟩)))
def known (a : Ex) : List Lot := a.names.filterMap C.look
def earlier (x : Lot) (a : Ex) : Bool := let l := C.known a; insideEx (l.map C.entry) a ∧ (∀ k ∈ a.names, k.kind = .weight) ∧ ∀ y ∈ l, y.rank < x.rank
def cover (x : Lot) (s : Spot) : Entry := ⟨⟨.data, 0, ""⟩, x.groups, [C.H.covering s]⟩
def gates (u : Gates) (a : Ex) : Ex := u.foldr (fun g a => .leaf g.1 g.2 * a) a
/-- Where the gates are open, each spot is live. -/
def behind (x : Lot) (u : List Spec.Ix × Gates) : Bool := C.earlier x (gates u.2 1) ∧ x.spots.all fun s => C.nilEx m (C.cover x s.2.2 :: (C.known (gates u.2 1)).map C.entry) (gates u.2 (1 - .leaf ⟨.data, 0, ""⟩ u.1))
def down (a : Aff) : Aff := ⟨a.c, a.ms.insertionSort (·.1 ≥ ·.1)⟩
def plot (s : Spot) : Plot := let x := C.H.plot s; ⟨x.fs, down x.a, down x.b⟩
def placed (k : ℕ) (c : Plot × List Aff) : Bool := let s := c.1
  (steep s.a.ms ∧ steep s.b.ms ∧ (s.a.most ≤ C.columns ∧ s.b.most ≤ C.last) ∧ ∀ h ∈ c.2, h.vars ⊆ s.a.vars ++ s.b.vars ++ varsOf s.fs) ∧
  (C.P.pieces s).any fun l => (l.map (·.1.take 2)).Nodup ∧ l.all fun q => let x := Estates.piece s q.1; C.owner x.1 x.2 = some (k + 2)
def spotted (x : Lot) (s : Spot) : Bool := (∀ f ∈ s.ties, f.1 = .tie 0) ∧ (∀ v ∈ x.groups.flatten, v ∉ s.bound) ∧ (C.H.covering s).free ⊆ x.groups.flatten ∧ (match C.H.tiled s with
    | some (R, x, _, ds) => (s.a.most < 8 ∧ s.b.most < R.span ∧ ds.length = x.bits ∧ ∀ d ∈ ds, d.most ≤ 1) ∧ ∀ v ∈ varsOf ((.tie 0, s.a :: s.b :: ds) :: s.ties ++ s.masks), v.name < 2 ^ 55
    | none => s.a.most ≤ C.columns ∧ s.b.most ≤ C.rows : Bool)
def range (x : Lot) : Option (ℤ × ℤ) := ((x.range.bind (pick C.within)).filter fun q => q.1 = x.n ∧ (C.entry x).spans q.2.1).map (·.2.2)
def keeps (x : Lot) (c : ℤ) (q : ℤ × ℤ) : Bool := let two := x.spots.length = 2
  (q.1 ≤ 0 ∧ 0 ≤ q.2) ∧ if two ∧ c = 1 then q.1 ≤ -32896 ∧ 32639 ≤ q.2 else (C.range x).any fun r => q.1 ≤ digit two c r.1 ∧ digit two c r.2 ≤ q.2
def span (k : ℕ) (r : ℤ × ℤ) : Bool := (r.1 ≤ 0 ∧ 1 ≤ r.2) ∧ C.items ≤ k ∧ k < C.items + (2 * C.regions.length + C.pages.length) ∨
  (C.lots.last (·.first) k none).any fun x => x.spots.any fun s => s.1 = k ∧ (C.keeps x s.2.1 r ∨ (r.1 ≤ 0 ∧ 1 ≤ r.2) ∧ (C.find (num s.2.2.a.c)).any (·.item = k))
def free (n : Nm) : Bool := (C.look n).all (!·.used)

/-! ## The tests -/
def lot (x : Lot) : Bool := let y := C.entry x
  ((x.n.kind = .weight ∧ code x.n = x.code) ∧ x.groups.flatten.Nodup ∧ (∀ t ∈ y.body, t.free ⊆ x.groups.flatten)) ∧ (match x.rule with
  | some k => (pick C.zero k).any fun a => (match a with | .add (.leaf n ixs) b => (n = x.n ∧ y.spans ixs ∧ C.earlier x b) ∧ C.nilEx m (y :: (C.known b).map C.entry) a | _ => false : Bool)
  | none => (x.body = [] ∧ x.spots.map (·.2.1) ∈ [[(1 : ℤ)], [1, 65536], [65536, 1]]) ∧
      (x.spots.all (fun s => C.H.covering s.2.2 = ⟨1, [], []⟩) ∨ x.used ∧ ¬C.free x.n ∨ let l := absorbers ⟨x.under.filterMap (pick C.zero), [], []⟩
        l.head?.any fun q => y.spans q.2.1 ∧ (∀ u ∈ l, u.1 = x.n ∧ u.2.1.map affOf = q.2.1.map affOf) ∧ C.behind m x (q.2.1, l.map (·.2.2))) : Bool) ∧
  x.spots.all fun s => C.placed s.1 (C.plot s.2.2, x.groups.map radix) ∧ C.spotted x s.2.2
def use (q : Nm × List Spec.Ix × Gates) : Bool := (C.look q.1).any fun x => x.n = q.1 ∧ (x.used → C.behind m x q.2)
def marked (q : Mark × ℕ × List ℕ) : Bool := let g := q.1
  pick C.runs q.2.1 = some (g.n, g.top) ∧ (g.next.all fun c => (C.find (num c)).any fun g' => g'.c = c ∧ q.2.2.any (pick C.needs · = some (g.n, g'.n))) ∧ (C.look g.n).any fun x => match x.spots with
    | [(k, _, s)] => (k = g.item ∧ x.n = g.n ∧ s.tile = none ∧ s.ties = [] ∧ s.b = num C.row) ∧ (g.top = 0 ∧ x.groups = [[]] ∧ s.a = num g.c ∨ s.a.vars.any fun v => x.groups = [[v]] ∧ v.top = g.top ∧ s.a = shift g.c v)
    | _ => false
def line : Line → Bool
  | .range a b lo hi => (lo ≤ 0 ∧ 0 ≤ hi) ∧ (C.owner a b).any fun k => k = 1 ∨ C.span (k - 2) (lo, hi)
  | .bit a b => (C.owner a b).any fun k => k = 1 ∨ C.span (k - 2) (0, 1)
  | .masks ts => C.nil m ([] : List _) ts
def fits (bits : ℕ) (s : Piece) : Bool := s.at.most < 2 ^ bits ∧ s.named.all fun q => q.1.mask.all fun k => (C.find ⟨k.1, [(k.2, q.2)]⟩).isSome
def counted (s : Piece) : List Count := s.named.map fun q => (q.1.mask.bind fun k => (C.find ⟨k.1, [(k.2, q.2)]⟩).map fun g => ⟨g.n, k.1 - g.c, k.2, q.1.top⟩).getD ⟨none, 0, 0, q.1.top⟩
def demands : List Demand := C.regions.map (fun R => ⟨R.tiles, R.shapes.map (C.counted ·.piece)⟩) ++ C.pages.map fun G => ⟨G.count, G.pieces.map C.counted⟩
def paged (G : Pages) : Bool := (0 < G.count ∧ 0 < G.bits ∧ G.bits ≤ 64 ∧ G.blank < 2 ^ G.bits) ∧ G.pieces.all (C.fits G.bits)
def region (q : Region × ℕ) : Bool := let R := q.1; let col (n : ℕ) : Aff := ⟨0, [(C.W, fresh 7 0), (1, fresh (n - 1) 1)]⟩
  ((0 < R.rows ∧ 0 < R.high ∧ 0 < R.span ∧ R.span * R.high ≤ C.W ∧ R.first + R.rows ≤ 8 * R.each ∧ R.shapes ≠ [] ∧ R.bits ≤ 64) ∧ R.shapes.all fun x => 0 < x.bits ∧ x.bits ≤ R.bits ∧ C.fits x.bits x.piece) ∧
  ((List.range R.rows).all fun r => R.dealt (R.first + r) ≤ C.rows ∧ C.owner (col C.W) (num (R.dealt (R.first + r))) = some (C.items + (2 * C.regions.length + C.pages.length) + q.2 + 2)) ∧
  (R.shapes.all fun x => C.owner (col R.span) (shift x.base (fresh (2 ^ x.bits - 1) 2)) = some (x.item + 2)) ∧
  R.ranges.all fun q => (q.1.Nodup ∧ q.2.1 ≤ 0 ∧ 0 ≤ q.2.2) ∧ q.1.all fun n => R.shapes[n]?.any (C.span ·.item q.2)
def ordered (ones : List Nm) : Bool := (rising (·.1) (·.2.1) 0 C.estates.toList && rising (·.1.c) (fun g => g.1.c + g.1.top) 0 C.marks.toList && rising (·.code) (·.code) 0 C.lots.toList) &&
  (counts 0 (C.lots.toList.flatMap (·.spots.map (·.1))) C.items && C.estates.all (·.2.2 ≠ 0)) && ((C.estates.toList.drop (2 ^ 14)).isEmpty && (C.marks.toList.drop (2 ^ 12)).isEmpty) &&
  (0 < C.W ∧ 8 * C.W ≤ C.columns + 1 ∧ C.row ≤ C.rows ∧ C.ones.all fun c => (C.find (num c)).any fun g => g.c = c ∧ g.n ∈ ones)
structure Passes (ones : List Nm) (uses : List (Nm × List Spec.Ix × Gates)) : Prop where
  ordered : C.ordered ones = true
  lots : C.lots.all (C.lot m) = true
  uses : uses.all (C.use m) = true
  marks : C.marks.all C.marked = true
  pages : C.pages.all C.paged = true
  regions : C.regions.zipIdx.all C.region = true
  labels : C.H.labels.zipIdx.all (fun q => C.placed (C.items + q.2) q.1) = true
end Site
end KL.Lots
