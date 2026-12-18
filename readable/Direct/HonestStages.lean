-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the honest prover knows of the stages. -/
import Direct.HonestSpot
import Direct.BinarySure
import Direct.IndexLayer
import Direct.FingerprintFacts
import Direct.QueryFold
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount

/-- The first number of a rider, the words under roots, and the worth of the masked terms on the last u, but for the copies'. -/
structure Aside where
  (base : Set ℕ) (Ω : Hid → Hashes) (onU : Hid → F)
namespace Spot'
variable (a : Spot') (g : Aside)
abbrev θ := a.L.tables
/-- In all states on the path. -/
def Right (t : Table.V) : Prop := t.Plain ∧ t.id < a.s.count ∧ ∀ h, a.L.path h → clip (t.slab.shape c) (a.θ h t.id) = a.θ h t.id ∧ t.Clean (a.θ h)
def Fair (t : Table.V) : Prop := t.Housable ∧ t.id < a.s.count ∧ ∀ h, a.L.path h → clip (t.slab.shape c) (a.θ h t.id) = a.θ h t.id ∧ t.Lives (a.θ h)
def _root_.Readable.Owed.V.onU (y : Owed.V) (h : Hid) : Row F := fun side n => y.A.dot y.W (y.A.signed Setting.string c (Mind.signs h) side n)
structure Veils (x : OnU.V) (f : Folded.V) (L : Layout) (H : Row F) : Prop where
  (lies : Lies L f) (lies' : f.Lies L) (pages : ∀ y ∈ x.pages, y.Fits L f)
  u : Even f.u.key ∧ a.s.Fixed f.u.key ∧ ∀ y card side b i, f.u.entry y [card, side, b, i] = L.start y [card, side, b, i]
  sheet : ∃ y ∈ a.o.sheets, y.all.key = f.u.key ∧ 0 < y.maskedWeights ∧ y.grain = 2 * block
  stage : x.stage ≤ a.w.2.d.queries.size ∧ a.w.2.d.queries.size ≤ x.stage + 1 ∧ ∀ q ∈ a.w.2.d.queries[x.stage]?, q.toFolded = f
  matrix : a.w.2.i.signs.isSome ∧ x.syndromes.A ∈ matrices ∧ x.syndromes.A.Fits c ∧ L.numbers ≤ x.syndromes.A.places
  weights : ∀ h, (a.L.mind.get "stage" 5 h [·, ·]) = H + x.syndromes.onU h
  worth : ∀ h (D : Decoding) μ, a.L.Allows h D μ → let u := L.row (f.u.at μ); g.onU h = L.dot (H + x.syndromes.onU h) u -
    2⁻¹ * x.syndromes.weight [] * ∑ side ∈ range L.sides, ∑ n ∈ range x.syndromes.A.places, x.syndromes.onU h side n +
    ((x.pages.map (·.worth L f u (u * u))).sum + a.w.1.owed)
  chain : ∀ [Judge] (r : Reduced.V) (p : PointOfU.V) (s : State), s.Fine → r.weights[0]!.shape = [c] →
    (∀ card < c, ∀ i < 512 / c, p.low [512 / c * card + i] =
      Reduced.coef.V r 1 * Reduced.eq.V r 0 card * eqAtV (r.points[2]!.take (log2 (512 / c))) i) →
    wp (x.chain r p) s fun _ s' => Gains s s' fun _ => L.dot H p.row
abbrev Gathers (S : Stages.V) : Prop := S.Housing g.base a.s.count ∧ ∀ R ∈ S.regions, ∀ h, a.θ h R.id = R.gather (a.θ h)
/-- **The invariant** of I, B and S. -/
structure Steady : Prop extends a.Base where
  b : a.w.2.b.Sure g.Ω a.o a.s a.L ∧ ∀ h (D : Decoding) μ, a.Means h D μ → a.L.valid h → a.w.2.b.Owes g.Ω a.L h μ
  hashed : ∀ t ∈ a.w.2.b.hashed, t.id < a.s.count ∧ ∀ h, ∀ card < c, ∀ j1 < t.J1, ∀ x < t.A, ∀ k < t.J2 * t.rows / 2,
    g.Ω h t card j1 x k = a.L.mind.tableWord h t card j1 x k
  i : a.w.2.i.Fine a.s ∧ ∀ h (D : Decoding) μ, a.L.Allows h D μ → a.w.2.i.Laid a.o
  signs : ∀ q ∈ a.w.2.i.signs, a.L.Has q.2 Mind.signs ∧ ∃ y ∈ a.o.sheets[q.1.number]?, a.o.bounds q.1.number + a.w.2.b.holds q.1.number < y.held
  (base : g.base ≼ a.s.count) (plain : a.Gathers g a.w.1)
  weights : a.L.Settled (a.L.mind.get "stage" 5)
  onU : a.w.1.onU.elim (g.onU = fun _ => a.w.1.owed) fun x => ∃ L H, a.Veils g x a.w.1.before L H
def owing : Owing := fun h _ μ => a.w.2.i.owed μ + g.onU h
/-- The invariant, and the claim with the rider r. -/
def Stands (r : Hid → F) : Prop := a.Steady g ∧ a.Claim fun h D μ => a.owing g h D μ + r h
/-- Steps of stages lead from a to a'. -/
structure On (a' : Spot') (g' : Aside) : Prop where
  grown : a.L.Grown a'.L
  later : ∀ h (D : Decoding) μ, a'.L.Allows h D μ → a.o.Later μ a.s μ a'.o a'.s
  (own : a'.L.own = a.L.own) (count : a.s.count ≤ a'.s.count) (fixed : ∀ k, a.s.Fixed k → a'.s.Fixed k)
  odd : ∀ h k, a.s.Fixed k → a'.ν h k = a.ν h k
  registers : ∀ name ∉ ["next", "operand", "secret", "written", "rows", "stage", "masked weights", "table"], a'.L.mind.get name = a.L.mind.get name
  tables : ∀ id < a.s.count, ∀ h, a'.θ h id = a.θ h id
  (base : g'.base = g.base) (kept : a'.w.2.i.kept = a.w.2.i.kept) (hashed : ∀ h, a.w.2.b.Later (g.Ω h) a'.w.2.b (g'.Ω h))
  queries : ∀ k : ℕ, ∀ q ∈ a.w.2.d.queries[k]?, ∃ l, a'.w.2.d.queries[k]? = some { q with onCopies := l }
  links : a.w.2.d.links ⊆ a'.w.2.d.links
/-- The signs, the riders and the number of stages stay. -/
def Same (a' : Spot') : Prop := a'.w.2.i.signs = a.w.2.i.signs ∧ a'.w.1.before = a.w.1.before ∧ a'.w.1.copies = a.w.1.copies ∧
  a'.w.1.syndromes = a.w.1.syndromes ∧ a'.w.2.d.queries.size = a.w.2.d.queries.size ∧ a'.w.1.regionCopies = a.w.1.regionCopies
/-- A copy that is right, of tables that are. -/
structure Copied (y : Copy.V) : Prop where
  (some : 0 < a.w.2.d.queries.size) (last : a.w.last.toFolded = a.w.1.before)
  (of : y.Of a.w.1.before.tables a.w.last.g (a.w.2.d.queries.size - 1)) (right : a.Right y.pieces) (rider : g.base ∌ y.whole.id)
  sources : ∀ d ∈ y.queried, a.Right d.table.toTable
  is : ∀ h, y.Is a.w.last (a.θ h) (a.θ h)
  folds : ∀ h (D : Decoding) μ, a.L.Allows h D μ → y.Picks a.w.last (a.w.last.u μ) (y.fold a.w.1.before (a.θ h))
def Paged (R : Region.V) : Prop := ∀ h, a.L.path h → R.Clean (a.θ h) ∧ R.Viewed (a.θ h)
structure Idle : Prop where
  syndromes : ∀ Y ∈ a.w.1.syndromes, a.Right Y ∧ g.base ∌ Y.id ∧ Y.hashed
  rows : a.w.1.Open {id | id ≺ g.base ∨ ∃ Y ∈ a.w.1.syndromes, Y.id = id}
  copies : ∀ y ∈ a.w.1.copies, a.Copied g y
  lodged : a.w.1.Riding ∧ ∀ R ∈ a.w.1.regionCopies, a.Paged R
  named : ∀ R ∈ a.w.1.regionCopies, R.Fine ∧ ∀ i ∈ R.id :: R.ids, i < a.s.count
variable (x : Stage.V)
abbrev X (h : Hid) : Wide F := a.L.mind.laid x h
/-- From root A to the queries. -/
structure Within : Prop where
  laid : wellLaid.V x.tables x.A x.Y c x.sides x.rows ∧ x.layout.Ok ∧ x.layout.cards = c ∧ (x.sides = 1 ↔ x.plain.isSome)
  matrix : a.w.2.i.signs.isSome ∧ x.A ∈ matrices ∧ x.A.Fits c ∧ x.numbers ≤ x.A.places
  tables : ∀ t ∈ x.tables, a.Right t.toTable
  Y : a.Right x.Y ∧ x.Y.J1 = 1 ∧ g.base ∌ x.Y.id ∧ ∀ words ∈ x.plain, words.places = x.Y.A ∧ words.width = x.rows * 32
  sums : ∀ h (D : Decoding) μ, a.L.Allows h D μ → x.layout.All fun card row lane => ∀ side < x.sides, ∀ q < x.Y.A,
    x.plain.elim (x.layout.spelled x.Y.slab x.A.width (a.θ h) card row lane side q) (fun words => μ words.key [card, q, 32 * row + lane]) =
      a.L.mind.committed x.layout x.A h card row lane side q
  chain : x.chain.Drawn x.layout
  lodged : x.Lodged a.s.count ∧ ∀ R ∈ x.regions, a.Paged R
  (last : x.plain.isSome → ∀ t ∈ x.tables, t.toTable.hashed) (hashed : x.Y.hashed)
structure Begun : Prop extends a.Within g x where
  print : ∀ f ∈ x.fingerprint, (f.Formed a.w.2.b.hashed False ∧ f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ)) ∧ ∀ y ∈ f.tables, (∃ t ∈ x.tables, t.toTable.id = y.toTable.id) ∧
    ∀ h, a.L.path h → y.slab.Bits c (f.shown (a.θ h)) ∧ y.Agrees (g.Ω h) (f.shown (a.θ h))
structure Rooted (y : AfterRootC.V) : Prop extends a.Within g x where
  closed : a.w.1.onU = none
  grams : List.Forall₂ (fun t => List.Forall₂ (fun p G => Odd G.key ∧ a.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
    ∀ h, Boxed (a.ν h) G fun l => x.layout.gramOf (a.X x h) p (l.getD 0 0) (l.getD 1 0)) (x.groups t)) x.tables y.grams
  chained : List.Forall₂ (fun t z => Odd z.key ∧ a.s.Fixed z.key ∧ z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ ∀ h, Boxed (a.ν h) z fun l =>
    x.layout.values (a.X x h) t.slab (Mind.chained x y) (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)) x.tables y.chained
structure Rolled (f : Folded.V) : Prop extends a.Within g x where
  fold : a.w.1.before = f ∧ f.tables = x.tables ∧ f.Lies x.layout ∧ Lies x.layout f ∧ f.lambda.shape = [x.rows] ∧ f.onLane.shape = [32] ∧
    ∃ y ∈ a.w.1.onU, y.stage = a.w.2.d.queries.size
  rows : a.w.1.Open {id | id ≺ g.base ∨ id = x.Y.id ∧ x.plain = none}
  u : ∀ h (D : Decoding) μ, a.L.Allows h D μ → ∀ side < x.sides, ∀ n < x.numbers, x.layout.row (f.u.at μ) side n = f.of x.layout (a.X x h) side n
def _root_.Readable.Stage.V.opens (x : Stage.V) (g : Aside) : Set ℕ := {id | id ≺ g.base ∨ x.Closes id}
end Spot'
abbrev HSV := StateT Stages.V BV
/-- **The form of an honest step of S.** The rider was r and is r'. -/
def Treads (A : Aim) {β} (m : HSV β) (a : Spot') (g : Aside) (r' : β → Hid → F) (facts : β → Spot' → Aside → Prop) : Prop :=
  hp A m a.w a.L fun b w L => ∃ ν g', let a' : Spot' := ⟨w, L, ν⟩; a.On g a' g' ∧ a'.Stands g' (r' b) ∧ facts b a' g'
end Readable.Direct
