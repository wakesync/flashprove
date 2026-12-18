-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the stages' state means, and the statements on the page Stage. -/
import Direct.Below
import Direct.Twins.Stage
import Direct.Queries
import Direct.FingerprintWords
import Direct.StageRowsMath
import Direct.StageMatrix
import Direct.StageWeigh
import Direct.StageChainSteps
import Direct.StageRowsTwo
import Direct.StageHalfSums
import Direct.RegionTerms
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting]
local notation "c" => cardCount

/-! ## The layers under S -/
abbrev Low := Binary.V × QueryState.V × IndexState.V × Oracles.V × State
namespace Low
variable (w : Low) (μ : Meanings) (Ω : Hashes)
abbrev b := w.1
abbrev d := w.2.1
abbrev i := w.2.2.1
abbrev o := w.2.2.2.1
abbrev s := w.2.2.2.2
structure Fine : Prop where
  (o : w.o.Fine μ w.s) (i : IFine w.i μ w.o w.s) (d : w.d.Fine w.s) (b : BFine w.b Ω μ w.s)
def Holds (r : F) : Prop := w.o.Holds μ w.s (r + (Iowed w.i μ + w.d.owed μ)) ∧ IDebts w.i μ ∧ BDebts w.b Ω μ
/-- As for O, but new secrets may have got their meanings. -/
structure Later (μ' : Meanings) (Ω' : Hashes) (w' : Low) : Prop where
  keeps : Keeps μ w.s μ' w'.s
  count : w.s.count ≤ w'.s.count
  stack : w'.o.stack.map (fun z => (z.oracle, z.width, z.limbs)) = w.o.stack.map fun z => (z.oracle, z.width, z.limbs)
  tie : w.o.tie.isSome → w'.o.tie = w.o.tie
  signs : w.i.signs.isSome → w'.i.signs = w.i.signs
  queries : ∀ k : ℕ, ∀ q ∈ w.d.queries[k]?, ∃ l, w'.d.queries[k]? = some { q with onCopies := l }
  links : w.d.links ⊆ w'.d.links
  hashed : ∀ h ∈ w.b.hashed, h ∈ w'.b.hashed ∧ Ω' h = Ω h
/-- The same over a root A, which gives row values a new meaning. -/
def Past (μ' : Meanings) (Ω' : Hashes) (w' : Low) : Prop := ∃ ν, w.Later μ Ω ν Ω' w' ∧ ∀ k, Even k → μ' k = ν k
def signs : Values := w.i.signs.elim 0 (·.2.at μ)
end Low

/-! ## The state of S -/
def OwnedBy (i : ℕ) (B : Set ℕ) : Prop := i ∈ B
def Lacks (B : Set ℕ) (i : ℕ) : Prop := i ∉ B
def AllUnder (B : Set ℕ) (n : ℕ) : Prop := ∀ i ∈ B, i < n
scoped infix:50 " ≺ " => OwnedBy
scoped infix:50 " ∌ " => Lacks
scoped infix:50 " ≼ " => AllUnder
section
variable {B : Set ℕ} {i n m : ℕ}
theorem OwnedBy.trans_le (a : i ≺ B) (b : B ≼ n) : i < n := b i a
theorem OwnedBy.trans_eq {B'} (a : i ≺ B) (b : B = B') : i ≺ B' := b ▸ a
theorem OwnedBy.not_ge (a : i ≺ B) : ¬B ∌ i := (· a)
theorem Lacks.not_gt (a : B ∌ i) : ¬i ≺ B := a
theorem AllUnder.trans (a : B ≼ n) (b : n ≤ m) : B ≼ m := fun i h => (a i h).trans_le b
theorem AllUnder.lacks (a : B ≼ n) (b : n ≤ m) : B ∌ m := fun h => (a m h).not_ge b
end
structure Ghost where
  (μ : Meanings) (Ω : Hashes)
  /-- What tables mean now, and the references of the last stage that began. -/
  (θ ref : Tabs F)
  /-- The numbers of the function's tables. Riders have others. -/
  base : Set ℕ
  /-- The worth of the masked terms on the last u, but for the copies'; and what the stages owe besides. -/
  (onU : F) (debt : Prop)
abbrev All := Stages.V × Low
def _root_.Readable.RowValues.V.read (x : RowValues.V) : Tabs F → Values := x.table.slab.read c x.weight
structure _root_.Readable.RowValues.V.Fine (x : RowValues.V) (μ : Meanings) (θ : Tabs F) (s : State) : Prop where
  z : x.z.entry = id ∧ x.z.key % 2 = 1 ∧ s.Fixed x.z.key ∧ x.z.shape = [c, x.table.J1, x.table.J2, Table.rows.V x.table]
  (means : μ x.z.key = x.read θ)
def _root_.Readable.Stages.V.Has (S : Stages.V) (id : ℕ) (x : RowValues.V) : Prop := ∃ l ∈ S.rowValues id, x ∈ l
def _root_.Readable.Stages.V.owed (S : Stages.V) : F := (S.addressed.map (·.worth)).sum
abbrev _root_.Readable.Stages.V.lodged (S : Stages.V) := S.regionCopies ++ S.regions
/-- Regions are riders. The function's tables are members of the first ones only. -/
structure Housed (first copied : List Region.V) (terms : List Addressed.V) (base : Set ℕ) (count : ℕ) : Prop where
  each : ∀ R ∈ copied ++ first, R.Fine ∧ base ∌ R.id ∧ ∀ i ∈ R.id :: R.ids, i < count
  apart : ((copied ++ first).flatMap fun R => R.id :: R.ids).Nodup
  own : ∀ R ∈ first, ∀ t ∈ R.members, t.id ≺ base ∧ t.hashed = R.toTable.hashed
  (copies : ∀ R ∈ copied, ∀ i ∈ R.ids, base ∌ i) (addressed : ∀ x ∈ terms, x.Fits) (only : ∀ x ∈ terms, classed)
abbrev _root_.Readable.Stages.V.Housing (S : Stages.V) := Housed S.regions S.regionCopies S.addressed
theorem Housed.nil {base count} : Housed [] [] [] base count := by constructor <;> simp
theorem Housed.none {a b l base count} (h : Housed a b l base count) (e : classed = false) : a = [] ∧ b = [] ∧ l = [] := by
  simp only [List.eq_nil_iff_forall_not_mem]
  exact ⟨fun R m => by simpa [e] using (h.each R (by simp [m])).1.classed, fun R m => by simpa [e] using (h.each R (by simp [m])).1.classed,
    fun x m => by simpa [e] using h.only x m⟩
/-- The tables may enter regions, or there are none. -/
def Enter (tables : List Table.V) (base : Set ℕ) : Prop := (∀ t ∈ tables, t.Housable ∧ t.id ≺ base) ∨ classed = false ∧ ∀ t ∈ tables, t.paged = none
theorem Enter.own {tables base} (h : Enter tables base) (e : classed) : ∀ t ∈ tables, t.Housable ∧ t.id ≺ base := h.resolve_right (by simp [e])
/-- The masked terms on u: the chain's weights H, the matrix under W and the pages'; beside them so much on addresses. -/
structure WaitsOnU (x : OnU.V) (f : Folded.V) (γ : Ghost) (w : Low) (more : F) (L : Layout) (H : Row F) : Prop where
  (lies : Lies L f) (lies' : f.Lies L) (pages : ∀ y ∈ x.pages, y.Fits L f)
  u : Even f.u.key ∧ w.s.Fixed f.u.key ∧ ∀ y card side b i, f.u.entry y [card, side, b, i] = L.start y [card, side, b, i]
  stage : x.stage ≤ w.d.queries.size ∧ ∀ q ∈ w.d.queries[x.stage]?, q.toFolded = f
  matrix : w.i.signs.isSome ∧ x.syndromes.A ∈ matrices ∧ x.syndromes.A.Fits c ∧ L.numbers ≤ x.syndromes.A.places
  worth : let A := x.syndromes.A; let K (side n : ℕ) := A.dot x.syndromes.W (A.signed Setting.string c (w.signs γ.μ) side n)
    let u := L.row (f.u.at γ.μ); γ.onU = L.dot (H + K) u - 2⁻¹ * x.syndromes.weight [] * ∑ side ∈ range L.sides, ∑ n ∈ range A.places, K side n +
      ((x.pages.map (·.worth L f u (u * u))).sum + more)
  chain : ∀ (r : Reduced.V) (p : PointOfU.V) (s : State), s.Fine → r.weights[0]!.shape = [c] →
    (∀ card < c, ∀ i < 512 / c, p.low [512 / c * card + i] =
      Reduced.coef.V r 1 * Reduced.eq.V r 0 card * eqAtV (r.points[2]!.take (log2 (512 / c))) i) →
    wp (x.chain r p) s fun _ s' => Gains s s' fun _ => L.dot H p.row
namespace Ghost
variable (γ : Ghost) (w : All)
structure Fine : Prop where
  low : w.2.Fine γ.μ γ.Ω
  base : γ.base ≼ w.2.s.count
  plain : w.1.Housing γ.base w.2.s.count
  rows : ∀ id x, w.1.Has id x → x.table.id = id ∧ x.Fine γ.μ γ.θ w.2.s ∧ ∀ id' y, w.1.Has id' y → x.z.key = y.z.key → x = y
  onU : w.1.onU.elim (γ.onU = w.1.owed) fun x => ∃ L H, WaitsOnU x w.1.before γ w.2 w.1.owed L H
/-- **The claim of S**, with a rider. -/
def Holds (r : F) : Prop := w.2.Holds γ.μ γ.Ω (r + γ.onU) ∧ γ.debt
/-- A step between the steps of a stage: only meanings of new secrets and row values have come. -/
structure Later (γ' : Ghost) (w' : All) : Prop where
  low : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2
  same : γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base ∧ (γ'.debt ↔ γ.debt)
  regions : w'.1.regions = w.1.regions ∧ w'.1.regionCopies = w.1.regionCopies
  riders : w'.1.before = w.1.before ∧ w'.1.copies = w.1.copies ∧ w'.1.syndromes = w.1.syndromes ∧ w'.2.d.queries.size = w.2.d.queries.size
/-- The form of a step: the rider was r and is r'. -/
structure Step (r : F) (γ' : Ghost) (w' : All) (r' : F) (gained : Prop := True) : Prop where
  (later : γ.Later w γ' w') (fine : γ'.Fine w') (holds : γ'.Holds w' r' → γ.Holds w r ∧ gained)
/-- The words of tables under roots, and those of members. Steps keep them. -/
abbrev roots := virtual w.1.regions γ.Ω
abbrev _root_.Readable.Direct.All.Held (h : Hashed) := Roofed w.1.regions w.2.b h
def Rooting (γ' : Ghost) (w' : All) : Prop := ∀ h, w.Held h → w'.Held h ∧ (γ'.roots w').bits h = (γ.roots w).bits h
/-- Row values are open on these tables only. -/
def _root_.Readable.Stages.V.Open (S : Stages.V) (ids : Set ℕ) : Prop := ∀ id x, S.Has id x → id ∈ ids
end Ghost

/-! ## Tables -/
/-- P holds of each column of rows. -/
def _root_.Readable.Table.V.Columns (t : Table.V) (θ : Tabs F) (P : (ℕ → F) → Prop) : Prop :=
  ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ a < t.A, ∀ card < c, ∀ lane < 32, P (t.slab.entry θ card j1 a j2 · lane)
/-- Bits that keep the entry constraints, and 0 in unused rows and planes. -/
def _root_.Readable.Table.V.Clean (t : Table.V) (θ : Tabs F) : Prop :=
  t.Columns θ fun x => (∀ row < Table.rows.V t, Bit (x row)) ∧ Obeys t.rules t.slots t.width t.zeros (Table.rows.V t) x
structure _root_.Readable.Table.V.Plain (t : Table.V) : Prop where
  (paged : t.paged = none) (coded : t.coded ≠ [] → t.hashed ∧ t.align = 4 ∧ t.zeros = 0 ∧ Decodes t.rules t.width t.coded)
  (align : 0 < t.align) (zeros : t.zeros ≤ t.width ∧ (t.hashed = false → t.zeros = 0))
/-- A clean column whose forms are y. -/
def _root_.Readable.Table.V.Gives (t : Table.V) (y x : ℕ → F) : Prop := ((∀ row < Table.rows.V t, Bit (x row)) ∧
  Obeys t.rules t.slots t.width 0 (Table.rows.V t) x) ∧ ∀ row < Table.rows.V t, formsAt t.coded t.slots t.width x row = y row
/-- The bits under the root, or those that have these forms. -/
def _root_.Readable.Table.V.under (t : Table.V) (Ω : Hashes) : Values := if t.coded = [] then Ω.bits (Table.asHashed.V t) else
  clip (t.slab.shape c) fun l => let y := Ω.column (Table.asHashed.V t) l[0]! l[1]! l[2]! (l[3]! / Table.rows.V t) l[4]!
    if h : ∃ x, t.Gives y x ∧ 0 < Table.rows.V t then h.choose (l[3]! % Table.rows.V t) else 0
theorem under_plain {t : Table.V} (h : t.coded = []) (Ω) : t.under Ω = Ω.bits (Table.asHashed.V t) := if_pos h
theorem under_congr {t : Table.V} {Ω Ω' : Hashes} (h : Ω'.bits (Table.asHashed.V t) = Ω.bits (Table.asHashed.V t)) : t.under Ω' = t.under Ω := by
  unfold Table.V.under Hashes.column; rw [h]
theorem under_bit (t : Table.V) (Ω l) : Bit (t.under Ω l) := by
  unfold Table.V.under clip; split; · exact Ω.bits_bit ..
  dsimp only; split_ifs with a b; exacts [b.choose_spec.1.1.1 _ (Nat.mod_lt _ b.choose_spec.2), .inl rfl, .inl rfl]
/-- What a reference is: the bits under the root, or bits with zeros in unused rows. -/
def _root_.Readable.Table.V.Refers (t : Table.V) (Ω : Hashes) (ref : Tabs F) : Prop :=
  if t.hashed then ref t.id = t.under Ω else clip (t.slab.shape c) (ref t.id) = ref t.id ∧
    t.Columns ref fun x => ∀ row < Table.rows.V t, Bit (x row) ∧ (t.slots * t.width ≤ row → x row = 0)
def All.last (w : All) : Queries.V := w.2.d.queries[w.2.d.queries.size - 1]!
def _root_.Readable.Folded.V.of (f : Folded.V) (L : Layout) (X : Wide F) : Row F := L.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·]) X

/-! ## Between the steps -/
/-- Copies of regions are riders, and their members aren't. -/
def _root_.Readable.Stages.V.Riding (S : Stages.V) : Prop := ∀ R ∈ S.regionCopies, (∃ y ∈ S.copies, y.pieces = R.toTable) ∧
  ∀ t ∈ S.copies.map (·.pieces) ++ S.syndromes, t.id ∉ R.ids
/-- Before a stage: the riders, and what pays the debt of the stage before. -/
structure Between (γ : Ghost) (w : All) : Prop where
  syndromes : ∀ Y ∈ w.1.syndromes, Y.Plain ∧ Y.hashed ∧ γ.base ∌ Y.id ∧ Y.id < w.2.s.count ∧ Table.asHashed.V Y ∈ w.2.b.hashed ∧ Y.Refers γ.Ω γ.θ
  rows : w.1.Open {id | id ≺ γ.base ∨ ∃ Y ∈ w.1.syndromes, Y.id = id}
  copies : ∀ y ∈ w.1.copies, 0 < w.2.d.queries.size ∧ y.Of w.1.before.tables w.last.g (w.2.d.queries.size - 1) ∧ y.pieces.Plain ∧
    γ.base ∌ y.whole.id ∧ y.whole.id < w.2.s.count ∧ w.last.toFolded = w.1.before ∧ ∀ d ∈ y.queried, let t := d.table.toTable
      t.Plain ∧ t.Refers γ.Ω γ.ref ∧ (t.hashed → Table.asHashed.V t ∈ w.2.b.hashed)
  lodged : w.1.Riding
  pays : ∃ L, (w.1.copies ≠ [] → w.1.before.Lies L) ∧ ((∀ y ∈ w.1.copies, ∃ v, y.Picks w.last (w.last.u γ.μ) v ∧
    y.Picks w.last (w.1.before.of L (L.laid γ.ref)) v) → γ.debt)
def _root_.Readable.Stage.V.checks (x : Stage.V) (γ : Ghost) (w : All) : Checks F := x.A.checks Setting.string c (w.2.signs γ.μ) x.sides
/-- The committed syndromes. -/
def _root_.Readable.Stage.V.sums (x : Stage.V) (γ : Ghost) (card row lane : ℕ) : Sums F := x.A.bySyndrome x.A.committed x.sides <|
  x.plain.elim (x.layout.spelled x.Y.slab x.A.width γ.θ card row lane) fun words _ q => γ.μ words.key [card, q, 32 * row + lane]
def _root_.Readable.Stage.V.decoded (x : Stage.V) (γ : Ghost) (w : All) : Wide F :=
  (x.checks γ w).decoded x.layout (Matrix.errorsOf x.A.g) (x.layout.laid γ.ref) (x.sums γ)
/-- The regions among a stage's tables. -/
structure _root_.Readable.Stage.V.Lodged (x : Stage.V) (count : ℕ) : Prop where
  listed : x.regions = x.tables.filterMap (Stage.region.V x ·.toTable)
  each : ∀ R ∈ x.regions, R.Fine ∧ R.toTable ∈ x.tables.map (·.toTable) ∧ ∀ i ∈ R.ids, i < count
  apart : (x.Y.id :: x.tables.map (·.toTable.id) ++ x.regions.flatMap (·.ids)).Nodup
def _root_.Readable.Stage.V.Closes (x : Stage.V) (id : ℕ) : Prop := (∃ t ∈ x.tables, t.toTable.id = id) ∨ ∃ R ∈ x.regions, id ∈ R.ids
def _root_.Readable.Stage.V.Free (x : Stage.V) (tables : List Table.V) : Prop := ∀ t ∈ x.tables, t.toTable.hashed = false →
  ∀ u ∈ (Stage.region.V x t.toTable).elim [t.toTable] (·.members), u ∈ tables ∧ u.hashed = false
/-- The stage closes these tables, by themselves or in regions, and the riders of S. -/
structure _root_.Readable.Stage.V.Seats (x : Stage.V) (tables : List Table.V) (S : Stages.V) (base : Set ℕ) : Prop where
  own : ∀ t ∈ tables, t ∈ x.tables.map (·.toTable) ∨ ∃ R ∈ x.regions, ∃ u ∈ R.members, Table.cut.V u = Table.cut.V t ∧ t.hashed = R.toTable.hashed
  (riders : S.copies.map (·.pieces) ++ S.syndromes ⊆ x.tables.map (·.toTable)) (copies : S.regionCopies ⊆ x.regions)
  only : ∀ id, id ≺ base → x.Closes id → ∃ t ∈ tables, t.id = id
  free : x.Free tables
  plain : classed = false → (∀ t ∈ tables, t.paged = none) → x.tables.map (·.toTable) = tables ++ (S.copies.map (·.pieces) ++ S.syndromes)
def _root_.Readable.Region.V.copyAt (R : Region.V) (y : Copy.V) (p : Table.V × ℕ) (id : ℕ) : Copy.V :=
  let own := { p.1 with id, name := "copy of " ++ p.1.name, J1 := p.1.J1 * p.1.J2, A := y.whole.A, J2 := 1, align := 256 }
  ⟨own, own, p.1, y.queried, (R.labels, p.2)⟩
abbrev _root_.Readable.Region.V.copied (R : Region.V) (y : Copy.V) (l : List Copy.V) : Region.V :=
  { R with toTable := y.whole, members := l.map (·.whole) }
/-- y copies the region, and l its members. -/
structure _root_.Readable.Region.V.Copies (R : Region.V) (y : Copy.V) (l : List Copy.V) : Prop where
  (source : y.source = some R.toTable) (whole : y.pieces.J2 = 1 ∧ y.whole.width = 1 ∧ y.whole.align = 4)
  members : List.Forall₂ (fun p k => ∃ id, k = R.copyAt y p id) R.members.zipIdx l
/-- What the queries return for the copy y of a prescribed table. -/
def _root_.Readable.Stage.V.Hands (x : Stage.V) (all : List Region.V) (y : Copy.V) (l : List Copy.V) : Prop :=
  (Stage.region.V x y.source.get!).elim (l = [y]) fun R => R.Copies y l ∧ R.copied y l ∈ all
/-- From root A to the queries. -/
structure Within (x : Stage.V) (γ : Ghost) (w : All) : Prop where
  laid : wellLaid.V x.tables x.A x.Y c x.sides x.rows ∧ x.layout.Ok ∧ x.layout.cards = c ∧ (x.sides = 1 ↔ x.plain.isSome)
  matrix : w.2.i.signs.isSome ∧ x.A ∈ matrices ∧ x.A.Fits c ∧ x.numbers ≤ x.A.places
  tables : ∀ t ∈ x.tables, t.toTable.Plain ∧ t.toTable.Refers γ.Ω γ.ref ∧ t.toTable.id ≠ x.Y.id ∧
    (t.toTable.hashed → Table.asHashed.V t.toTable ∈ w.2.b.hashed)
  Y : x.Y.Plain ∧ x.Y.hashed ∧ x.Y.J1 = 1 ∧ γ.base ∌ x.Y.id ∧ x.Y.id < w.2.s.count ∧ x.plain.elim
    (Table.asHashed.V x.Y ∈ w.2.b.hashed ∧ x.Y.Refers γ.Ω γ.θ) fun words =>
      words.places = x.Y.A ∧ words.width = x.rows * 32 ∧ Even words.key ∧ w.2.s.Fixed words.key
  switched : γ.θ = housed x.regions (x.layout.switch (x.decoded γ w) γ.ref)
  lodged : x.Lodged w.2.s.count ∧ ∀ R ∈ x.regions, R.toTable.hashed = false → γ.ref R.id = R.gather γ.ref
  last : x.plain.isSome → ∀ t ∈ x.tables, t.toTable.hashed
def _root_.Readable.Stage.V.Near (x : Stage.V) (γ : Ghost) (w : All) : Prop :=
  (x.checks γ w).Near x.layout (Matrix.errorsOf x.A.g) (x.layout.laid γ.ref) (x.sums γ)
def _root_.Readable.Stage.V.Clean (x : Stage.V) (θ : Tabs F) : Prop := (∀ t ∈ x.tables, t.toTable.Clean θ) ∧ ∀ R ∈ x.regions, R.Clean θ
def _root_.Readable.Stage.V.Opens (x : Stage.V) (γ : Ghost) : Set ℕ := {id | id ≺ γ.base ∨ x.Closes id}
structure Begun (x : Stage.V) (γ : Ghost) (w : All) : Prop extends Within x γ w where
  chain : x.chain.Drawn x.layout ∧ (x.chain.sifting c).Lucky x.layout (x.decoded γ w) (2 ^ 49)
  print : ∃ P, (γ.debt ↔ x.Clean γ.θ ∧ P) ∧ WillShow x.fingerprint γ.θ γ.Ω w.2.b (x.Clean γ.θ → P)
  printed : ∀ f ∈ x.fingerprint, ∀ y ∈ f.tables, ∃ t ∈ x.tables, t.toTable.id = y.toTable.id
structure Rooted (x : Stage.V) (y : AfterRootC.V) (γ : Ghost) (w : All) : Prop extends Within x γ w where
  (closed : w.1.onU = none) (chain : x.chain.Drawn x.layout)
  grams : List.Forall₂ (fun t => List.Forall₂ (fun g G => w.2.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
    Boxed γ.μ G fun l => x.layout.gramOf (x.decoded γ w) g (l.getD 0 0) (l.getD 1 0)) (x.groups t)) x.tables y.grams
  chained : List.Forall₂ (fun t z => w.2.s.Fixed z.key ∧ z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ Boxed γ.μ z fun l =>
    x.layout.values (x.decoded γ w) t.slab ((x.chain.sifting c).v y.onSums) (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)) x.tables y.chained
  pays : x.Near γ w → (∀ t ∈ x.layout.tables, ∀ i < t.rows, x.layout.totals (x.decoded γ w) t i = x.layout.gram (x.decoded γ w) t i i) → γ.debt
structure RolledUp (x : Stage.V) (f : Folded.V) (γ : Ghost) (w : All) : Prop extends Within x γ w where
  fold : w.1.before = f ∧ f.tables = x.tables ∧ f.Lies x.layout ∧ Lies x.layout f ∧ f.lambda.shape = [x.rows] ∧ f.onLane.shape = [32] ∧
    ∃ y ∈ w.1.onU, y.stage = w.2.d.queries.size
  rows : w.1.Open {id | id ≺ γ.base ∨ id = x.Y.id ∧ x.plain = none}
  pays : let L := x.layout; let u := L.row (f.u.at γ.μ)
    (L.Absent u → L.But (Matrix.errorsOf x.A.g) fun side n => u side n = f.of L (L.laid γ.ref) side n) → γ.debt
/-- A step of a stage: tables keep their meaning, and the debt changes. -/
structure Ghost.Turn (γ : Ghost) (w : All) (r : F) (γ' : Ghost) (w' : All) (r' := r) : Prop where
  (low : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (same : γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base)
  (fine : γ'.Fine w') (holds : γ'.Holds w' r' → γ.Holds w r)
  regions : w'.1.regions = w.1.regions
  rows : ∀ id, id ≺ γ.base → ∀ y, w'.1.Has id y → ∃ y, w.1.Has id y
def Distant : Prop := ∀ A ∈ matrices, A.Far Setting.string F
end Readable.Direct
