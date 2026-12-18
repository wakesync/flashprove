-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the column queries, the copies and the deferred terms mean. -/
import Direct.Coding
import Direct.Twins.QueryTerm
import Direct.QueriesMath
import Direct.Logic
import Direct.Paging
noncomputable section
open scoped Classical
namespace Readable
open Direct Finset
local notation "𝔽" => Direct.F
variable [Setting]

def Folded.V.layout (f : Folded.V) (rows := (f.tables.map (·.slab.rows)).sum + 1) : Layout :=
  ⟨f.sides, log2 (Setting.parameters.cards / f.sides), f.numbers, rows, f.tables.map (·.slab)⟩
/-- The tables lie as L says. -/
structure Folded.V.Lies (f : Folded.V) (L : Layout) : Prop where
  (sides : L.sides = f.sides) (numbers : L.numbers = f.numbers) (tables : L.tables = f.tables.map (·.slab))
  (cards : L.cards = Setting.parameters.cards) (ok : L.Ok) (plain : ∀ t ∈ f.tables, t.toTable.paged = none ∧ (t.toTable.coded ≠ [] → t.toTable.hashed ∧ t.toTable.align = 4))
theorem Folded.V.Lies.half {f L} (h : Lies f L) : Setting.parameters.cards / f.sides = L.half := by
  rw [← h.cards, ← h.sides, Layout.cards, Nat.mul_div_cancel_left _ (by have := h.ok.sides; omega)]
theorem Folded.V.Lies.eq {f L} (h : Lies f L) : L = f.layout L.rows := by
  rw [layout, h.half, ← h.sides, ← h.numbers, ← h.tables, Layout.half, log2, Nat.clog_pow _ _ one_lt_two]
theorem Folded.V.Lies.layout {f L} (h : Lies f L) : f.Lies f.layout := by
  rw [h.eq] at h
  exact { h with ok := { h.ok with rows := Nat.succ_pos _, each := fun t m => (h.ok.each t m).imp_right (·.imp_right (·.imp_left fun _ => by
    obtain ⟨s, k, rfl⟩ := List.mem_map.1 m; exact (List.le_sum_of_mem (List.mem_map_of_mem (f := (·.slab.rows)) k)).trans (Nat.le_succ _))) } }

namespace Queries.V
variable (q : Queries.V)
abbrev layout : Layout := q.toFolded.layout
abbrev sides : ℕ := q.toFolded.sides
/-- Offset number b. -/
def digit (b : ℕ) : ℕ := ∑ d ∈ range 64, if q.D [b, d] = 1 then d else 0
/-- The place that is picked from group i of a chunk. -/
def picked (t : Placed.V) (side j1 j2 i : ℕ) : ℕ := q.layout.picked q.g q.digit t.slab side j1 j2 i
structure Ok : Prop where
  (lies : q.toFolded.Lies q.layout) (g : q.g ∣ 64)
  (room : q.toFolded.numbers / q.g * q.sides ≤ q.n) (whole : 512 * Setting.parameters.cards ∣ q.n)
  hot : ∀ b < q.n, q.digit b < 64 ∧ ∀ d, q.D [b, d] = if d = q.digit b then 1 else 0
  picks : ∀ t ∈ q.toFolded.tables, ∃ M ∈ q.picks.lookup t.toTable.id, let x := t.toTable; let G := ceilDiv x.A q.g
    M.shape = [q.sides * (x.J1 * x.J2 * G), q.sides * (x.J1 * x.A * x.J2)] ∧ ∀ side < q.sides, ∀ j1 < x.J1, ∀ j2 < x.J2, ∀ i < G, ∀ p,
      M [x.J1 * x.J2 * G * side + (G * (x.J2 * j1 + j2) + i), p] =
        if p = x.J2 * (x.A * (x.J1 * side + j1) + q.picked t side j1 j2 i) + j2 then 1 else 0
def weights (b : ℕ) : 𝔽 := (q.onCopies.map (· b)).sum
/-- What the copies' weights make of u. -/
def onU (u : Row 𝔽) : 𝔽 := q.layout.atSpots q.g q.digit q.weights u
def u (μ : Meanings) : Row 𝔽 := q.layout.row (q.toFolded.u.at μ)
end Queries.V

/-- c copies the prescribed table s, whose chunks are those of d's table or lie in its pages. -/
structure Copy.V.Alone (c : Copy.V) (tables : List Placed.V) (g : ℕ) (s : Table.V) (d : Queried.V) : Prop where
  (queried : c.queried = [d]) (source : c.source = some s) (table : d.table ∈ tables)
  count : d.count = d.table.toTable.J1 * d.table.toTable.J2 * ceilDiv s.A g ∧ d.table.toTable.A = s.A
  places : c.whole.J1 * c.whole.A = s.J1 * s.J2 * ceilDiv s.A g ∧ 0 < c.whole.J1 ∧ c.whole.J1 ∣ s.J1 * s.J2
  whole : c.whole.J2 = 1 ∧ c.whole.coded = [] ∧ c.whole.aside = false ∧ 0 < c.whole.align
  like : c.whole.slots = s.slots ∧ s.width ≤ c.whole.width ∧ c.whole.paged = s.paged
  pages : c.page.elim (s.paged = none ∧ d.table.toTable.J1 = s.J1 ∧ d.table.toTable.J2 = s.J2) fun x => let y := x.1.members[x.2]!.2
    s.paged = some y ∧ c.whole.J1 = s.J1 * s.J2 ∧ y.bounds.prod = c.whole.J1 ∧ d.table.toTable.J1 = x.1.pages ∧ d.table.toTable.J2 = 1 ∧ x.1.Seats x.2
abbrev Copy.V.Own (c : Copy.V) (q : Queries.V) := c.Alone q.toFolded.tables q.g
/-- A term on pages, with the page as its first index. -/
def QueryTerm.V.unpaged (x : QueryTerm.V) (q : Queries.V) : QueryTerm.V := x.paged.elim x fun y => let p := y.1.page.get!
  { x with shape := p.1.pages :: x.shape, offset i := Queries.offset.V q y.1.queried.head!.table 0 i.head! 0 + x.offset i.tail
           row i := x.row i.tail, weight i := p.1.holds p.2 i.head! (y.2 i.tail) * x.weight i.tail, paged := none }
/-- **The value of a deferred term.** -/
def QueryTerm.V.val (x : QueryTerm.V) (q : Queries.V) : 𝔽 := let x := x.unpaged q; overAll x.shape fun i =>
  x.weight i * x.apart.elim 1 (· [x.offset i]) * x.table [x.row i, q.digit (x.offset i) % q.g]
theorem QueryTerm.V.val_plain {x : QueryTerm.V} {q} (h : x.paged = none) : x.val q = overAll x.shape fun i =>
    x.weight i * x.apart.elim 1 (· [x.offset i]) * x.table [x.row i, q.digit (x.offset i) % q.g] := by rw [val, unpaged, h]; rfl
structure QueryTerm.V.Fits (x : QueryTerm.V) (q : Queries.V) : Prop where
  paged : ∀ y ∈ x.paged, x.apart = none ∧ y.1.page.isSome ∧ ∃ s d, y.1.Own q s d ∧
    ∀ i, List.Forall₂ (· < ·) i x.shape → x.offset i < q.sides * (s.A / q.g) ∧ y.2 i < y.1.whole.J1
  inside : ∀ i, List.Forall₂ (· < ·) i x.shape → x.offset i < q.n ∧ x.row i < x.table.shape.head!

/-- The place of the copy that has the one picked from group i of a chunk. -/
def Queried.V.place (d : Queried.V) (g j1 j2 i : ℕ) : ℕ := d.first + (ceilDiv d.table.toTable.A g * (d.table.toTable.J2 * j1 + j2) + i)
def Queried.V.All (d : Queried.V) (g : ℕ) (P : (j1 j2 i : ℕ) → Prop) : Prop :=
  ∀ j1 < d.table.toTable.J1, ∀ j2 < d.table.toTable.J2, ∀ i < ceilDiv d.table.toTable.A g, P j1 j2 i
def Copy.V.forms (c : Copy.V) : List Form := c.queried.head?.elim [] (·.table.toTable.coded)
/-- c copies places of some of these tables. -/
structure Copy.V.Of (c : Copy.V) (tables : List Placed.V) (g stage : ℕ) : Prop where
  queried : ∃ ts ⊆ tables, ts ≠ [] ∧ c.queried = queriedOf.V g stage ts
  places : c.whole.J1 * c.whole.A = (c.queried.map (·.count)).sum
  pos : 0 < c.whole.J1 ∧ 0 < c.whole.A ∧ 0 < c.whole.slots ∧ 0 < c.whole.width ∧ 0 < c.whole.align
  whole : c.whole.J2 = 1 ∧ c.whole.hashed ∧ c.whole.paged = none ∧ c.whole.coded = [] ∧ c.whole.aside = false ∧ c.whole.keepsChunks = false
  pieces : ∃ k, k ∣ c.whole.slots ∧ c.pieces = { c.whole with J2 := k, slots := c.whole.slots / k } ∧
    k * Table.rows.V c.pieces = Table.rows.V c.whole ∧ (k = 1 ∨ Table.rows.V c.pieces = c.pieces.slots * c.whole.width)
  own : ∀ t ∈ c.source, c.queried.map (·.table.toTable) = [t] ∧ t.hashed = false ∧ c.whole.slots = t.slots ∧ t.width ≤ c.whole.width ∧
    c.whole.rules = t.rules ∧ c.whole.zeros = c.whole.width - t.width ∧ (t.keepsChunks → c.whole.J1 = t.J1)
  runs : c.page = none ∧ ∀ t ∈ c.source, c.whole.J1 ∣ Table.chunks.V t
  hashed : c.source = none → c.whole.J1 = 1 ∧ (c.forms = [] → c.whole.rules = []) ∧ c.whole.zeros = 0 ∧ c.whole.align = 4 ∧
    (c.forms = [] → c.pieces.slots = 1) ∧ (c.forms = [] → 4 ∣ c.whole.width) ∧
    ∀ d ∈ c.queried, d.table.toTable.hashed ∧ Table.rows.V d.table.toTable ≤ Table.rows.V c.whole
  coded : ∀ d ∈ c.queried, let t := d.table.toTable; t.coded = c.forms ∧ (c.forms ≠ [] → c.source = none ∧ t.slots = c.whole.slots ∧
    t.width = c.whole.width ∧ t.rules = c.whole.rules ∧ Table.rows.V t = Table.rows.V c.whole)
/-- The fold's weight on a row of the copy. -/
def Copy.V.onRow (c : Copy.V) (lambda : ArrV) (row : ℕ) : 𝔽 := (c.source.filter (·.width < c.whole.width)).elim
  (if row < (c.queried.map (Table.rows.V ·.table.toTable)).foldl max 0 then lambda [row] else 0) fun t =>
  if row / c.whole.width < t.slots ∧ row % c.whole.width < t.width then lambda [t.width * (row / c.whole.width) + row % c.whole.width] else 0
/-- The fold of the copy at its place x. -/
def Copy.V.fold (c : Copy.V) (f : Folded.V) (θ : Tabs 𝔽) (side x : ℕ) : 𝔽 := let n := Setting.parameters.cards / f.sides
  ∑ card ∈ range n, ∑ row ∈ range (Table.rows.V c.whole), ∑ lane ∈ range 32, f.onCard [card] * c.onRow f.lambda row * f.onLane [lane] *
    c.whole.slab.entry θ (n * side + card) (x / c.whole.A) (x % c.whole.A) 0 row lane
/-- y is u at the picked numbers, by side and place of the copy. -/
def Copy.V.Picks (c : Copy.V) (q : Queries.V) (u y : Row 𝔽) : Prop := ∀ d ∈ c.queried, ∀ side < q.sides, d.All q.g fun j1 j2 i =>
  y side (d.place q.g j1 j2 i) = u side (d.table.slab.number j1 j2 (q.picked d.table side j1 j2 i))
/-- The source's entry that a row of the copy has, by the source's row. -/
def Copy.V.row (c : Copy.V) (t : Table.V) (y : ℕ → 𝔽) (row : ℕ) : 𝔽 := (c.source.filter (·.width < c.whole.width)).elim
  (if row < Table.rows.V t then y row else 0) fun t =>
  if row / c.whole.width < t.slots ∧ row % c.whole.width < t.width then y (t.width * (row / c.whole.width) + row % c.whole.width) else 0
def Copy.V.source' (c : Copy.V) (q : Queries.V) (θ : Tabs 𝔽) (d : Queried.V) (j1 j2 i card row lane : ℕ) : 𝔽 :=
  c.row d.table.toTable (d.table.slab.entry θ card j1 (q.picked d.table (card / q.layout.half) j1 j2 i) j2 · lane) row
/-- **In θ the copy has the entries of θ₀ at the picked places.** -/
def Copy.V.Is (c : Copy.V) (q : Queries.V) (θ θ₀ : Tabs 𝔽) : Prop := ∀ d ∈ c.queried, d.All q.g fun j1 j2 i =>
  ∀ card < Setting.parameters.cards, ∀ row < Table.rows.V c.whole, ∀ lane < 32, let x := d.place q.g j1 j2 i
    c.whole.slab.entry θ card (x / c.whole.A) (x % c.whole.A) 0 row lane = c.source' q θ₀ d j1 j2 i card row lane
/-- The entries of an honest copy. -/
def Copy.V.copied (c : Copy.V) (q : Queries.V) (θ : Tabs 𝔽) : Values := KL.clip (c.whole.slab.shape Setting.parameters.cards) fun l =>
  let z := Classical.epsilon (fun y : ℕ → Queried.V × ℕ × ℕ × ℕ => ∀ d ∈ c.queried, d.All q.g fun j1 j2 i => y (d.place q.g j1 j2 i) = (d, j1, j2, i))
    (c.whole.A * l.getD 1 0 + l.getD 2 0)
  c.source' q θ z.1 z.2.1 z.2.2.1 z.2.2.2 (l.getD 0 0) (l.getD 3 0) (l.getD 4 0)
end Readable
