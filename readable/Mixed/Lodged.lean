-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What houses and tenants mean, and the states of a stage that has them. -/
import Mixed.Twins.Houses
import Direct.HonestStages
noncomputable section
open scoped Classical
namespace Readable
open Direct Finset Stand KL
variable [Setting]
local notation "c" => cardCount
local notation "𝔽" => Direct.F
/-- The committed bits. -/
abbrev Direct.Sides := ℕ → Bool
def Direct.Sides.at (σ : Sides) (bit side : ℕ) : Bool := if side = 0 then σ bit else !σ bit
def Direct.Sides.val (σ : Sides) (bit side : ℕ) : 𝔽 := if σ.at bit side then 1 else 0
/-- The bits that a part of an oracle spells. -/
def Direct.Sides.read (bits : Option (ℕ × ℕ)) (θ : Tabs 𝔽) : Sides := fun j =>
  ∃ q ∈ bits, ∑ k ∈ range 4, (fraction (2 ^ (64 * k)) (2 ^ 133) : ℤ) * θ q.1 [q.2, j, k] = 1
namespace Tenant.V
variable (x : Tenant.V)
abbrev id := x.toTable.id
abbrev rows := Table.rows.V x.toTable
def here (σ : Sides) : Bool := σ.at x.toTenancy.bit x.toTenancy.side
end Tenant.V
def Tenancy.at (τ : Tenancy) (t : Table.V) (row : ℕ) : 𝔽 := if row < t.slots * t.width then (τ.idle.getD (row % t.width) 0 : ℤ) else 0
/-- All entries are idle. -/
def Tenancy.Idles (τ : Tenancy) (t : Table.V) (θ : Tabs 𝔽) : Prop := t.Columns θ fun v => ∀ row < Table.rows.V t, v row = τ.at t row
namespace House.V
variable (X : House.V) (σ : Sides) (θ : Tabs 𝔽)
abbrev id := X.toTable.id
abbrev rows := Table.rows.V X.toTable
/-- Where a tenant's chunk and place lie in the house. -/
def page (x : Tenant.V) (j1 j2 : ℕ) : ℕ := x.page + x.toTable.J2 * j1 + j2
def place (x : Tenant.V) (a : ℕ) : ℕ := X.toTable.A / X.outer * (a / (x.toTable.A / X.outer)) + a % (x.toTable.A / X.outer)
/-- **The virtual table**, on all rows of D, which has the house's entries on (card, page, a, row, lane). -/
def virtual (D : ℕ → ℕ → ℕ → ℕ → ℕ → 𝔽) (x : Tenant.V) (card j1 a j2 row lane : ℕ) : 𝔽 :=
  if x.here σ then D card (page x j1 j2) (X.place x a) row lane else x.toTenancy.at x.toTable row
def lodged (x : Tenant.V) : Values := clip (x.toTable.slab.shape c) fun l =>
  X.virtual σ (X.toTable.slab.entry θ · · · 0 · ·) x (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0 / x.rows) (l.getD 3 0 % x.rows) (l.getD 4 0)
def Lodges : Prop := ∀ x ∈ X.tenants, θ x.id = X.lodged σ θ x
/-- The tenants that are there, and 0 elsewhere. -/
def gathered : Values := clip (X.toTable.slab.shape c) fun l => (X.tenants.map fun x =>
  ∑ j1 ∈ range x.toTable.J1, ∑ j2 ∈ range x.toTable.J2, ∑ a ∈ range x.toTable.A,
    if x.here σ ∧ l.getD 1 0 = page x j1 j2 ∧ l.getD 2 0 = X.place x a ∧ l.getD 3 0 < x.rows
    then x.toTable.slab.entry θ (l.getD 0 0) j1 a j2 (l.getD 3 0) (l.getD 4 0) else 0).sum
def Gathers : Prop := θ X.id = X.gathered σ θ
/-- What newHouse makes. -/
structure Built : Prop where
  shape : X.toTable = houseShape.V X.tenants X.toTable.hashed X.id
  (some : X.tenants ≠ []) (outer : 0 < X.outer) (apart : (X.tenants.map (·.id)).Nodup)
  each : ∀ x ∈ X.tenants, x.toTable.Plain ∧ x.toTenancy.side < 2 ∧ X.outer ∣ x.toTable.A ∧
    0 < x.toTable.J1 * x.toTable.A * x.toTable.J2 * x.rows ∧ x.toTenancy.idle.length = x.toTable.width ∧ (∀ i ∈ x.toTenancy.idle, i = 0 ∨ i = 1) ∧
    ∀ y ∈ X.tenants, y.toTenancy.bit = x.toTenancy.bit
  pages : ∀ i, ∀ x ∈ X.tenants[i]?, x.page = (((X.tenants.take i).filter (·.toTenancy.side = x.toTenancy.side)).map (Table.chunks.V ·.toTable)).sum
  free : ∀ x ∈ X.tenants, x.toTable.hashed → X.toTable.hashed ∨ X.ownWords
/-- A tenant's Gram matrix and totals, where the house is the table t of the matrix D. -/
def gram (L : Layout) (D : Wide 𝔽) (t : Slab) (x : Tenant.V) (i j : ℕ) : 𝔽 := let v := X.virtual σ (L.part D t · · · 0 · ·) x
  ∑ card ∈ range c, ∑ j1 ∈ range x.toTable.J1, ∑ a ∈ range x.toTable.A, ∑ j2 ∈ range x.toTable.J2, ∑ lane ∈ range 32,
    v card j1 a j2 i lane * v card j1 a j2 j lane
def totals (L : Layout) (D : Wide 𝔽) (t : Slab) (x : Tenant.V) (i : ℕ) : 𝔽 := let v := X.virtual σ (L.part D t · · · 0 · ·) x
  ∑ card ∈ range c, ∑ j1 ∈ range x.toTable.J1, ∑ a ∈ range x.toTable.A, ∑ j2 ∈ range x.toTable.J2, ∑ lane ∈ range 32, v card j1 a j2 i lane
end House.V

/-! ## Copies -/
/-- Copy.V.Is, where a chunk has as many groups as the count says. A tenant is queried with the A of its house. -/
def Copy.V.IsBy (k : Copy.V) (q : Queries.V) (θ θ₀ : Tabs 𝔽) : Prop := ∀ d ∈ k.queried, let t := d.table.toTable; let G := d.count / (t.J1 * t.J2)
  ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ i < G, ∀ card < c, ∀ row < Table.rows.V k.whole, ∀ lane < 32, let x := d.first + (G * (t.J2 * j1 + j2) + i)
    k.whole.slab.entry θ card (x / k.whole.A) (x % k.whole.A) 0 row lane = k.source' q θ₀ d j1 j2 i card row lane
/-- k is the copy of the tenant x of X, whose places d were queried, and y is k as a tenant of the copy with m pages in a run. -/
structure Tenant.V.Copied (x : Tenant.V) (X : House.V) (q : Queries.V) (d : Queried.V) (m : ℕ) (k : Copy.V) (y : Tenant.V) : Prop where
  tenant : y.toTable = k.whole ∧ y.toTenancy = x.toTenancy ∧ m * y.page = x.page
  groups : x.toTable.A = X.toTable.A ∨ q.g ∣ x.toTable.A ∧ X.ownWords = false
  queried : k.queried = [⟨⟨{ x.toTable with A := X.toTable.A }, d.table.first + x.page * (Table.blocks.V X.toTable * block)⟩, 0,
    Table.chunks.V x.toTable * ceilDiv x.toTable.A q.g, d.stage⟩]
  (source : k.source = if X.ownWords then none else some x.toTable) (unpaged : k.page = none)
  whole : k.pieces = k.whole ∧ k.whole.Plain ∧ k.whole.hashed ∧ k.whole.coded = [] ∧ k.whole.J2 = 1 ∧ m * k.whole.J1 = Table.chunks.V x.toTable ∧
    k.whole.A = m * ceilDiv x.toTable.A q.g ∧ k.whole.slots = x.toTable.slots ∧ k.whole.width = x.toTable.width ∧ k.whole.align = x.toTable.align ∧
    k.whole.rules = x.toTable.rules ∧ k.whole.zeros = 0 ∧ k.whole.aside = false ∧ k.whole.keepsChunks = false
  loose : x.toTable.keepsChunks = false ∧ x.toTable.zeros = 0
  picks : ∀ e ∈ k.queried, ∃ M ∈ q.picks.lookup x.id, let t := x.toTable; let G := ceilDiv t.A q.g
    M.shape = [q.sides * (t.J1 * t.J2 * G), q.sides * (t.J1 * t.A * t.J2)] ∧ ∀ side < q.sides, ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ i < G, ∀ p,
      M [t.J1 * t.J2 * G * side + (G * (t.J2 * j1 + j2) + i), p] =
        if p = t.J2 * (t.A * (t.J1 * side + j1) + q.picked e.table side j1 j2 i) + j2 then 1 else 0
/-- C is the copy of the house X, and z is C among the riders. -/
structure House.V.Copied (X C : House.V) (q : Queries.V) (z : Copy.V) : Prop where
  (built : X.Built ∧ C.Built) (plain : X.toTable.hashed = false ∧ X.outer = 1) (hashed : C.toTable.hashed ∧ C.ownWords = X.ownWords)
  (rider : z.whole = C.toTable ∧ z.pieces = C.toTable ∧ z.source = some X.toTable) (unpaged : z.page = none)
  each : ∃ d, z.queried = [d] ∧ d.table.toTable = X.toTable ∧
    List.Forall₂ (fun x (p : Copy.V × Tenant.V) => x.Copied X q d C.outer p.1 p.2) X.tenants (C.copies.zip C.tenants) ∧ C.copies.length = C.tenants.length
namespace Lodging.V
variable (l : Lodging.V)
def all : List Tenant.V := l.houses.flatMap (·.tenants)
def Has (id : ℕ) : Prop := ∃ x ∈ l.all, x.id = id
/-- The copies that have constraints of their own. -/
def returned (S : Stages.V) : List Copy.V :=
  (S.copies.flatMap fun k => (l.houses.find? (·.id = k.whole.id)).elim [k] (·.copies)).filter (·.source.isSome)
/-- It keeps words of its own under a root. -/
def Worded (t : Table.V) : Prop := t.coded ≠ [] ∨ l.tenancies.lookup t.id = none
/-- The limbs spell the bits. -/
def Spelled (σ : Sides) (θ : Tabs 𝔽) : Prop := ∀ q ∈ l.bits, ∀ j < l.b.shape.prod,
  ∑ k ∈ range 4, (fraction (2 ^ (64 * k)) (2 ^ 133) : ℤ) * θ q.1 [q.2, j, k] = σ.val j 0
def veil (σ : Sides) (u : SecretV) (μ : Meanings) : 𝔽 := (l.onU.map fun v => σ.val v.bit v.side * v.form (u.at μ 2) (u.at μ)).sum
end Lodging.V
def Direct.SecretV.Own (x : SecretV) (s : Direct.State) (shape : List ℕ) : Prop := Odd x.key ∧ s.Fixed x.key ∧ x.entry = id ∧ x.shape = shape
/-- **The secrets b, s and veiled.** u is the last fold, and μ is read at these keys and at u's. -/
structure Lodging.V.Keys (l : Lodging.V) (σ : Sides) (μ : Meanings) (u : SecretV) (s : Direct.State) : Prop where
  unhoused : l.bits = none → l.houses = [] ∧ l.owed = [] ∧ l.veiled = none
  b : l.bits.isSome → ∃ n, c ∣ n ∧ l.b.Own s [n] ∧ Boxed μ l.b fun i => σ.val (i.getD 0 0) 0
  sides : l.owed ≠ [] → l.s.Own s [largest l.owed + 1, 2] ∧ Boxed μ l.s fun i => if l.owed.min?.get! ≤ i.getD 0 0 then σ.val (i.getD 0 0) (i.getD 1 0) else 0
  onU : ∀ v ∈ l.onU, v.bit ∈ l.owed ∧ v.side < 2 ∧ (IsLinearMap 𝔽 fun p : Values × Values => v.form (u.entry p.1) (u.entry p.2)) ∧
    ∀ y y' z z' : Values, (∀ card < c, ∀ i < v.upTo, y [card, i] = y' [card, i]) → (∀ card < c, ∀ i < u.shape.tail.prod, z [card, i] = z' [card, i]) →
      v.form (u.entry y) (u.entry z) = v.form (u.entry y') (u.entry z')
  veiled : l.veiled.elim (l.onU = []) fun x => l.owed ≠ [] ∧ x.Own s [] ∧ (Even u.key ∧ s.Fixed u.key) ∧ Boxed μ x fun _ => l.veil σ u μ

namespace Direct
variable (σ : Sides) (l : Lodging.V) (x : Stage.V)
def _root_.Readable.Stage.V.CleanIn (θ : Tabs F) : Prop := x.Clean θ ∧ ∀ X ∈ l.houses, X.Gathers σ θ ∧ ∀ y ∈ X.tenants, y.toTable.Clean θ
/-- Houses are tables of the stage, and tenants aren't. -/
structure Lodges (count : ℕ) : Prop where
  houses : ∀ X ∈ l.houses, X.Built ∧ X.toTable ∈ x.tables.map (·.toTable) ∧ (X.toTable.hashed = false → X.outer = 1)
  apart : (l.all.map (·.id)).Nodup ∧ ∀ y ∈ l.all, y.id < count ∧ y.id ≠ x.Y.id ∧ ∀ t ∈ x.tables, t.toTable.id ≠ y.id
  plain : x.plain = none
  once : (l.houses.map (·.id)).Nodup
/-- The Gram matrices of a table of the stage. -/
def Grams (t : Placed.V) (D : Wide F) (Is : SecretV → ℕ → (ℕ → ℕ → F) → Prop) (Gs : List SecretV) : Prop := ∃ G more, Gs = G :: more ∧
  Is G t.slab.rows (x.layout.gram D t.slab) ∧ (l.houses.find? (·.id = t.toTable.id)).elim (more = []) fun X =>
    List.Forall₂ (fun y G => Is G t.slab.rows (X.gram σ x.layout D t.slab y)) X.tenants more

/-! ## Soundness -/
variable (γ : Ghost) (w : All)
/-- Within a stage, tenants are what they are. -/
def Ghost.inner : Ghost := { γ with ref := fun i => if l.Has i then γ.θ i else γ.ref i }
/-- What the references of a prescribed house are. -/
def Refers (X : House.V) : Prop := X.Gathers σ γ.ref ∧ ∀ y ∈ X.tenants, y.id ≺ γ.base ∧ y.toTable.Refers γ.Ω γ.ref ∧
  if X.ownWords then y.toTable.hashed ∧ y.toTable.coded ≠ [] ∧ Table.asHashed.V y.toTable ∈ w.2.b.hashed else y.toTable.hashed = false
/-- **Between stages**, the houses are copies. -/
structure LodgedIn : Prop where
  keys : l.Keys σ γ.μ w.1.before.u w.2.s
  houses : ∀ C ∈ l.houses, ∃ X z, z ∈ w.1.copies ∧ X.Copied C w.last z ∧ Refers σ γ w X
  once : (l.houses.map (·.id)).Nodup
  apart : (l.all.map (·.id)).Nodup ∧ ∀ y ∈ l.all, γ.base ∌ y.id ∧ y.id < w.2.s.count ∧ ∀ t ∈ w.1.copies.map (·.whole) ++ w.1.syndromes, t.id ≠ y.id
structure Housing : Prop extends Lodges l x w.2.s.count where
  (keys : l.Keys σ γ.μ w.1.before.u w.2.s) (lodges : ∀ X ∈ l.houses, X.Lodges σ γ.θ)
  refers : ∀ X ∈ l.houses, X.toTable.hashed = false → Refers σ γ w X
structure BegunIn : Prop extends Housing σ l x γ w where
  within : Within x (γ.inner l) w
  chain : x.chain.Drawn x.layout ∧ (x.chain.sifting c).Lucky x.layout (x.decoded γ w) (2 ^ 49)
  print : ∃ P, (γ.debt ↔ x.CleanIn σ l γ.θ ∧ P) ∧ WillShow x.fingerprint γ.θ γ.Ω w.2.b (x.CleanIn σ l γ.θ → P)
  printed : ∀ f ∈ x.fingerprint, ∀ y ∈ f.tables, (∃ t ∈ x.tables, t.toTable.id = y.toTable.id) ∨ l.Has y.toTable.id
structure RootedIn (y : AfterRootC.V) : Prop extends Housing σ l x γ w where
  (within : Within x (γ.inner l) w) (closed : w.1.onU = none ∧ l.veiled = none) (chain : x.chain.Drawn x.layout)
  owed : l.owed = l.all.map (·.toTenancy.bit)
  grams : List.Forall₂ (fun t => Grams σ l x t (x.decoded γ w) fun G n v =>
    w.2.s.Fixed G.key ∧ G.shape = [n, n] ∧ Boxed γ.μ G fun i => v (i.getD 0 0) (i.getD 1 0)) x.tables y.grams
  chained : List.Forall₂ (fun t z => w.2.s.Fixed z.key ∧ z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ Boxed γ.μ z fun i =>
    x.layout.values (x.decoded γ w) t.slab ((x.chain.sifting c).v y.onSums) (i.getD 0 0) (i.getD 1 0) (i.getD 2 0) (i.getD 3 0)) x.tables y.chained
  pays : let L := x.layout; let D := x.decoded γ w
    x.Near γ w → (∀ t ∈ L.tables, ∀ i < t.rows, L.totals D t i = L.gram D t i i) →
    (∀ t ∈ x.tables, ∀ X ∈ l.houses, X.id = t.toTable.id → ∀ y ∈ X.tenants, ∀ i < X.rows, X.totals σ L D t.slab y i = X.gram σ L D t.slab y i i) → γ.debt
structure RolledIn (f : Folded.V) : Prop extends Housing σ l x γ w where
  (rolled : RolledUp x f (γ.inner l) w) (owed : l.owed = l.all.map (·.toTenancy.bit))
def _root_.Readable.Stage.V.OpensIn (base : Set ℕ) : Set ℕ := {id | id ≺ base ∨ (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id}
end Direct

/-! ## The honest prover -/
attribute [-instance] Direct.decoded
namespace Direct.Spot'
variable (a : Spot') (g : Aside) (σ : Hid → Sides) (l : Lodging.V) (x : Stage.V)
/-- The bits are the witness's. -/
structure Keyed : Prop where
  (read : l.bits.isSome → ∀ h, σ h = .read l.bits (a.θ h)) (spelled : ∀ h, a.L.path h → l.Spelled (σ h) (a.θ h)) (low : ∀ q ∈ l.bits, q.1 < a.s.count)
  keys : ∀ h (D : Decoding) μ, a.Means h D μ → l.Keys (σ h) μ a.w.1.before.u a.s
  sheet : l.veiled.isSome → ∃ y ∈ a.o.sheets, y.all.key = a.w.1.before.u.key ∧ y.maskedWeights = 2
def Housed (X : House.V) : Prop := (∀ y ∈ X.tenants, a.Right y.toTable) ∧ ∀ h, a.L.path h → X.Lodges (σ h) (a.θ h) ∧ X.Gathers (σ h) (a.θ h)
structure Lodged : Prop where
  keyed : a.Keyed σ l
  houses : ∀ C ∈ l.houses, a.Housed σ C ∧ ∃ X z, z ∈ a.w.1.copies ∧ X.Copied C a.w.last z ∧ a.Housed σ X ∧
    ∀ k ∈ C.copies, ∀ h, a.L.path h → k.IsBy a.w.last (a.θ h) (a.θ h)
  once : (l.houses.map (·.id)).Nodup
  apart : (l.all.map (·.id)).Nodup ∧ ∀ y ∈ l.all, g.base ∌ y.id ∧ ∀ t ∈ a.w.1.copies.map (·.whole) ++ a.w.1.syndromes, t.id ≠ y.id
structure Housing : Prop extends Lodges l x a.s.count, a.Within g x where
  (keyed : a.Keyed σ l) (housed : ∀ X ∈ l.houses, a.Housed σ X)
structure BegunIn : Prop extends a.Housing g σ l x where
  print : ∀ f ∈ x.fingerprint, (f.Formed a.w.2.b.hashed False ∧ f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ)) ∧ ∀ y ∈ f.tables,
    ((∃ t ∈ x.tables, t.toTable.id = y.toTable.id) ∨ l.Has y.toTable.id) ∧
    ∀ h, a.L.path h → y.slab.Bits c (f.shown (a.θ h)) ∧ y.Agrees (g.Ω h) (f.shown (a.θ h))
structure RootedIn (y : AfterRootC.V) : Prop extends a.Housing g σ l x where
  (closed : a.w.1.onU = none ∧ l.veiled = none) (owed : l.owed = l.all.map (·.toTenancy.bit))
  grams : ∀ h, List.Forall₂ (fun t => Grams (σ h) l x t (a.X x h) fun G n v =>
    Odd G.key ∧ a.s.Fixed G.key ∧ G.shape = [n, n] ∧ Boxed (a.ν h) G fun i => v (i.getD 0 0) (i.getD 1 0)) x.tables y.grams
  chained : List.Forall₂ (fun t z => Odd z.key ∧ a.s.Fixed z.key ∧ z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ ∀ h, Boxed (a.ν h) z fun i =>
    x.layout.values (a.X x h) t.slab (Mind.chained x y) (i.getD 0 0) (i.getD 1 0) (i.getD 2 0) (i.getD 3 0)) x.tables y.chained
structure RolledIn (f : Folded.V) : Prop extends a.Housing g σ l x where
  (rolled : a.Rolled g x f) (owed : l.owed = l.all.map (·.toTenancy.bit))
end Direct.Spot'
end Readable
