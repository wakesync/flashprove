-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The state of the column queries: what it owes, and its links. -/
import Direct.Twins.Queries
import Direct.Twins.Copying
import Direct.QueryTerm
import Direct.TensorForms
noncomputable section
open scoped Classical
namespace Readable
open Direct Finset
local notation "𝔽" => Direct.F
variable [Setting]

omit [Setting] in
theorem Direct.digits_iff {n i a z : ℕ} (h : a < n) : n * i + a = z ↔ a = z % n ∧ i = z / n :=
  ⟨by rintro rfl; simp [Nat.mod_eq_of_lt h, Nat.mul_add_div (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h], by rintro ⟨rfl, rfl⟩; exact Nat.div_add_mod ..⟩
/-- If rows are cut anew: the axes of slots count as places, and the copy's first axis has the slots of a row. -/
def Grid.V.apart (t : Grid.V) : Axes := if t.table.slots = volume t.slots then [] else t.slots
def Grid.V.abreast (t : Grid.V) : ℕ := if t.table.slots = volume t.slots then 1 else t.table.slots
def Grid.V.lead (t : Grid.V) : ℕ := if t.table.slots = volume t.slots then 0 else 1
/-- a links the copy t of the places d to their source. -/
structure Links (q : Queries.V) (a : Atom.V) (c : Copy.V) (d : Queried.V) (t source : Grid.V) : Prop where
  kind : (∃ e, a.kind = .link (1 + (Grid.place.V t).length) c t source e) ∧ t.table = c.whole
  (own : c.Own q source.table d) (fair : source.Fair ∧ ({ t with table := { t.table with zeros := 0 } } : Grid.V).Fair)
  (good : a.Good) (tagged : a.tag.number ≠ none) (isPublic : a.reads = [] ∧ a.parts = [] ∧ a.hasLink)
  axes : a.axes = t.card :: Grid.place.V t ++ Grid.drawn.V source
  (sides : q.sides = 2) (cards : t.card.size = Setting.parameters.cards) (slots : source.table.slots = volume source.slots)
  (whole : q.g ∣ volume source.along)
  same : t.card = source.card ∧ t.slots = source.slots ∧ t.lanes = source.lanes ∧ t.j2 = [] ∧ t.fields = source.fields
  /-- The copy's places are (chunk, the source's first axes, group). -/
  cut : ∃ k runs upper group, k = ((List.range (source.along.length + 1)).filter fun k => volume (source.along.drop k) % q.g = 0).getLast?.getD 0 ∧
    Grid.place.V t = runs ++ upper ++ [group] ∧ volume runs = volume source.j1 * volume source.j2 ∧
    sizes upper = sizes (live (source.along.take k)) ∧ q.g * group.size = volume (source.along.drop k) ∧
    (c.page.isSome → runs = t.j1)
  paged : c.page.isSome → t.j1 = source.j1 ++ source.j2
  val : ∀ θ η, InRange η → let G := volume source.along / q.g; let y := index (Grid.place.V t) η
    a.val θ (a.axes.map η) = if source.table.liveAt (y / G) = 1 ∧ index (source.j1 ++ source.j2) η = y / G ∧ index source.along η =
      q.g * (y % G) + q.digit (Queries.offset.V q d.table (η t.card / (t.card.size / 2)) (c.pageOf (y / G)) (y % G)) % q.g then 1 else 0
/-- The same for a table without masks, whose rows may be cut anew. -/
structure CutLinks (q : Queries.V) (a : Atom.V) (d : Queried.V) (t source : Grid.V) : Prop where
  kind : ∃ c e, a.kind = .link (1 + (Grid.place.V t).length) c t source e ∧ c.queried = [d] ∧ t.table = c.whole
  (good : a.Good) (tagged : a.tag.number ≠ none) (isPublic : a.reads = [] ∧ a.parts = [] ∧ a.hasLink)
  axes : a.axes = t.card :: Grid.place.V t ++ (Grid.place.V source ++ source.apart)
  (sides : q.sides = 2) (cards : t.card.size = Setting.parameters.cards)
  table : ∀ chunk < d.table.toTable.J1 * d.table.toTable.J2, ∀ i, q.g * i < volume source.along → d.table.slab.group q.g chunk i < q.toFolded.numbers / q.g
  plain : source.table.paged = none ∧ d.table.toTable.J2 = source.table.J2 ∧ ∀ m ∈ source.masks, m = []
  sized : d.table.toTable.J1 = volume source.j1 ∧ volume source.along ≤ d.table.toTable.A ∧
    source.abreast * d.table.toTable.J2 = volume (source.j2 ++ source.apart)
  (whole : q.g ∣ volume source.along) (width : source.table.width ≤ t.table.width)
  same : t.card = source.card ∧ source.apart ++ t.slots = source.slots ∧ t.lanes = source.lanes ∧ t.j2 = [] ∧ t.fields = source.fields
  proper : (Grid.axes.V t).Nodup ∧ (∀ m ∈ t.masks, m = []) ∧ ∀ v ∈ Grid.place.V t, v.copy = 0
  copy : volume (t.j1.drop source.lead) = t.table.J1 ∧ volume t.along = t.table.A ∧
    t.table.J1 * t.table.A = volume source.j1 * d.table.toTable.J2 * (volume source.along / q.g)
  lead : volume (t.j1.take source.lead) = source.abreast ∧ source.lead < t.j1.length
  /-- The copy's places are (chunk, the source's first axes, group). -/
  cut : ∃ k runs upper group, k = ((List.range (source.along.length + 1)).filter fun k => volume (source.along.drop k) % q.g = 0).getLast?.getD 0 ∧
    (Grid.place.V t).drop source.lead = runs ++ upper ++ [group] ∧ volume runs = volume source.j1 * d.table.toTable.J2 ∧
    sizes upper = sizes (live (source.along.take k)) ∧ q.g * group.size = volume (source.along.drop k)
  val : ∀ θ, ∀ card < t.card.size, ∀ s x j1 i j2, InBox s (sizes (t.j1.take source.lead)) → InBox x (sizes ((Grid.place.V t).drop source.lead)) →
    InBox j1 (sizes source.j1) → InBox i (sizes source.along) → InBox j2 (sizes (source.j2 ++ source.apart)) →
    let G := volume source.along / q.g; let y := flat.V ((Grid.place.V t).drop source.lead) x; let z := flat.V (source.j2 ++ source.apart) j2
    a.val θ (card :: (s ++ x) ++ (j1 ++ i ++ j2)) = if flat.V (t.j1.take source.lead) s = z % source.abreast ∧
      d.table.toTable.J2 * flat.V source.j1 j1 + z / source.abreast = y / G ∧ flat.V source.along i =
      q.g * (y % G) + q.digit (Queries.offset.V q d.table (card / (t.card.size / 2)) (y / G) (y % G)) % q.g then 1 else 0

namespace QueryState.V
variable (x : QueryState.V)
structure Ok : Prop where
  queries : ∀ q ∈ x.queries, q.Ok
  deferred : ∀ y ∈ x.deferred, y.stage < x.queries.size ∧ y.Fits x.queries[y.stage]!
  links : ∀ a ∈ x.links, ∃ d t source, d.stage < x.queries.size ∧
    ((∃ c, Links x.queries[d.stage]! a c d t source) ∨ CutLinks x.queries[d.stage]! a d t source)
/-- The deferred terms. -/
def waiting : 𝔽 := (x.deferred.toList.map fun y => y.val x.queries[y.stage]!).sum
/-- **What the layer owes**: these, and the copies' weights on each u. -/
def owed (μ : Meanings) : 𝔽 := x.waiting + (x.queries.toList.map fun q => q.onU (q.u μ)).sum
def Fine (s : State) : Prop := x.Ok ∧ ∀ q ∈ x.queries, q.toFolded.u.key % 2 = 0 ∧ s.Fixed q.toFolded.u.key
variable {x}
theorem stable {s s' μ μ'} (h : x.Fine s) (keeps : ∀ key, key % 2 = 0 → s.Fixed key → s'.Fixed key ∧ μ' key = μ key) :
    x.Fine s' ∧ x.owed μ' = x.owed μ :=
  ⟨⟨h.1, fun q m => ⟨(h.2 q m).1, (keeps _ (h.2 q m).1 (h.2 q m).2).1⟩⟩, congrArg (_ + ·) (congrArg _ (List.map_congr_left fun q m => by
    have := h.2 q (Array.mem_toList_iff.1 m); simp only [Queries.V.u, SecretV.at, (keeps _ this.1 this.2).2]))⟩
theorem owed_empty (h : QueryState.empty.V x) (μ) : x.owed μ = 0 := by
  simp only [QueryState.empty.V, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, Array.isEmpty_iff, List.isEmpty_iff] at h
  rw [owed, waiting, h.1, List.sum_eq_zero (l := List.map _ x.queries.toList) (List.forall_mem_map.2 fun q m => by
    simp [Queries.V.onU, Layout.atSpots, Queries.V.weights, h.2 q (Array.mem_toList_iff.1 m)])]; simp
/-- One more deferred term. -/
def push (x : QueryState.V) (y : QueryTerm.V) : QueryState.V := { x with deferred := x.deferred.push { y with age := 0 } }
theorem defer_eq (y) : defer.V y x = pure ((), x.push y) := rfl
theorem Ok.push (h : x.Ok) {y} (lt : y.stage < x.queries.size) (fits : y.Fits x.queries[y.stage]!) :
    (x.push y).Ok ∧ (x.push y).waiting = x.waiting + y.val x.queries[y.stage]! :=
  ⟨⟨h.1, fun z m => (Array.mem_push.1 m).elim (h.2 z) (· ▸ ⟨lt, fits.1, fits.2⟩), h.3⟩, by
    obtain ⟨_, _, _, _, _, _, _, _ | _, _⟩ := y <;> simp [waiting, V.push] <;> rfl⟩
end QueryState.V
end Readable
