-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The state of the column queries: what it owes, and its links. -/
import Modular.Twins.Queries
import Modular.QueryTerm
import Modular.Tensor
import Direct.Queries
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open Finset
local notation "𝔽" => Mod.F
variable [Setting]

/-- If rows are cut anew: the axes of slots count as places, and the copy's first axis has the slots of a row. -/
def Grid.V.apart (t : Grid.V) : Axes := if t.table.slots = volume t.slots then [] else t.slots
def Grid.V.abreast (t : Grid.V) : ℕ := if t.table.slots = volume t.slots then 1 else t.table.slots
def Grid.V.lead (t : Grid.V) : ℕ := if t.table.slots = volume t.slots then 0 else 1
/-- a links the copy t of the places d to their source. -/
structure Links (q : Queries.V) (a : Atom.V) (d : Queried.V) (t source : Grid.V) : Prop where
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
/-- After n sum-checks. -/
structure Ok (n : ℕ) : Prop where
  queries : ∀ q ∈ x.queries, q.Ok
  deferred : ∀ y ∈ x.deferred, (y.stage < x.queries.size ∧ y.Fits x.queries[y.stage]!) ∧ y.age ≤ n
  links : ∀ a ∈ x.links, ∃ d t source, d.stage < x.queries.size ∧ Links x.queries[d.stage]! a d t source
/-- The deferred terms, with what they have gained. -/
def waiting (since : ℕ → 𝔽) : 𝔽 := (x.deferred.toList.map fun y => since y.age * y.val x.queries[y.stage]!).sum
variable {x} {n : ℕ}
theorem Ok.later (h : x.Ok n) {m} (le : n ≤ m) : x.Ok m := { h with deferred y k := (h.deferred y k).imp_right le.trans' }
theorem Ok.scale {s : State} (h : x.Ok s.gains.length) (c) : x.waiting (s.scale c).since = c * x.waiting s.since := by
  rw [waiting, waiting, ← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun y m => by rw [State.since_scale, if_pos (h.deferred y (by simpa using m)).2, mul_assoc])
/-- One more deferred term. -/
def push (x : QueryState.V) (y : QueryTerm.V) (age : ℕ) : QueryState.V := { x with deferred := x.deferred.push { y with age } }
theorem Ok.push (h : x.Ok n) {y} (lt : y.stage < x.queries.size) (fits : y.Fits x.queries[y.stage]!) (since) :
    (x.push y n).Ok n ∧ (x.push y n).waiting since = x.waiting since + since n * y.val x.queries[y.stage]! :=
  ⟨⟨h.1, fun z m => (Array.mem_push.1 m).elim (h.2 z) (· ▸ ⟨⟨lt, fits.1, fits.2⟩, le_rfl⟩), h.3⟩, by simp [waiting, V.push, QueryTerm.V.val]⟩
end QueryState.V
end Readable.Direct.Mod
