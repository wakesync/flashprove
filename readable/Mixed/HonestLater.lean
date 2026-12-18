-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest states of a stage with houses are kept by other steps. -/
import Mixed.Later
import Direct.HonestRunStage
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Stand
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {σ : Hid → Sides} {l : Lodging.V} {d : Descent.V} {r : Hid → F} {x : Stage.V}
local notation "c" => cardCount
/-- The form of an honest step with houses. -/
def TreadsIn (A : Aim) {β} (m : StateT Lodging.V (StateT Descent.V HSV) β) (l : Lodging.V) (d : Descent.V) (a : Spot') (g : Aside) (r' : β → Hid → F)
    (facts : β → Lodging.V → Spot' → Aside → Prop) : Prop :=
  hp A m (l, d, a.w) a.L fun b p L => ∃ ν g', let a' : Spot' := ⟨p.2.2, L, ν⟩; p.2.1 = d ∧ a.On g a' g' ∧ a'.Stands g' (r' b) ∧ facts b p.1 a' g'
section
variable {s : Sides} {θ θ' : Tabs F} {X : House.V}
theorem lodged_same {y} (e : θ' X.id = θ X.id) : X.lodged s θ' y = X.lodged s θ y := by
  unfold House.V.lodged; rw [entry_congr (t := X.toTable.slab) e]
theorem gathered_same (e : ∀ y ∈ X.tenants, θ' y.id = θ y.id) : X.gathered s θ' = X.gathered s θ := by
  unfold House.V.gathered; congr; funext i
  exact congrArg _ (List.map_congr_left fun y m => by rw [entry_congr (t := y.toTable.slab) (e y m)])
theorem _root_.Readable.House.V.Copied.mem {C q z k} (h : X.Copied C q z) (m : k ∈ C.copies) :
    ∃ x ∈ X.tenants, ∃ y ∈ C.tenants, ∃ d, z.queried = [d] ∧ d.table.toTable = X.toTable ∧ x.Copied X q d C.outer k y := by
  obtain ⟨d, a, b, all, len⟩ := h.each; obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
  have n : i < (C.copies.zip C.tenants).length := by simp [← len, lt]
  exact ⟨_, List.getElem_mem (all.length_eq ▸ n), _, List.getElem_mem (len ▸ lt), d, a, b, by simpa using all.get (all.length_eq ▸ n) n⟩
end
theorem Spot'.Keyed.on (h : a.Keyed σ l) (k : a.On g a' g') (before : a'.w.1.before = a.w.1.before) : a'.Keyed σ l where
  read b z := (h.read b z).trans (funext fun j => decide_eq_decide.2 (exists_congr fun q => and_congr_right fun m => by rw [k.tables _ (h.low q m)]))
  spelled z p q m := by rw [k.tables _ (h.low q m)]; exact h.spelled z (k.grown.le.path p) q m
  low q m := (h.low q m).trans_le k.count
  keys z D μ m := before ▸ (h.keys z D μ (k.means m)).keeps fun _ f => ⟨k.fixed _ f, rfl⟩
  sheet v := by
    obtain ⟨y, m, e⟩ := h.sheet v; obtain ⟨i, m⟩ := Array.getElem?_of_mem m; obtain ⟨y', m', u⟩ := k.sheets i y m
    exact ⟨y', Array.mem_of_getElem? m', by rwa [u.1, u.2.1, before]⟩
theorem Spot'.Housed.on {X} (h : a.Housed σ X) (low : X.id < a.s.count) (k : a.On g a' g') : a'.Housed σ X :=
  ⟨fun y m => (h.1 y m).on k, fun z p => have e y m := k.tables _ (h.1 y m).2.1 z; have u := h.2 z (k.grown.le.path p)
    ⟨fun y m => (e y m).trans ((u.1 y m).trans (lodged_same (k.tables _ low z)).symm), (k.tables _ low z).trans (u.2.trans (gathered_same e).symm)⟩⟩
theorem Spot'.Lodged.on' (h : a.Lodged g σ l) (idle : a.Idle g) (k : a.On g a' g') (same : a'.w.1.before = a.w.1.before ∧ a'.w.1.copies = a.w.1.copies ∧
    a'.w.1.syndromes = a.w.1.syndromes ∧ a'.w.2.d.queries.size = a.w.2.d.queries.size) : a'.Lodged g' σ l := by
  obtain ⟨before, copies, syndromes, size⟩ := same; obtain ⟨n, last⟩ := k.last size
  refine { h with keyed := h.keyed.on k before, houses := fun C m => ?_, apart := by rw [k.base, copies, syndromes]; exact h.apart }
  obtain ⟨housed, X, z, u, v, housed', is⟩ := h.houses C m; obtain ⟨d, a₁, a₂, all, len⟩ := v.each; have w := idle.copies z u
  refine ⟨housed.on (by have := w.right.2.1; rwa [v.rider.2.1] at this) k, X, z, copies ▸ u,
    last ▸ { v with each := ⟨d, a₁, a₂, all.imp fun _ _ y => { y with }, len⟩ },
    housed'.on (by have := (w.sources d (a₁ ▸ .head _)).2.1; rwa [a₂] at this) k, fun y m z p e i => ?_⟩
  obtain ⟨x, b₁, t, b₂, _, -, -, b⟩ := v.mem m
  have whole : y.whole.slab.id < a.s.count := by have := (housed.1 t b₂).2.1; rwa [b.tenant.1] at this
  have source : e.table.slab.id < a.s.count := by cases List.mem_singleton.1 (b.queried ▸ i); exact (housed'.1 x b₁).2.1
  rw [last]; simpa only [Copy.V.source', k.entry whole, k.entry (t := e.table.slab) source] using! is y m z (k.grown.le.path p) e i
theorem Spot'.Lodged.on (h : a.Lodged g σ l) (idle : a.Idle g) (k : a.On g a' g') (same : a.Same a') : a'.Lodged g' σ l := h.on' idle k (same.2.imp_right (.imp_right (.imp_right And.left)))
theorem Spot'.BegunIn.on (h : a.BegunIn g σ l x) (k : a.On g a' g') (same : a.Same a') : a'.BegunIn g' σ l x := by
  have table {id} (m : ∃ t ∈ x.tables, t.toTable.id = id) : id < a.s.count := let ⟨t, b, e⟩ := m; e ▸ (h.tables t b).2.1
  refine ⟨⟨{ h.toLodges with apart := h.apart.imp_right fun u y m => (u y m).imp_left (·.trans_le k.count) }, (h.toWithin.on k same.1).1,
    h.keyed.on k same.2.1, fun X m => (h.housed X m).on (table (let ⟨t, b, e⟩ := List.mem_map.1 (h.houses X m).2.1; ⟨t, b, congrArg (·.id) e⟩)) k⟩, fun f m => ?_⟩
  obtain ⟨u, v⟩ := h.print f m
  refine ⟨u.imp_left (·.mono fun t n => (k.hashed default t n).1), fun y n => ⟨(v y n).1, fun z p => ?_⟩⟩
  have := entry_congr (t := y.slab) (shown_congr (f := f) (k.tables _ ((v y n).1.elim table fun ⟨t, b, e⟩ => e ▸ (h.apart.2 t b).1) z))
  have pair : y.slab.pair (f.shown (a'.θ z)) = y.slab.pair (f.shown (a.θ z)) := by unfold Slab.pair; rw [this]
  simpa only [Slab.Bits, Printed.V.Agrees, this, pair, u.1.target (k.hashed z) y n] using (v y n).2 z (k.grown.le.path p)
theorem Spot'.begunIn_iff (keyed : a.Keyed σ l) (none : l.houses = []) : a.BegunIn g σ l x ↔ a.Begun g x ∧ x.plain = .none := by
  have no id : ¬l.Has id := by simp [Lodging.V.Has, Lodging.V.all, none]
  exact ⟨fun h => ⟨⟨h.toWithin, fun f m => (h.print f m).imp_right fun u y n => (u y n).imp_left (·.resolve_right (no _))⟩, h.plain⟩,
    fun ⟨h, e⟩ => ⟨⟨⟨by simp [none], by simp [Lodging.V.all, none], e, by simp [none]⟩, h.toWithin, keyed, by simp [none]⟩,
      fun f m => (h.print f m).imp_right fun u y n => (u y n).imp_left .inl⟩⟩
end Readable.Direct
