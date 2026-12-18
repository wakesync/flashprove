-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Stages without regions. -/
import Direct.StageBegin
import Direct.HonestStageQuery
import Direct.StageGrow
namespace Readable.Direct
open List
variable [Setting] {γ : Ghost} {w : All} {x : Stage.V} {a : Spot'} {g : Aside} {n id : ℕ} {A : Aim} {f : Folded.V} {S : Stages.V}
section
variable (e : x.regions = [])
include e
theorem region_none (t) : Stage.region.V x t = none := by simp [Stage.region.V, e]
theorem closes_bare : x.Closes id ↔ ∃ t ∈ x.tables, t.toTable.id = id := by simp [Stage.V.Closes, e]
theorem clean_bare {θ} : x.Clean θ ↔ ∀ t ∈ x.tables, t.toTable.Clean θ := by simp [Stage.V.Clean, e]
theorem groups_bare (t) : x.groups t = [[t.slab]] := by rw [Stage.V.groups, region_none e]; rfl
theorem hands_bare {all l ls} (h : Forall₂ (x.Hands all) l ls) : ls.flatten = l := by
  induction h with | nil => rfl | cons k _ ih => rw [Stage.V.Hands, region_none e] at k; cases k; simp [ih]
theorem lodged_bare (apart : (x.Y.id :: x.tables.map (·.toTable.id)).Nodup) : x.Lodged n :=
  ⟨by simp [e, region_none e], by simp [e], by simpa [e] using apart⟩
theorem berthed_bare {tables base} (none : S.regions = [] ∧ S.regionCopies = []) (plain : ∀ t ∈ tables, t.paged = .none)
    (all : x.tables.map (·.toTable) = tables ++ (S.copies.map (·.pieces) ++ S.syndromes)) (apart : (x.tables.map (·.toTable.id)).Nodup)
    (new : ∀ t ∈ x.tables, t.toTable.id < x.Y.id) (riders : ∀ t ∈ S.copies.map (·.pieces) ++ S.syndromes, t.hashed ∧ base ∌ t.id) :
    Berthed x tables tables S S.regions base n := by
  have among {t : Placed.V} (m : t ∈ x.tables) := mem_append.1 (all ▸ mem_map_of_mem (f := Placed.V.toTable) m)
  refine ⟨all, ⟨fun t m => .inl (all ▸ mem_append_left _ m), all ▸ subset_append_right .., by simp [none], fun i lt k => ?_, fun t m u => ?_, fun _ _ => all⟩,
    lodged_bare e (nodup_cons.2 ⟨fun m => let ⟨t, m, k⟩ := mem_map.1 m; (new t m).ne k, apart⟩), by simp [e], new, fun t m => .inl ⟨m, plain t m⟩,
    fun t m => .inl ⟨m, plain t m, by simp [none]⟩, by simp [e]⟩
  · obtain ⟨t, m, rfl⟩ := (closes_bare e).1 k; exact ⟨_, (among m).resolve_right (riders _ · |>.2 lt), rfl⟩
  · simpa [region_none e, u] using (among m).resolve_right fun k => by simpa [u] using (riders _ k).1
end
variable [Unclassed]
theorem _root_.Readable.Region.V.Fine.elim {R : Region.V} (h : R.Fine) : False := by simpa [Unclassed.out] using h.classed
theorem _root_.Readable.Stage.V.Lodged.bare (h : x.Lodged n) : x.regions = [] := eq_nil_iff_forall_not_mem.2 fun R m => (h.each R m).1.elim
theorem Within.bare (h : Within x γ w) : x.regions = [] := h.lodged.1.bare
theorem Spot'.Within.bare (h : a.Within g x) : x.regions = [] := h.lodged.1.bare
theorem Within.switch (h : Within x γ w) : γ.θ = x.layout.switch (x.decoded γ w) γ.ref := h.switched.trans (h.bare ▸ rfl)
theorem Spot'.Steady.bare (h : a.Steady g) : a.w.1.regions = [] ∧ a.w.1.regionCopies = [] ∧ a.w.1.addressed = [] := h.plain.1.none Unclassed.out
theorem owed_bare {B} (h : S.Housing B n) : S.owed = 0 := by rw [Stages.V.owed, (h.none Unclassed.out).2.2]; rfl
theorem pages_bare {l : List OnPages.V} {L} (h : ∀ y ∈ l, y.Fits L f) : l = [] := eq_nil_iff_forall_not_mem.2 fun y m => (h y m).region.elim
theorem wp_queryBare {r} (fine : γ.Fine w) (h : RolledUp x f γ w) : wp (Stage.query.V x f) w fun copies w' => ∃ γ', γ.Turn w r γ' w' ∧ Between γ' w' ∧
    w'.1.before = f ∧ w'.2.d.queries.size = w.2.d.queries.size + 1 ∧ (x.plain = none → copies = w'.1.copies.filter (·.source.isSome)) ∧
    (x.plain.isSome → w'.1.copies = []) ∧ w'.1.rowValues = w.1.rowValues :=
  wp_mono (wp_stageQuery fine h) fun _ _ ⟨γ', p, q, b, d, e, k⟩ => ⟨γ', p, q, b, d, fun u => let ⟨_, i, j⟩ := e u; i.trans (hands_bare h.toWithin.bare j), k⟩
theorem hp_queryBare {r} (st : a.Stands g r) (h : a.Rolled g x f) : Treads A (Stage.query.V x f) a g (fun _ => r) fun copies a' g' => a'.Idle g' ∧
    a'.w.1.before = f ∧ a'.w.2.d.queries.size = a.w.2.d.queries.size + 1 ∧ (x.plain = none → copies = a'.w.1.copies.filter (·.source.isSome)) ∧
    (x.plain.isSome → a'.w.1.copies = []) ∧ a'.w.1.rowValues = a.w.1.rowValues := by
  let _ := A.judge; have step : hp A _ _ _ _ := hp_stageQuery st h
  refine hp_mono step ?_
  rintro _ _ _ ⟨ν, g', p, q, i, b, d, e, k⟩
  exact ⟨ν, g', p, q, i, b, d, (e · |>.elim fun _ j => j.1.trans (hands_bare h.toWithin.bare j.2)), k⟩
end Readable.Direct
