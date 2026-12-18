-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The step that copies a prescribed table's constraints. -/
import Direct.CopiesPlaces
import Direct.CopiesLink
import Direct.Twins.Copies
noncomputable section
namespace Readable
open Direct List
variable [Setting] {q : Queries.V} {c : Copy.V} {θ ρ : Tabs Direct.F} {y z : Ruled.V} {s : Table.V}
theorem CopyOf.shape (C : CopyOf q c y z) : (∀ a ∈ z.rules, a.axes.Nodup ∧ (∀ v ∈ a.axes, 0 < v.size ∧ v.masks = []) ∧ ∀ s ∈ a.terms, s.Good) ∧
    Fitted (Grid.sized.V z.toGrid) ∧ (∀ a ∈ z.wholes, a.1.Good) ∧ z.exact = [] :=
  ⟨fun a m => have h := C.rules a m; ⟨h.2.1, fun v k => ⟨C.grid.axes.2.2 v (h.2.2.1 k), (C.grid.axes.2.1 v (h.2.2.1 k)).2⟩, h.1⟩,
    C.grid.masks, fun a m => (C.wholes a m).1, C.exact⟩
theorem CopyOf.under (C : CopyOf q c y z) : ∀ a ∈ z.rules, z.toGrid.Under (among (Grid.sized.V z.toGrid) a.axes) := fun a k η l v m μ i =>
  have p := C.grid.placed v m μ i
  l v (mem_filter.2 ⟨mem_filter.2 ⟨m, decide_eq_true ((C.rules a k).2.2.2 (by
    simp only [Grid.V.seat, Grid.place.V, mem_cons, mem_append] at p ⊢; tauto))⟩, decide_eq_true p.1⟩) μ i
theorem CopyOf.mirrors (C : CopyOf q c y z) (narrow : c.Narrow y.toGrid.table θ) (met : ∀ η, InRange η → z.toGrid.live η → z.Met θ false η)
    (one : ∀ θ' η, InRange η → y.toGrid.live η → (∀ i ≠ y.id, θ' i = θ i) → y.AtPlace θ' false η →
      ∀ j < y.toGrid.table.width, y.toGrid.at θ' η j = y.toGrid.at ρ η j) : c.Mirrors q y.toGrid.table θ ρ :=
  C.sound θ ρ (fun _ η r l => one _ η r l fun _ n => Function.update_of_ne n ..) narrow met
theorem Copy.V.Of.plain {stage} (O : c.Of q.toFolded.tables q.g stage) (ok : q.Ok) (source : c.source = some s) : s.paged = none :=
  let ⟨t, m, e⟩ := mem_map.1 (O.source_mem source); e ▸ (ok.lies.plain t m).1
/-- **A copy that keeps its constraints has the reference.** -/
theorem CopyOf.rights {stage} (C : CopyOf q c y z) (ok : q.Ok) (O : c.Of q.toFolded.tables q.g stage) (source : c.source = some y.toGrid.table)
    (θ ref) (padded : Padding c ref) (clean : c.pieces.Clean θ) (met : ∀ η, InRange η → z.toGrid.live η → z.Met θ false η)
    (one : ∀ θ' η, InRange η → y.toGrid.live η → (∀ i ≠ y.id, θ' i = θ i) → y.AtPlace θ' false η →
      ∀ j < y.toGrid.table.width, y.toGrid.at θ' η j = y.toGrid.at ref η j) : c.Is q θ ref :=
  O.is_of_clean ok source padded clean ((O.mirrors source (O.plain ok source)).1 (C.mirrors ((O.clean_iff source).1 clean).1 met one))
/-- **An honest copy keeps its constraints.** -/
theorem CopyOf.keeps {stage honest} (C : CopyOf q c y z) (ok : q.Ok) (O : c.Of q.toFolded.tables q.g stage) (source : c.source = some y.toGrid.table)
    (padded : Padding c θ) (is : c.Is q θ θ) (h : ∀ η, InRange η → y.toGrid.live η → y.At θ honest η) :
    c.pieces.Clean θ ∧ ∀ η, InRange η → z.toGrid.live η → z.Met θ honest η :=
  have k := (O.is_iff ok source padded).1 is
  (C.honest θ honest h ((O.mirrors source (O.plain ok source)).2 k.1)).imp_left fun n => (O.clean_iff source).2 ⟨n, k.2⟩
/-- **The copy**: it changes no claim, and means CopyOf. -/
theorem wp_copyOf [Judge] {x : QueryState.V} {i o st d} (ok : x.Ok) (lt : d.stage < x.queries.size)
    (O : c.Own x.queries[d.stage]! y.toGrid.table d) (G : y.Good)
    (I : ∀ a ∈ y.rules ++ y.wholes.map fun q => (q.1 : Tensor.V), a.axes ⊆ Grid.axes.V y.toGrid) :
    wp (copyOf.V y c) (x, i, o, st) fun z r => ∃ links n, x.links ⊆ links ∧ st.count ≤ n ∧ r = ({ x with links }, i, o, { st with count := n }) ∧
      ({ x with links } : QueryState.V).Ok ∧ CopyOf x.queries[d.stage]! c y z := by
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_require fun plain => wp_then (wp_linkOf ok lt O G.grid (of_decide_eq_true plain)) ?_))))
  rintro ⟨t, link⟩ _ ⟨n, le, rfl, ok', L⟩
  obtain ⟨σ, M, number⟩ := L.moves (Nat.pos_of_dvd_of_pos (ok.queries _ (by simp [lt])).g (by decide))
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_pure (wp_lift (wp_lift (wp_lift (wp_map fun goal k h => ?_))))))))
  have := M.ruled G I (M.copier G.grid.axes.2.1.unmasked classed 32) [] nofun n { st with count := n } k rfl
  show Judge.holds goal (copyRules.V link t y _ [] k _); generalize copyRules.V link t y _ [] k _ = T at this
  induction this with
  | leaf p => obtain ⟨z, m, a, ⟨-, rfl, C⟩, rfl⟩ := p; exact h _ _ ⟨_, m, subset_cons_self .., le.trans a, rfl, ok', C.copyOf G L number⟩
  | fail => exact Judge.fail
  | any _ ih => exact Judge.any ih
  | given _ ih => exact Judge.given ih
end Readable
