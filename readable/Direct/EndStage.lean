-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From root C to the copies. -/
import Direct.StageFold
import Direct.StagePage
import Direct.StageReduce
import Direct.Twins.RunStage
import Direct.Reference
import Direct.Copies
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Stand List
variable [Setting] {γ : Ghost} {w : All} {x : Stage.V} {r : F} {K : ℕ → Prop} {closing : List Ruled.V}
/-- Copies that keep their constraints have the references. -/
def Rights (w : All) (closing zs : List Ruled.V) (ref : Tabs F) : Prop := ∀ θ, (∀ z ∈ zs, ∀ η, InRange η → z.toGrid.live η → z.Met θ false η) →
  (∀ R ∈ w.1.regionCopies, R.Viewed θ ∧ R.Clean θ) → (∀ y ∈ closing, y.hashed = false → y.Forced θ ref) →
  ∀ k ∈ w.1.copies, k.source.isSome → k.pieces.Clean θ → k.Is w.last θ ref
theorem _root_.Readable.Stage.V.Hands.owns {all k l m stage} {q : Queries.V} (H : x.Hands all k l) (lodged : x.Lodged m) (ok : q.Ok)
    (free : x.Free (closing.map (·.toGrid.table))) (good : ∀ y ∈ closing, y.Good) (tables : q.toFolded.tables = x.tables)
    (O : k.Of q.toFolded.tables q.g stage) (some : k.source.isSome) :
    ∀ u ∈ l, ∃ y ∈ closing, y.hashed = false ∧ ∃ d, d.stage = stage ∧ u.Own q y.toGrid.table d := by
  obtain ⟨t, src⟩ := Option.isSome_iff_exists.1 some; have mem := tables ▸ O.source_mem src
  obtain ⟨t, a, rfl⟩ := mem_map.1 mem; replace free := free t a (O.own _ src).2.1
  rw [Stage.V.Hands, src, Option.get!_some] at H
  cases e : Stage.region.V x t.toTable <;> rw [e] at H free
  · obtain ⟨b, c⟩ := free _ (.head _); obtain ⟨y, b, d⟩ := mem_map.1 b
    exact H ▸ forall_mem_singleton.2 ⟨y, b, (congrArg (·.hashed) d).trans c, d ▸ Of.owns O src (O.plain ok src)⟩
  intro u m; obtain ⟨i, lt, id, rfl, -⟩ := Copies.each H.1 m
  obtain ⟨b, c⟩ := free _ (member_mem lt); obtain ⟨y, b, d⟩ := mem_map.1 b
  exact ⟨y, b, (congrArg (·.hashed) d).trans c,
    d ▸ Copies.owns (lodged.each _ (lodged.region mem e).1).1 H.1 O lt (d ▸ (good y b).grid.plain.2.2)⟩
abbrev All.linked (w : All) := fun links n => show All from (w.1, w.2.b, { w.2.d with links }, w.2.i, w.2.o, { w.2.s with count := n })
theorem wp_copyAll [Judge] {ks : List Copy.V} (ok : w.2.d.Ok) (pos : 0 < w.2.d.queries.size) (once : (ids closing).Nodup) (good : ∀ y ∈ closing, y.Good ∧ y.InPlace)
    (own : ∀ u ∈ ks, ∃ y ∈ closing, y.hashed = false ∧ ∃ d, d.stage = w.2.d.queries.size - 1 ∧ u.Own w.last y.toGrid.table d) :
    wp (ks.mapM fun k => (closing.find? (some ·.toGrid.table.id = k.source.map (·.id))).elim (liftO (.lift V.fail))
      fun y => StateT.lift (StateT.lift (copyOf.V y k))) w fun zs w' => ∃ links n, w.2.d.links ⊆ links ∧ w.2.s.count ≤ n ∧ w' = w.linked links n ∧ w'.2.d.Ok ∧
      Forall₂ (fun u z => ∃ y ∈ closing, y.hashed = false ∧ u.source = some y.toGrid.table ∧ CopyOf w.last u y z) ks zs := by
  refine wp_mono (wp_mapM_each (fun w' => ∃ links n, w.2.d.links ⊆ links ∧ w.2.s.count ≤ n ∧ w' = w.linked links n ∧ w'.2.d.Ok) _
    ⟨_, _, Subset.refl _, le_rfl, rfl, ok⟩ ?_) fun _ _ ⟨a, l, n, b, c, d, e⟩ => ⟨l, n, b, c, d, e, a⟩
  rintro k m _ ⟨links, n, sub, le, rfl, ok⟩
  refine wp_elim (fun _ => by wp_step) fun y e => ?_
  obtain ⟨y', a, b, d, at', O⟩ := own k m
  obtain rfl := inj_on_of_nodup_map once (mem_of_find?_eq_some e) a (by simpa [O.source] using find?_some e)
  rw [All.last, ← at'] at O ⊢
  exact wp_lift (wp_lift (wp_mono (wp_copyOf ok (show _ < w.2.d.queries.size by omega) O (good y a).1 (good y a).2) fun z _ ⟨l, n', u, v, e, ok, C⟩ =>
    ⟨⟨y, a, b, O.source, C⟩, l, n', Subset.trans sub u, le.trans v, congrArg (w.1, w.2.b, ·) e, e ▸ ok⟩))
theorem Within.same (h : Within x γ w) {s t} (a : s ∈ x.tables.map (·.toTable)) (b : t ∈ x.tables.map (·.toTable)) (e : s.id = t.id) : s = t := by
  have := pairwise_map.1 (h.laid.2.1.apart.imp And.left)
  exact inj_on_of_nodup_map (f := (·.id)) (by rw [map_map]; exact pairwise_map.2 this) a b e
theorem Between.later' {γ' w'} (h : Between γ w) (fine : γ.Fine w) (g : γ.Later w γ' w') (rows : w'.1.Open {i | i ≺ γ'.base ∨ ∃ Y ∈ w'.1.syndromes, Y.id = i}) :
    Between γ' w' := { h.later fine (w' := ({ w'.1 with rowValues := w.1.rowValues }, w'.2)) { g with } fun _ y m => .inr ⟨y, m⟩ with rows }
theorem wp_addConstants (fine : γ.Fine w) (l : List F) : wp (l.forM fun a => liftO (.lift (V.addKnown a))) w fun _ w' =>
    w'.1 = w.1 ∧ γ.Step w (r + l.sum) γ w' r := by
  induction l generalizing w with
  | nil => exact wp_pure ⟨rfl, by simpa using .refl fine⟩
  | cons a l ih =>
    refine wp_bind (wp_fromP (wp_mono (wp_addKnown fine.low.o.state.1) fun _ _ g => ?_))
    have k := fine.gains g (r + l.sum)
    exact wp_mono (ih k.fine) fun _ _ q => ⟨q.1, by simpa [add_assoc, add_comm a] using k.trans q.2⟩
theorem wp_endStage (far : Distant) (fine : γ.Fine w) (h : Begun x γ w) (last : x.plain = none) {l}
    (rows : ∀ i y, w.1.Has i y → K i ∧ i ≺ γ.base ∨ x.Closes i) (free : x.Free (closing.map (·.toGrid.table))) (once : (ids closing).Nodup)
    (good : ∀ y ∈ closing, y.Good ∧ y.InPlace ∧ (y.hashed = false → y.toGrid.table.Refers γ.Ω γ.ref)) :
    wp (endStage.V x closing l) w fun zs w' => ∃ γ' : Ghost, w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧
      γ'.Fine w' ∧ Between γ' w' ∧ (γ'.Holds w' r → γ.Holds w (r + l.sum)) ∧ (∀ i, i ≺ γ.base → ∀ y, w'.1.Has i y → K i) ∧
      w'.1.regions = w.1.regions ∧ (∀ z ∈ zs, ∃ q k y, CopyOf q k y z) ∧ Rights w' closing zs γ'.ref := by
  unfold endStage.V
  refine wp_then (wp_beginRootC (r := r + l.sum) fine) fun _ w₁ ⟨γ₁, s₁, e₁⟩ => ?_
  replace rows : ∀ i y, w₁.1.Has i y → _ := fun i y m => rows i y (by rwa [Stages.V.Has, ← e₁])
  refine wp_then (wp_rootC (r := r + l.sum) s₁.fine (h.later fine s₁.later) fun i y m => (rows i y m).imp_left fun q => s₁.later.same.2.2.1 ▸ q.2)
    fun y w₂ ⟨γ₂, l₂, e₂, f₂, k₂, rooted, g₂, r₂⟩ => wp_then (wp_addConstants (r := r) f₂ l) fun _ w₃ ⟨e₃, s₃⟩ => ?_
  replace rows : ∀ i y, w₃.1.Has i y → _ := fun i y m => (r₂ i y (e₃ ▸ m)).elim (rows i y) (.inr ∘ .inl)
  have base : γ₂.base = γ.base := e₂.2.2.trans s₁.later.same.2.2.1
  refine wp_then (wp_fold (r := r) s₃.fine far (rooted.later f₂ s₃.later (e₃ ▸ rooted.closed)) fun i y m => (rows i y m).imp_left fun q => base ▸ q.2)
    fun f w₄ ⟨γ₄, t₄, folds, gone⟩ => wp_then (wp_stageQuery (r := r) t₄.fine folds) fun ks w₅ ⟨γ₅, t₅, between, before, size, is, _, e₅⟩ => ?_
  obtain ⟨ls, rfl, hands⟩ := is last
  have ok := t₅.fine.last (by omega)
  have same : γ₅.θ = γ.θ ∧ γ₅.ref = γ.ref ∧ γ₅.base = γ.base := by simp only [t₅.same, t₄.same, e₂, s₁.later.same, and_self]
  have of k (m : k ∈ w₅.1.copies) : w₅.last.toFolded.tables = x.tables ∧ k.Of w₅.last.toFolded.tables w₅.last.g (w₅.2.d.queries.size - 1) :=
    let ⟨_, O, _, _, _, e, _⟩ := between.copies k m; e ▸ ⟨before ▸ folds.fold.2.1, O⟩
  refine wp_mono (wp_copyAll t₅.fine.low.d.1 (by omega) once (fun y m => ⟨(good y m).1, (good y m).2.1⟩) (forall_mem_flatten.2 fun l m =>
    let ⟨k, a, H⟩ := mate_of hands m; have a := mem_filter.1 a
    H.owns h.lodged.1 ok free (good · · |>.1) (of k a.1).1 (of k a.1).2 a.2)) ?_
  rintro zs _ ⟨links, n, sub, le, rfl, ok', all⟩
  have k := t₅.fine.gains (t₅.fine.low.o.state.1.more le) r
  have s := (add_zero r ▸ k :).trans (k.fine.stepLow (r := r) (r' := r) (P := True) (v := (w₅.linked links n).2)
    { Low.Later.refl with links := sub } rfl { k.fine.low with d := ⟨ok', k.fine.low.d.2⟩ } (⟨·, trivial⟩))
  refine ⟨γ₅, s₁.later.low.trans (l₂.trans (s₃.later.low.trans (t₄.low.trans (t₅.low.trans s.later.low)))), same, s.fine,
    between.later t₅.fine s.later fun i y m => .inr ⟨y, m⟩, fun q => (s₁.holds (k₂ (s₃.holds (t₄.holds (t₅.holds (s.holds q).1))).1)).1, fun i lt y m => ?_,
    by rw [← s₁.later.regions.1, ← g₂, ← e₃, ← t₄.regions, ← t₅.regions], fun z m => let ⟨_, _, _, _, _, _, C⟩ := mate_of all m; ⟨_, _, _, C⟩,
    fun θ met paged one k m some clean => ?_⟩
  · replace m : w₄.1.Has i y := by rwa [Stages.V.Has, ← e₅]
    obtain ⟨z, q⟩ := t₄.rows i (base ▸ lt) y m
    exact ((rows i z q).resolve_right fun u => gone i u y m).1
  obtain ⟨l, a, H⟩ := mate_of hands.flip (mem_filter.2 ⟨m, some⟩); obtain ⟨tables, O⟩ := of k m
  have mirrors u (b : u ∈ l) t (src : t ∈ u.source) (narrow : u.Narrow t θ) : u.Mirrors w₅.last t θ γ₅.ref ∧
      t.Columns γ₅.ref fun v => ∀ row < Table.rows.V t, t.slots * t.width ≤ row → v row = 0 := by
    obtain ⟨z, c, y, d, e, f, C⟩ := mate_of all.flip (mem_flatten.2 ⟨l, a, b⟩); cases f.symm.trans src
    have pad := ((if_neg (by simpa using e)).mp ((good y d).2.2 e)).2
    exact ⟨C.sound _ _ (one y d e) narrow (met z c), same.2.1 ▸ fun _ a _ b _ c _ d _ e _ f => (pad _ a _ b _ c _ d _ e _ f).2⟩
  obtain ⟨t, src⟩ := Option.isSome_iff_exists.1 some
  replace H : x.Hands _ k l := H
  rw [Stage.V.Hands, src, Option.get!_some] at H
  cases e : Stage.region.V x t <;> rw [e] at H
  · obtain ⟨u, v⟩ := mirrors k (H ▸ .head _) t src ((O.clean_iff src).1 clean).1
    exact O.is_of_clean ok src (fun _ e _ a _ b _ c _ d _ f _ g => by cases src.symm.trans e; exact v _ b _ d _ c _ a _ g _ f) clean
      ((O.mirrors src (O.plain ok src)).1 u)
  obtain ⟨u, rfl⟩ := h.lodged.1.region (tables ▸ O.source_mem src) e; have Z := (h.lodged.1.each _ u).1; obtain ⟨viewed, clean⟩ := paged _ H.2
  exact Copies.is Z H.1 O (t₅.fine.plain.each _ (mem_append_left _ H.2)).1 ok (same.2.1 ▸ h.lodged.2 _ u (O.own _ src).2.1) viewed clean
    fun p b t c => mirrors p b t c (Copies.narrow Z H.1 b (clean.2 _ (mem_map_of_mem b)) t c)
end Readable.Direct
