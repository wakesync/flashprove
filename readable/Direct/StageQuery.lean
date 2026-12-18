-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 7 of a stage. -/
import Direct.StageLast
import Direct.RegionHand
import Direct.QueryPoint
import Direct.Opening
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V} {f : Folded.V} {y : Copy.V} {L : Layout}
/-- The state without the syndromes' table, which the last stage doesn't hash. -/
abbrev All.bare (w : All) : All := ({ w.1 with syndromes := [] }, w.2)
/-- The copy shows that u is the reference's fold at its places. -/
def Repays (γ : Ghost) (w : All) (L : Layout) (y : Copy.V) : Prop :=
  ∃ v, y.Picks w.last (w.last.u γ.μ) v ∧ y.Picks w.last (w.1.before.of L (L.laid γ.ref)) v
theorem Repays.back (fine : γ.Fine w) (g : γ.Later w γ' w') (pos : 0 < w.2.d.queries.size) (h : Repays γ' w' L y) : Repays γ w L y := by
  obtain ⟨l, last⟩ := g.last
  have : w.last ∈ w.2.d.queries := by rw [All.last, getElem!_pos _ _ (by omega)]; exact Array.getElem_mem _
  have e : w.last.u γ'.μ = w.last.u γ.μ := by simp only [Queries.V.u, g.low.keeps.at (fine.low.d.2 _ this).2]
  rw [Repays, last, g.riders.1, g.same.2.1] at h
  rw [Repays, ← e]; exact h
/-- Fine reads neither the debt nor the riders. -/
theorem Ghost.Fine.riders (h : γ.Fine w) (debt copies syndromes) {regionCopies} (H : Stages.V.Housing { w.1 with regionCopies } γ.base w.2.s.count) :
    Fine { γ with debt } ({ w.1 with copies, syndromes, regionCopies }, w.2) := by
  refine ⟨h.low, h.base, { H with }, h.rows, ?_⟩
  have := h.onU; revert this; show _ → w.1.onU.elim _ _; cases w.1.onU; · exact id
  exact Exists.imp fun _ => Exists.imp fun _ u => { u with }
theorem _root_.Readable.Stages.V.Housing.cleared {S : Stages.V} {b n} (h : S.Housing b n) : Stages.V.Housing { S with regionCopies := [] } b n :=
  { h with each R m := h.each R (List.mem_append_right _ m), apart := (List.flatMap_append ▸ h.apart).of_append_right, copies := nofun }
/-- Behind the queries. -/
theorem RolledUp.queried (h : RolledUp x f γ w) (fine : γ.Fine w) {q all s last} (a : AfterQueries w.2.d w.2.s f x.A.g last q all s)
    (luck : Sampled x.layout q fun side n => x.layout.row (f.u.at γ.μ) side n = f.of x.layout (x.layout.laid γ.ref) side n) (Y) :
    let w' : All := ({ w.1 with copies := all, syndromes := Y, regionCopies := [] }, w.2.b, w.2.d.with q, w.2.i, w.2.o, s)
    γ.Turn w r γ w' ∧ ((if x.plain.isSome then Y = [] else Y = [x.Y]) → Between γ w') ∧ ((∀ y ∈ all, Repays γ w' x.layout y) → γ.debt) := by
  intro w'
  obtain ⟨n, u, b, rfl, le, ⟨⟨folded, g, -⟩, fine', owed⟩, new, perm⟩ := a
  obtain ⟨before, tables, lies, -, -, -, z, onU, stage⟩ := h.fold
  have gains := ((fine.low.o.state.1.at u b).more le).at
  obtain ⟨⟨low, -⟩, f₁, holds⟩ := fine.gains gains r
  have size : w'.2.d.queries.size = w.2.d.queries.size + 1 := Array.size_push _
  have last : w'.last = q := by simp [All.last, w']
  have pays (all : ∀ y ∈ all, Repays γ w' x.layout y) : γ.debt := h.pays fun absent => g ▸ luck (fun side a n b off => by
      simp [absent side a n b off, Folded.V.of, Layout.fold, Layout.onRows, Finset.sum_apply, Layout.laid_off off]) fun t m side c j1 d j2 e a k => by
    obtain ⟨y, my, m⟩ := List.mem_flatMap.1 (perm.mem_iff.2 (folded ▸ m))
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
    obtain ⟨v, one, two⟩ := all y my
    rw [last] at one two
    have c' : side < q.sides := by rw [Queries.V.sides, folded, ← lies.sides]; exact c
    have := (one p mp side c' j1 d j2 e a k).symm.trans (two p mp side c' j1 d j2 e a k)
    rwa [show w'.1.before = f from before, show q.u γ.μ = x.layout.row (f.u.at γ.μ) by
      unfold Queries.V.u Queries.V.layout Layout.row; rw [folded, lies.layout.cards, lies.cards]] at this
  refine ⟨⟨{ low with queries := fun k p m => ⟨p.onCopies, ?_⟩ }, ⟨rfl, rfl, rfl⟩, ⟨{ f₁.low with d := (QueryState.V.stable fine' fun k _ => gains.toKeeps γ.μ k).1 },
    f₁.base, { f₁.plain.cleared with }, f₁.rows, ?_⟩, fun k => ?_, rfl, fun _ _ y m => ⟨y, m⟩⟩, fun hY => ⟨fun t m => ?_, fun id y m => ?_, fun y m => ?_, nofun, _, fun _ => before ▸ lies, pays⟩, pays⟩
  · exact (Array.getElem?_push_lt (Array.getElem?_eq_some_iff.1 m).1).trans (congrArg _ (Array.getElem?_eq_some_iff.1 m).2)
  · have := f₁.onU; revert this; show w.1.onU.elim _ _ → w.1.onU.elim _ _; rw [onU]
    exact Exists.imp fun _ => Exists.imp fun _ u => { u with stage := ⟨by omega, fun p m => by
      rw [stage] at m; cases Array.getElem?_push_size.symm.trans m; exact folded.trans before.symm⟩ }
  · simpa using (holds ⟨by have := k.1; rwa [Low.Holds, show w'.2.d.owed _ = _ from owed _] at this, k.2⟩).1
  · obtain ⟨a, b, -, d, e, k⟩ := h.Y
    revert hY k; cases x.plain <;> rintro rfl k; swap; · cases m
    cases List.mem_singleton.1 m; exact ⟨a, b, d, e.trans_le le, k⟩
  · exact (h.rows id y m).imp_right fun ⟨a, b⟩ => by rw [b] at hY; cases hY; exact ⟨_, .head _, a.symm⟩
  · obtain ⟨of, a, b, -⟩ := new.each y m
    obtain ⟨k, -, pieces, -⟩ := of.pieces
    rw [last, size, g]
    refine ⟨Nat.succ_pos _, before ▸ of, ?_, fine.base.lacks a, b, folded.trans before.symm, fun d m => ?_⟩
    · rw [pieces]
      refine ⟨of.whole.2.2.1, (absurd of.whole.2.2.2.1 ·), of.pos.2.2.2.2, ?_, fun e => absurd (of.whole.2.1.symm.trans e) nofun⟩
      cases e : y.source
      · exact (of.hashed e).2.2.1.trans_le (zero_le)
      · exact (of.own _ e).2.2.2.2.2.1.trans_le (Nat.sub_le ..)
    · obtain ⟨a, b, -, e⟩ := h.tables _ (tables ▸ (Of.mem of m).1); exact ⟨a, b, e⟩
theorem Ghost.Turn.step {γ'' w''} (a : γ.Turn w r γ' w') {P} (b : γ'.Step w' r γ'' w'' r P) (rows : w''.1.rowValues = w'.1.rowValues) : γ.Turn w r γ'' w'' :=
  ⟨a.low.trans b.later.low, by simp only [b.later.same, a.same, and_self], b.fine, fun k => a.holds (b.holds k).1, b.later.regions.1.trans a.regions,
    fun id l y m => a.rows id l y (by rwa [Stages.V.Has, rows] at m)⟩
/-- The copies of the last stage are tested at once. -/
theorem wp_lastCopies (fine : γ.Fine w) (h : Between γ w.bare) (hashed : ∀ t ∈ w.1.before.tables, t.toTable.hashed)
    (lies : w.1.before.Lies L) (one : L.sides = 1) (onCard : w.1.before.onCard.shape = [L.half])
    (bare : ∀ y ∈ w.1.copies, y.source = none → y.forms = []) :
    wp (w.1.copies.forM (lastCopy.V · w.1.before)) w fun _ w' => ∃ γ', γ.Step w r γ' w' r (∀ y ∈ w.1.copies, Repays γ w L y) ∧ w'.1 = w.1 := by
  refine wp_forM (fun done w' => ∃ γ', γ.Step w r γ' w' r (∀ y ∈ done, Repays γ w L y) ∧ w'.1 = w.1)
    ⟨γ, ⟨.refl, fine, (⟨·, List.forall_mem_nil _⟩)⟩, rfl⟩ ?_
  rintro done y rest ⟨_, v⟩ e ⟨γ', g, rfl⟩
  have m : y ∈ w.1.copies := by simp [e]
  obtain ⟨pos, of, -, -, -, last, refs⟩ := (h.later (w' := All.bare (w.1, v)) { fine with plain := { fine.plain with } } ⟨g.later.low, g.later.same, ⟨rfl, rfl⟩, rfl, rfl, rfl, g.later.riders.2.2.2⟩
    fun _ y m => .inr ⟨y, m⟩).copies y m
  have all d (m : d ∈ y.queried) := hashed _ (Of.mem of m).1
  refine wp_mono (wp_lastCopy (w := (w.1, v)) (r := r) g.fine pos last of (Option.eq_none_iff_forall_ne_some.2 fun t e => ?_)
    (fun d m => ⟨(refs d m).2.1, (refs d m).2.2 (all d m)⟩) lies one onCard (bare y m)) fun _ w' ⟨γ'', k, same⟩ => ⟨γ'', ⟨g.later.trans k.later, k.fine, fun a =>
      ((g.trans k).holds a).imp_right fun b => List.forall_mem_append.2 ⟨b.1, List.forall_mem_singleton.2 (Repays.back fine g.later (h.copies y m).1 b.2)⟩⟩, same⟩
  obtain ⟨a, b, -⟩ := of.own t e
  obtain ⟨d, m, rfl⟩ := List.mem_map.1 (a ▸ List.mem_singleton_self t)
  exact absurd ((all d m).symm.trans b) nofun
theorem none_own {all : List Copy.V} {ts g stage} (hashed : ∀ t ∈ ts, t.toTable.hashed) (of : ∀ y ∈ all, y.Of ts g stage) :
    all.filter (·.source.isSome) ⊆ [] := fun y m => by
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 m).2; have O := of y (List.mem_of_mem_filter m)
  obtain ⟨p, u, rfl⟩ := List.mem_map.1 (O.source_mem e); cases (O.own _ e).2.1.symm.trans (hashed p u)
theorem _root_.Readable.Stages.V.Housing.older {S S' : Stages.V} {b b' n n'} (h : S'.Housing b' n') (k : S.Housing b n) (none : S'.regionCopies = [])
    (e : S'.regions = S.regions) : S'.Housing b' n := { h with
  each R m := (h.each R m).imp_right (.imp_right fun _ => (k.each R (List.mem_append_right _ (by simpa [Stages.V.lodged, none, e] using m))).2.2) }
theorem wp_stageQuery (fine : γ.Fine w) (h : RolledUp x f γ w) : wp (Stage.query.V x f) w fun copies w' => ∃ γ', γ.Turn w r γ' w' ∧ Between γ' w' ∧
    w'.1.before = f ∧ w'.2.d.queries.size = w.2.d.queries.size + 1 ∧ (x.plain = none → ∃ ls, copies = ls.flatten ∧
      List.Forall₂ (x.Hands w'.1.regionCopies) (w'.1.copies.filter (·.source.isSome)) ls) ∧
    (x.plain.isSome → w'.1.copies = []) ∧ w'.1.rowValues = w.1.rowValues := by
  unfold Stage.query.V
  refine wp_then (fine.spec spec_openColumns r) ?_
  rintro _ _ ⟨_, o, s, rfl, ⟨rfl, -⟩, g⟩
  simp only [Pi.zero_apply, add_zero] at g
  have turn : γ.Turn w r γ (w.withO o s) := ⟨g.later.low, ⟨rfl, rfl, rfl⟩, g.fine, fun k => (g.holds k).1, rfl, fun _ _ y m => ⟨y, m⟩⟩
  have h₁ : RolledUp x f γ (w.withO o s) := ⟨(h.toWithin.later fine g.later.low ⟨rfl, rfl, rfl⟩).1, h.fold, h.rows, h.pays⟩
  obtain ⟨before, tables, lies, lies', -, -, z, onU, -⟩ := h.fold
  obtain ⟨_, _, waits⟩ := (congrArg (Option.elim · _ _) onU).mp g.fine.onU
  refine wp_bind (wp_get (wp_bind (wp_fromD (wp_mono (wp_queryColumns g.fine.low.d lies
    (before ▸ ⟨Nat.even_iff.1 waits.u.1, waits.u.2.1⟩) fun side n =>
      x.layout.row (f.u.at γ.μ) side n = f.of x.layout (x.layout.laid γ.ref) side n) fun all _ ⟨q, s', e, after, luck⟩ => ?_))))
  have next := h₁.queried (r := r) g.fine after luck
  obtain ⟨n, _, _, rfl, le, -, new, -⟩ := after
  subst e
  refine wp_bind (wp_modifyGet ?_)
  extract_lets rest
  suffices ∀ γ' w', γ.Turn (w.withO o s) r γ' w' → Between γ' w' → w'.1.before = f → w'.2.d.queries.size = w.2.d.queries.size + 1 →
      (x.plain = none → all = w'.1.copies) → (x.plain.isSome → w'.1.copies = []) → w'.1.rowValues = w.1.rowValues → w'.1.regionCopies = [] →
      all.filter (·.source.isSome) ⊆ w'.1.copies → wp (rest ()) w' _ by
    obtain ⟨a, b, pays⟩ := next [x.Y]
    refine wp_ite (fun last => ?_) fun plain => this _ _ a (b (by rw [if_neg plain])) before (Array.size_push _) (fun _ => rfl) (absurd · plain) rfl rfl
      (List.filter_subset_self _)
    have free := a.fine.riders True all [x.Y] a.fine.plain
    have between := (next []).2.1 (by rw [if_pos last])
    subst before
    refine wp_then (wp_lastCopies (r := r) free ⟨List.forall_mem_nil _, between.rows, between.copies, nofun, _, fun _ => lies, fun _ => trivial⟩ (tables ▸ h.last last) lies
      (h.laid.2.2.2.2 last) lies'.onCard fun y m e => ((new.each y m).2.2.2 last e).2) ?_
    rintro _ ⟨_, v⟩ ⟨γ', k, rfl⟩
    obtain ⟨θ, ref, base, debt⟩ := k.later.same
    refine wp_bind (wp_modifyGet (this γ' ({ w.1 with copies := [], syndromes := [], regionCopies := [] }, v) ⟨a.low.trans k.later.low, ⟨θ, ref, base⟩, k.fine.riders _ [] [] k.fine.plain,
      fun u => ?_, rfl, fun _ _ y m => ⟨y, m⟩⟩ ⟨List.forall_mem_nil _, fun id y m => ?_, List.forall_mem_nil _, nofun, x.layout, (absurd rfl ·),
        fun _ => debt.2 trivial⟩ rfl (k.later.riders.2.2.2.trans (Array.size_push _)) (fun e => by simp [e] at last) (fun _ => rfl) rfl rfl
      (none_own (tables ▸ h.last last) fun y m => (new.each y m).1)))
    · exact a.holds ⟨(k.holds u).1.1, pays (k.holds u).2⟩
    · exact (between.rows id y m).imp_left (base ▸ ·)
  intro γ' w' a b before size same none rows empty sub
  refine wp_then (a.fine.spec spec_openFolded r) ?_
  rintro _ _ ⟨_, o', s'', rfl, ⟨rfl, -⟩, k⟩
  simp only [Pi.zero_apply, add_zero] at k
  replace b := b.later a.fine k.later fun _ y m => .inr ⟨y, m⟩
  replace a := a.step k rfl
  have each y (m : y ∈ all.filter (·.source.isSome)) := new.each y (List.mem_of_mem_filter m)
  refine wp_then (wp_handOn (base := γ'.base) h.lodged.1 empty (a.fine.plain.older g.fine.plain empty a.regions) ⟨a.same.2.2 ▸ g.fine.base, a.low.count⟩
    (fun y m => ⟨tables ▸ (each y m).1, (List.mem_filter.1 m).2, (each y m).2.1, (b.copies y (sub m)).2.2.2.2.1⟩)
    (List.pairwise_map.2 ((new.apart.filter _).imp ne_of_lt))) ?_
  rintro out _ ⟨Rs, n, H, rfl⟩
  have k := a.fine.gains (a.fine.low.o.state.1.more H.count) r
  rw [Pi.zero_apply, add_zero] at k
  have riding := H.riding h.lodged.1 (fun y m => ⟨sub m, (each y m).1⟩) (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun y m =>
    let ⟨_, O, _, _, lt, _⟩ := b.copies y m; let ⟨_, _, e, _⟩ := O.pieces; e ▸ lt, fun Y m => (b.syndromes Y m).2.2.2.1⟩)
  replace b := b.later a.fine k.later fun _ y m => .inr ⟨y, m⟩
  replace a := a.step k rfl
  exact wp_bind (wp_get (wp_bind (wp_fromP (wp_ghost (wp_pure ⟨γ', ⟨turn.low.trans a.low, a.same, a.fine.riders _ _ _ H.housing, turn.holds ∘ a.holds,
    a.regions, a.rows⟩, { b with lodged := riding }, before, size, fun e => same e ▸ H.hands, none, rows⟩)))))
end Readable.Direct
