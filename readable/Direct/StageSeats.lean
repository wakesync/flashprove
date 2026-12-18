-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Which tables a stage closes by themselves, and which in regions. -/
import Direct.InRegions
import Direct.StageBelow
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL List
variable [Setting] {S : Stages.V} {base : Set ℕ} {n i : ℕ} {R R' : Region.V} {x : Stage.V} {tables out : List Table.V} {t u : Table.V}
  {Rs old new : List Region.V} {γ γ' γ'' : Ghost} {w v w' : All} {r r' r'' : F} {P P' : Prop}
theorem same_region (h : (Rs.flatMap fun R => R.id :: R.ids).Nodup) (m : R ∈ Rs) (m' : R' ∈ Rs) (e : R.id = R'.id) : R = R' :=
  one_region h m m' (.head _) (e ▸ .head _)
theorem find_by {α} {l : List α} (p : α → Prop) [DecidablePred p] {a} (one : ∀ a ∈ l, ∀ b ∈ l, p a → p b → a = b) :
    l.find? (p ·) = some a ↔ a ∈ l ∧ p a := (find_one (by simpa using one)).trans (by simp)
theorem _root_.Readable.Region.V.Fine.idx (h : R.Fine) (m : u ∈ R.members) : R.ids.idxOf u.id < R.members.length ∧ R.members[R.ids.idxOf u.id]! = u := by
  have lt := idxOf_lt_length_of_mem (mem_map_of_mem (f := (·.id)) m); have e := getElem_idxOf lt
  rw [length_map] at lt; rw [getElem_map] at e
  exact ⟨lt, (getElem!_pos R.members _ lt).trans (inj_on_of_nodup_map h.apart.of_cons (getElem_mem _) m e)⟩
theorem Housed.regions {l} (h : Housed Rs old l base n) : (Rs.flatMap fun R => R.id :: R.ids).Nodup :=
  (nodup_append.1 (flatMap_append ▸ h.apart)).2.1
/-- The stage has out in the stead of the tables. -/
structure Berthed (x : Stage.V) (tables out : List Table.V) (S : Stages.V) (Rs : List Region.V) (base : Set ℕ) (n : ℕ) : Prop where
  (all : x.tables.map (·.toTable) = out ++ (S.copies.map (·.pieces) ++ S.syndromes)) (seats : x.Seats tables S base) (lodged : x.Lodged n)
  (apart : (x.regions.flatMap fun R => R.id :: R.ids).Nodup) (new : ∀ t ∈ x.tables, t.toTable.id < x.Y.id)
  cases : ∀ t ∈ out, t ∈ tables ∧ t.paged = none ∨ ∃ R ∈ x.regions, t = R.toTable ∧ base ∌ t.id ∧ (tables = [] → t.hashed)
  own : ∀ t ∈ tables, t ∈ out ∧ t.paged = none ∧ (∀ R ∈ Rs, t.id ∉ R.ids) ∨
    ∃ R ∈ x.regions, R ∈ Rs ∧ R.toTable ∈ out ∧ ∃ u ∈ R.members, Table.cut.V u = Table.cut.V t ∧ t.hashed = R.toTable.hashed
  mem : ∀ R ∈ x.regions, R ∈ S.regionCopies ∧ R.toTable.hashed ∨ R ∈ Rs ∧ (∀ u ∈ R.members, ∃ t ∈ tables, Table.cut.V u = Table.cut.V t) ∧
    (R.toTable.hashed = false → ∀ u ∈ R.members, u ∈ tables ∧ u.hashed = false)
theorem Quartered.seated {b low} (L : Quartered old new b low false tables out) (e : S.regions = new ++ old) (H : S.Housing base n) (riding : S.Riding)
    (ok : ∀ t ∈ tables, t.id < n ∧ (classed → t.id ≺ base)) (le : n ≤ x.Y.id) : let riders := S.copies.map (·.pieces) ++ S.syndromes
    let among (all : List Region.V) := filterMap fun t : Table.V => all.find? (·.toTable.id = t.id)
    (∀ t ∈ riders, t.hashed ∧ base ∌ t.id ∧ t.id < n) → x.tables.map (·.toTable) = out ++ riders → ((out ++ riders).map (·.id)).Nodup →
    x.regions = among S.regions out ++ among S.regionCopies riders → Berthed x tables out S S.regions base n := by
  intro riders among ride all nodup regions
  obtain ⟨plain, fresh, own, outs, filled⟩ := L; rw [← e] at own outs
  have left {R} (m : R ∈ S.regions) : R ∈ S.lodged := mem_append_right _ m
  have right {R} (m : R ∈ S.regionCopies) : R ∈ S.lodged := mem_append_left _ m
  have one {R R' i} := one_region (R := R) (R' := R') (i := i) H.apart
  have find {l R i} (sub : l ⊆ S.lodged) : l.find? (·.toTable.id = i) = .some R ↔ R ∈ l ∧ R.id = i :=
    find_by _ fun _ m _ m' a b => same_region H.apart (sub m) (sub m') (a.trans b.symm)
  have low {R i} (m : R ∈ S.regions) (a : i ∈ R.ids) : i ≺ base := by obtain ⟨u, k, rfl⟩ := mem_map.1 a; exact (H.own R m u k).1
  have apart t (a : t ∈ out) u (b : u ∈ riders) : t.id ≠ u.id := (nodup_append.1 (map_append ▸ nodup)).2.2 _ (mem_map_of_mem a) _ (mem_map_of_mem b)
  have is {R t} (m : R ∈ S.regions) (a : t ∈ out) (k : R.id = t.id) : t = R.toTable := (outs t a).elim
    (fun p => absurd (k ▸ (H.each R (left m)).2.1) ((ok t p.1).2 (H.each R (left m)).1.classed).not_ge) fun ⟨R', m', p, _⟩ => by rw [p, one (left m) (left m') (.head _) (k ▸ p ▸ .head _)]
  have rides {R} (m : R ∈ S.regionCopies) : R.toTable ∈ riders := let ⟨_, a, b⟩ := (riding R m).1; mem_append_left _ (b ▸ mem_map_of_mem a)
  have mem {R} : R ∈ x.regions ↔ R ∈ S.regions ∧ R.toTable ∈ out ∨ R ∈ S.regionCopies := by
    simp only [regions, among, mem_append, mem_filterMap, find @left, find @right]
    exact or_congr ⟨fun ⟨t, a, m, k⟩ => ⟨m, is m a k ▸ a⟩, fun ⟨m, a⟩ => ⟨_, a, m, rfl⟩⟩ ⟨fun ⟨_, _, m, _⟩ => m, fun m => ⟨_, rides m, m, rfl⟩⟩
  have sub : x.regions ⊆ S.lodged := fun _ m => (mem.1 m).elim (left ·.1) right
  have region {t R} : Stage.region.V x t = .some R ↔ R ∈ x.regions ∧ R.id = t.id := find sub
  have listed : x.regions = (out ++ riders).filterMap (Stage.region.V x) := by
    rw [filterMap_append]
    refine regions.trans (congrArg₂ _ (filterMap_congr fun t a => Option.ext fun R => ?_) (filterMap_congr fun t a => Option.ext fun R => ?_))
    · rw [find @left, region, mem]
      exact ⟨fun ⟨m, k⟩ => ⟨.inl ⟨m, is m a k ▸ a⟩, k⟩, fun ⟨m, k⟩ => ⟨m.elim (·.1) fun m => (apart t a _ (rides m) k.symm).elim, k⟩⟩
    · rw [find @right, region, mem]; exact ⟨.imp_left .inr, fun ⟨m, k⟩ => ⟨m.resolve_left fun m => apart _ m.2 t a k, k⟩⟩
  have once : x.regions.Nodup := listed ▸ (pairwise_map.1 nodup).filterMap _ fun t u ne R p _ q e =>
    ne ((region.1 p).2.symm.trans (region.1 (e ▸ q)).2)
  have whole : (x.regions.flatMap fun R => R.id :: R.ids).Nodup := nodup_flatMap.2 ⟨fun R m => (H.each R (sub m)).1.apart,
    once.imp_of_mem fun m m' ne _ a b => ne (one (sub m) (sub m') a b)⟩
  have kind {R} (m : R ∈ S.regions) (a : R.toTable ∈ out) : (∀ u ∈ R.members, ∃ t ∈ tables, Table.cut.V u = Table.cut.V t) ∧
      (R.toTable.hashed = false → ∀ u ∈ R.members, u ∈ tables ∧ u.hashed = false) := by
    obtain p | ⟨R', m', p, k, l⟩ := outs _ a; · exact absurd (H.each R (left m)).2.1 ((ok _ p.1).2 (H.each R (left m)).1.classed).not_ge
    obtain rfl := same_region H.apart (left m) (left m') (congrArg (·.id) p)
    exact ⟨l, fun f u c => ⟨(fresh R (k.resolve_right (by simp [f]))).2.2.1 c, (H.own R m u c).2.trans f⟩⟩
  have lt t (a : t ∈ out ++ riders) : t.id < n := (mem_append.1 a).elim (fun a => (outs t a).elim (fun p => (ok t p.1).1)
    fun ⟨R, m, p, _⟩ => p ▸ (H.each R (left m)).2.2 _ (.head _)) fun a => (ride t a).2.2
  have inside {t : Placed.V} (m : t ∈ x.tables) : t.toTable ∈ out ++ riders := all ▸ mem_map_of_mem m
  replace own t a := (own t a).imp_right fun ⟨R, m, b, u, c, k⟩ => show ∃ R ∈ x.regions, R ∈ S.regions ∧ R.toTable ∈ out ∧ ∃ u ∈ R.members,
    Table.cut.V u = Table.cut.V t ∧ t.hashed = R.toTable.hashed from ⟨R, mem.2 (.inl ⟨m, b⟩), m, b, u, c, k, (of_cut k).2.1.symm.trans (H.own R m u c).2⟩
  refine ⟨all, ⟨fun t a => (own t a).imp (fun p => all ▸ mem_append_left _ p.1) (.imp fun _ p => ⟨p.1, p.2.2.2⟩), all ▸ subset_append_right ..,
    fun _ m => mem.2 (.inr m), ?_, fun t m f => ?_, fun a b => plain a b ▸ all⟩, ⟨by rw [← all, filterMap_map] at listed; exact listed, fun R m => ⟨(H.each R (sub m)).1,
      all ▸ mem_append.2 ((mem.1 m).imp (·.2) rides), fun i a => (H.each R (sub m)).2.2 i (.tail _ a)⟩, ?_⟩, whole,
    fun t m => (lt _ (inside m)).trans_le le, fun t a => (outs t a).imp (fun p => ⟨p.1, p.2.1⟩) ?_, own,
    fun R m => (mem.1 m).symm.imp (fun m => ⟨m, (ride _ (rides m)).1⟩) fun m => ⟨m.1, kind m.1 m.2⟩⟩
  · rintro _ lt (⟨t, m, rfl⟩ | ⟨R, m, a⟩)
    · exact (mem_append.1 (inside m)).elim (fun a => (outs _ a).elim (⟨_, ·.1, rfl⟩) fun ⟨R, m, p, _⟩ => absurd (p ▸ (H.each R (left m)).2.1) lt.not_ge)
        fun a => absurd (ride _ a).2.1 lt.not_ge
    obtain m | m := mem.1 m; swap; · exact absurd (H.copies R m _ a) lt.not_ge
    obtain ⟨u, c, rfl⟩ := mem_map.1 a; exact ((kind m.1 m.2).1 u c).imp fun _ p => ⟨p.1, (of_cut p.2).1.symm⟩
  · have a := (mem_append.1 (inside m)).resolve_right fun a => by simpa [f] using (ride _ a).1
    cases k : Stage.region.V x t.toTable
    · exact (outs _ a).elim (by simp [·.1, f]) fun ⟨R, m, p, _⟩ => by simpa [k] using region.2 ⟨mem.2 (.inl ⟨m, p ▸ a⟩), congrArg (·.id) p.symm⟩
    · obtain ⟨p | p, q⟩ := (region.1 k).imp_left mem.1
      exacts [(kind p.1 p.2).2 (is p.1 a q ▸ f), (apart _ a _ (rides p) q.symm).elim]
  · rw [show x.tables.map (·.toTable.id) = (out ++ riders).map (·.id) by rw [← all, map_map]; rfl]
    refine nodup_cons.2 ⟨fun a => (lt_irrefl _ (Nat.lt_of_lt_of_le ?_ le)), nodup_append.2 ⟨nodup, whole.sublist (.flatMap_right _ fun _ _ => sublist_cons_self ..), ?_⟩⟩
    · obtain a | a := mem_append.1 a
      · obtain ⟨t, a, k⟩ := mem_map.1 a; exact k ▸ lt t a
      · obtain ⟨R, m, a⟩ := mem_flatMap.1 a; exact (H.each R (sub m)).2.2 _ (.tail _ a)
    rintro _ a _ b rfl; obtain ⟨t, d, rfl⟩ := mem_map.1 a; obtain ⟨R, m, b⟩ := mem_flatMap.1 b
    obtain a | a := mem_append.1 d
    · obtain p | ⟨R', m', rfl, -⟩ := outs t a
      · exact (mem.1 m).elim (p.2.2 R ·.1 b) fun m => ((ok t p.1).2 (H.each R (right m)).1.classed).not_ge (H.copies R m _ b)
      · obtain rfl := one (sub m) (left m') (.tail _ b) (.head _); exact (nodup_cons.1 (H.each R (sub m)).1.apart).1 b
    · exact (mem.1 m).elim (fun m => (low m.1 b).not_ge (ride t a).2.1) fun m => (riding R m).2 t a b
  · rintro ⟨R, m, rfl, k, -⟩
    exact ⟨R, mem.2 (.inl ⟨m, a⟩), rfl, (H.each R (left m)).2.1, fun z => k.resolve_left fun k => filled R k (subset_nil.1 (z ▸ (fresh R k).2.2.1))⟩
theorem Berthed.more {m S'} (h : Berthed x tables out S Rs base n) (le : n ≤ m) (apart : ∀ t ∈ tables, ∀ R ∈ new, t.id ∉ R.ids)
    (e : S'.copies = S.copies ∧ S'.syndromes = S.syndromes ∧ S'.regionCopies = S.regionCopies) : Berthed x tables out S' (new ++ Rs) base m := { h with
  all := e.1 ▸ e.2.1 ▸ h.all, seats := { h.seats with
    riders := e.1 ▸ e.2.1 ▸ h.seats.riders, copies := e.2.2 ▸ h.seats.copies, plain := e.1 ▸ e.2.1 ▸ h.seats.plain }
  lodged := h.lodged.more le, mem R a := e.2.2 ▸ (h.mem R a).imp_right (.imp_left (mem_append_right _))
  own t a := (h.own t a).imp (.imp_right (.imp_right fun k => forall_mem_append.2 ⟨apart t a, k⟩)) (.imp fun _ => .imp_right (.imp_left (mem_append_right _))) }

/-! ## Roots -/
abbrev All.lodge (w : All) (Rs : List Region.V) : All := ({ w.1 with regions := Rs }, w.2)
namespace Ghost
theorem Rooting.trans (a : γ.Rooting w γ' v) (b : γ'.Rooting v γ'' w') : γ.Rooting w γ'' w' :=
  fun h m => (b h (a h m).1).imp_right (·.trans (a h m).2)
theorem rooting (hashed : w.2.b.Later γ.Ω v.2.b γ'.Ω)
    (same : ∀ h, w.Held h → regionOf v.1.regions h.id = regionOf w.1.regions h.id) : γ.Rooting w γ' v := fun h m => by
  have := hashed _ m
  refine ⟨by rw [All.Held, Roofed, same h m]; exact this.1, Hashes.bits_congr ?_⟩
  simp only [roots, virtual, same h m]
  revert this; cases regionOf w.1.regions h.id; exacts [And.right, fun k => by simp only [Option.elim] at k ⊢; rw [k.2]]
theorem rooting_low {μ μ'} (l : w.2.Later μ γ.Ω μ' γ'.Ω v.2) (e : v.1.regions = w.1.regions) : γ.Rooting w γ' v :=
  rooting l.hashed fun _ _ => e ▸ rfl
theorem Later.rooting (l : γ.Later w γ' v) : γ.Rooting w γ' v := rooting_low l.low l.regions.1
theorem Turn.rooting (l : γ.Turn w r γ' v r') : γ.Rooting w γ' v := rooting_low l.low l.regions
theorem Fine.bare [Unclassed] (h : γ.Fine w) : w.1.regions = [] ∧ w.1.regionCopies = [] ∧ w.1.addressed = [] := h.plain.none Unclassed.out
theorem Fine.roots [Unclassed] (h : γ.Fine w) : γ.roots w = γ.Ω := by rw [Ghost.roots, h.bare.1]; rfl
theorem Fine.held [Unclassed] (h : γ.Fine w) {t} : w.Held t ↔ t ∈ w.2.b.hashed := by rw [All.Held, h.bare.1]; rfl
theorem Step.lodge (h : γ.Step (w.lodge old) r γ' v r' P) (g : γ'.Step (v.lodge Rs) r' γ'' w' r'' P') : γ.Step (w.lodge Rs) r γ'' w' r'' (P ∧ P') :=
  ⟨Later.trans (w' := v.lodge Rs) { h.later with regions := ⟨rfl, h.later.regions.2⟩ } g.later, g.fine,
    fun k => have := h.holds (g.holds k).1; ⟨this.1, this.2, (g.holds k).2⟩⟩
end Ghost
theorem Between.lodge (h : Between γ w) (fine : γ.Fine w) (g : γ.Later (w.lodge Rs) γ' v) (rows : v.1.rowValues = w.1.rowValues) : Between γ' v :=
  { h.later fine (w' := v.lodge w.1.regions) { g with regions := ⟨rfl, g.regions.2⟩ } fun _ y m => .inr ⟨y, by rwa [Stages.V.Has, ← rows]⟩ with }
variable (fine : γ.Fine w) (ok : Enter tables γ.base)
include fine ok
theorem wp_lodge {hashed} : wp (inRegions.V tables hashed) w fun out v => ∃ new s, let u := w.lodge (new ++ w.1.regions)
    v = u.withO w.2.o s ∧ γ.Step u r γ v r ∧ γ.Rooting w γ v ∧ Quartered w.1.regions new w.2.b w.2.s.count hashed tables out := by
  refine wp_mono (wp_inRegions fine.plain fine.base fine.low.o.state.1 ok) ?_
  rintro out _ ⟨new, s, rfl, g, H, L⟩
  have k := fine.gains g r; rw [Pi.zero_apply, add_zero] at k
  refine ⟨new, s, rfl, ⟨{ k.later with regions := ⟨rfl, rfl⟩ }, { k.fine with plain := H }, k.holds⟩, Ghost.rooting .refl fun h m => ?_, L⟩
  by_cases e : ∃ R ∈ w.1.regions, h.id ∈ R.ids
  · obtain ⟨R, a, b⟩ := e; exact (home_some H.regions (mem_append_right _ a) b).trans (home_some fine.plain.regions a b).symm
  push Not at e; have := m; rw [All.Held, Roofed, home_none e] at this
  exact (home_none (forall_mem_append.2 ⟨fun R a => (L.fresh R a).2.2.2 h this, e⟩)).trans (home_none e).symm
/-- **A root** takes tables, by themselves or in regions. -/
theorem wp_hashRegions {pre rootA} : wp (inRegions.V tables true) w fun out v => wp (StateT.lift (hashTables.V (pre ++ out) rootA)) v fun _ w' =>
    ∃ Ω new b s, let u := w.lodge (new ++ w.1.regions); w' = u.withB b w.2.o s ∧ γ.Step u r { γ with Ω } w' r ∧ γ.Rooting w { γ with Ω } w' ∧
      (∀ t ∈ pre, Table.asHashed.V t ∈ b.hashed) ∧ (∀ t ∈ tables, w'.Held (Table.asHashed.V t)) ∧ ∀ R ∈ new, R.members ⊆ tables := by
  refine wp_mono (wp_lodge (r := r) fine ok) ?_
  rintro out _ ⟨new, s, rfl, k, roots, L⟩
  refine wp_mono (wp_hashRoot (r := r) k.fine) ?_
  rintro _ _ ⟨Ω, b, s, rfl, k', held⟩
  obtain ⟨first, held⟩ := forall_mem_append.1 held
  refine ⟨Ω, new, b, s, rfl, by simpa using k.trans k', roots.trans k'.later.rooting, first, fun t m => ?_,
    fun R m => (L.fresh R m).2.2.1⟩
  obtain ⟨a, -, e⟩ | ⟨R, a, d, u, e, f⟩ := L.own t m
  · exact (congrArg (Option.elim · _ _ ∈ _) (home_none e)).mpr (held t a)
  · exact (congrArg (Option.elim · _ _ ∈ _) (home_some k.fine.plain.regions a (mem_map.2 ⟨u, e, (of_cut f).1⟩))).mpr (held _ d)
end Readable.Direct
