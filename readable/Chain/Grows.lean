-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps between stages that hash further tables. -/
import Direct.HonestRunStage
import Direct.StageBare
noncomputable section
namespace Readable.Direct
variable [Setting] [Unclassed] (n : ℕ)
/-- **Steps between stages.** Tables under n or in the base keep their meaning. Others may join the base and get row values. -/
structure Ghost.Grows (γ : Ghost) (w : All) (γ' : Ghost) (w' : All) : Prop where
  (low : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (old : ∀ i, i < n ∨ i ≺ γ.base → γ'.θ i = γ.θ i) (ref : γ'.ref = γ.ref) (debt : γ'.debt ↔ γ.debt)
  base : γ.base ⊆ γ'.base ∧ γ'.base ⊆ γ.base ∪ Set.Ici n
  riders : w'.1.before = w.1.before ∧ w'.1.copies = w.1.copies ∧ w'.1.syndromes = w.1.syndromes ∧ w'.2.d.queries.size = w.2.d.queries.size
  rows : ∀ i y, w'.1.Has i y → w.1.Has i y ∨ n ≤ i ∧ i ≺ γ'.base
  regions : w'.1.regions = w.1.regions ∧ w'.1.regionCopies = w.1.regionCopies
/-- The table is under a root, and means its bits. -/
def Ghost.Roots (γ : Ghost) (w : All) (t : Table.V) : Prop :=
  t.coded = [] ∧ t.id ≺ γ.base ∧ Table.asHashed.V t ∈ w.2.b.hashed ∧ γ.θ t.id = t.under γ.Ω
/-- Row values are on old tables or on the base. -/
def Ghost.Rowed (γ : Ghost) (w : All) : Prop := ∀ i y, w.1.Has i y → i < n ∨ i ≺ γ.base
section
open Stand
variable {n} {γ γ' γ'' : Ghost} {w w' w'' : All} {t : Table.V}
theorem Ghost.Later.grows (h : γ.Later w γ' w') (rows : ∀ i y, w'.1.Has i y → w.1.Has i y ∨ n ≤ i ∧ i ≺ γ'.base) : γ.Grows n w γ' w' :=
  ⟨h.low, fun _ _ => h.same.1 ▸ rfl, h.same.2.1, h.same.2.2.2, by simp [h.same], h.riders, rows, h.regions⟩
theorem Between.rowed (h : Between γ w) (le : w.2.s.count ≤ n) : γ.Rowed n w := fun i y m =>
  (h.rows i y m).symm.imp_left fun ⟨Y, u, e⟩ => e ▸ (h.syndromes Y u).2.2.2.1.trans_le le
namespace Ghost
theorem Grows.refl : γ.Grows n w γ w := Later.refl.grows fun _ _ => .inl
variable (k : γ.Grows n w γ' w')
include k
theorem Grows.trans (g : γ'.Grows n w' γ'' w'') : γ.Grows n w γ'' w'' := ⟨k.low.trans g.low,
  fun i m => (g.old i (m.imp_right (k.base.1 ·))).trans (k.old i m), g.ref.trans k.ref, g.debt.trans k.debt,
  ⟨k.base.1.trans g.base.1, fun _ m => (g.base.2 m).elim (k.base.2 ·) .inr⟩, by simp only [g.riders, k.riders, and_self],
  fun i y m => (g.rows i y m).elim (fun m => (k.rows i y m).imp_right (.imp_right (g.base.1 ·))) .inr, by simp only [g.regions, k.regions, and_self]⟩
theorem Grows.rowed (h : γ.Rowed n w) : γ'.Rowed n w' := fun i y m => (k.rows i y m).elim (fun m => (h i y m).imp_right (k.base.1 ·)) (.inr ·.2)
theorem Grows.roots (h : γ.Roots w t) : γ'.Roots w' t := have u := k.low.hashed _ h.2.2.1
  ⟨h.1, k.base.1 h.2.1, u.1, by rw [k.old _ (.inr h.2.1), h.2.2.2, under_congr (Hashes.bits_congr u.2)]⟩
theorem Grows.between (h : Between γ w) (fine : γ.Fine w) (le : w.2.s.count ≤ n) : Between γ' w' := by
  let N := γ'.base ∩ Set.Ici n
  have e : γ.base ∪ N = γ'.base := (Set.union_subset k.base.1 fun _ => And.left).antisymm fun _ m => (k.base.2 m).imp_right (⟨m, ·⟩)
  have := h.later (γ' := { γ' with θ := γ.θ, base := γ.base }) (w' := ({ w'.1 with rowValues := w.1.rowValues }, w'.2)) fine
    ⟨k.low, ⟨rfl, k.ref, rfl, k.debt⟩, k.regions, k.riders⟩ fun _ y m => .inr ⟨y, m⟩
  replace := this.grow (N := N) (by simpa only [k.riders] using h.old fun _ m => le.trans m.2)
  rw [Ghost.grow, e] at this
  refine { this with syndromes Y m := ?_, rows i y m := (k.rows i y m).elim (this.rows i y) (.inl ·.2) }
  simpa only [Table.V.Refers, (this.syndromes Y m).2.1, if_true, k.old _ (.inl ((h.syndromes Y (k.riders.2.2.1 ▸ m)).2.2.2.1.trans_le le))]
    using this.syndromes Y m
end Ghost
/-- **New tables under a root.** -/
theorem wp_hashNew {tables rootA r} (fine : γ.Fine w) (rows : γ.Rowed n w) (apart : (tables.map (·.id)).Nodup)
    (new : ∀ t ∈ tables, t.coded = [] ∧ n ≤ t.id ∧ t.id < w.2.s.count ∧ γ.base ∌ t.id) : wp (StateT.lift (hashTables.V tables rootA)) w fun _ w' =>
    ∃ γ', γ.Grows n w γ' w' ∧ γ'.Fine w' ∧ (w'.1 = w.1 ∧ w'.2.d = w.2.d) ∧ (∀ t ∈ tables, γ'.Roots w' t) ∧
      γ'.base = γ.base ∪ {i | i ∈ tables.map (·.id)} ∧ (γ'.Holds w' r → γ.Holds w r) := by
  refine wp_mono (wp_hashRoot (r := r) fine) ?_
  rintro _ _ ⟨Ω, b, s, rfl, k, all⟩
  let θ : Tabs F := fun i => (tables.find? (·.id = i)).elim (γ.θ i) (·.under Ω)
  have old i (m : i < n ∨ i ≺ γ.base) : θ i = γ.θ i := by
    simp only [θ]; rw [List.find?_eq_none.2 fun t u e => by cases of_decide_eq_true e; exact m.elim (new t u).2.1.not_gt (new t u).2.2.2]; rfl
  have f := k.fine.grow (N := {i | i ∈ tables.map Table.V.id}) fun i m => let ⟨t, u, e⟩ := List.mem_map.1 m
    e ▸ (new t u).2.2.1.trans_le k.later.low.count
  refine ⟨{ γ with Ω, θ, base := _ }, { k.later.grows (n := n) fun _ _ => .inl with old, rows _ _ := .inl, base := ⟨fun _ => .inl,
      fun _ => .imp_right (List.forall_mem_map.2 (fun t m => (new t m).2.1) _)⟩ }, { f with rows i y m := ?_, onU := ?_ }, ⟨rfl, rfl⟩,
    fun t m => ⟨(new t m).1, .inr (List.mem_map_of_mem m), all t m, ?_⟩, rfl, (k.holds · |>.1)⟩
  · obtain ⟨rfl, u, v⟩ := f.rows i y m
    exact ⟨rfl, { u with means := u.means.trans (by unfold RowValues.V.read Slab.read; rw [entry_congr (t := y.table.slab) (old _ (rows _ y m))]) }, v⟩
  · have := f.onU; revert this; show w.1.onU.elim _ _ → w.1.onU.elim _ _; cases w.1.onU; exacts [id, .imp fun _ => .imp fun _ u => { u with }]
  · simp only [θ]; cases e : tables.find? _; · simpa using List.find?_eq_none.1 e t m
    rw [List.inj_on_of_nodup_map apart m (List.mem_of_find?_eq_some e) (of_decide_eq_true (List.find?_some e :)).symm]; rfl
end
attribute [-instance] Readable.Direct.decoded
/-- The same for the honest prover. -/
structure Spot'.Grows (a : Spot') (g : Aside) (a' : Spot') (g' : Aside) : Prop where
  (grown : a.L.Grown a'.L) (since : a.Since a'.o a'.s a'.L) (count : a.s.count ≤ a'.s.count) (fixed : ∀ k, a.s.Fixed k → a'.s.Fixed k)
  (old : ∀ i, i < n ∨ i ≺ g.base → ∀ h, a'.θ h i = a.θ h i) (same : a.Same a') (d : a'.w.2.d = a.w.2.d)
  (base : g.base ⊆ g'.base ∧ g'.base ⊆ g.base ∪ Set.Ici n) (hashed : ∀ h, a.w.2.b.Later (g.Ω h) a'.w.2.b (g'.Ω h))
  rows : ∀ i y, a'.w.1.Has i y → a.w.1.Has i y ∨ n ≤ i ∧ i ≺ g'.base
def Spot'.Roots (a : Spot') (g : Aside) (t : Table.V) : Prop := t.coded = [] ∧ a.Right t ∧ t.id ≺ g.base ∧ Table.asHashed.V t ∈ a.w.2.b.hashed
namespace Spot'
variable {n} {A : Aim} {a a' a'' : Spot'} {g g' g'' : Aside} {t : Table.V} {r : Hid → F}
theorem On.grows (k : a.On g a' g') (st : a.Steady g) (le : n ≤ a.s.count) (same : a.Same a') (d : a'.w.2.d = a.w.2.d)
    (rows : ∀ i y, a'.w.1.Has i y → a.w.1.Has i y ∨ n ≤ i ∧ i ≺ g'.base) : a.Grows n g a' g' := ⟨k.grown, k.since, k.count, k.fixed,
  fun i m => k.tables i (m.elim (·.trans_le le) (st.base i)), same, d, by simp [k.base], k.hashed, rows⟩
theorem Grows.refl (st : a.Steady g) (le : n ≤ a.s.count) : a.Grows n g a g := (On.refl st.toBase).grows st le .refl rfl fun _ _ => .inl
section
variable (k : a.Grows n g a' g')
include k
theorem Grows.trans (u : a'.Grows n g' a'' g'') : a.Grows n g a'' g'' := ⟨k.grown.trans u.grown,
  fun x D μ m => let ⟨p, q⟩ := u.since x D μ m; (k.since x D μ p).imp_right (later_trans · q), k.count.trans u.count, fun i m => u.fixed i (k.fixed i m),
  fun i m h => (u.old i (m.imp_right (k.base.1 ·)) h).trans (k.old i m h), k.same.trans u.same, u.d.trans k.d,
  ⟨k.base.1.trans u.base.1, fun _ m => (u.base.2 m).elim (k.base.2 ·) .inr⟩, fun h => (k.hashed h).trans (u.hashed h),
  fun i y m => (u.rows i y m).elim (fun m => (k.rows i y m).imp_right (.imp_right (u.base.1 ·))) .inr⟩
theorem Grows.right (h : a.Right t) (old : t.id < n ∨ t.id ≺ g.base) : a'.Right t := ⟨h.1, h.2.1.trans_le k.count, fun z p => by
  simpa only [Table.V.Clean, Table.V.Columns, entry_congr (t := t.slab) (k.old _ old z), k.old _ old] using h.2.2 z (k.grown.le.path p)⟩
theorem Grows.roots (h : a.Roots g t) : a'.Roots g' t := ⟨h.1, k.right h.2.1 (.inr h.2.2.1), k.base.1 h.2.2.1, (k.hashed default _ h.2.2.2).1⟩
theorem Grows.idle (h : a.Idle g) (le : a.s.count ≤ n) : a'.Idle g' := by
  obtain ⟨-, before, copies, syndromes, -, regions⟩ := k.same
  have none {P : Prop} R (m : R ∈ a'.w.1.regionCopies) : P := (h.named R (regions ▸ m)).1.elim.elim
  have right {t} (u : a.Right t) := k.right u (.inl (u.2.1.trans_le le))
  have lacks {i} (u : g.base ∌ i) (lt : i < a.s.count) : g'.base ∌ i := fun m => (k.base.2 m).elim u (lt.trans_le le).not_ge
  have entry {t : Slab} (lt : t.id < a.s.count) z := entry_congr (k.old _ (.inl (lt.trans_le le)) z)
  refine ⟨fun Y m => have u := h.syndromes Y (syndromes ▸ m); ⟨right u.1, u.2.imp_left (lacks · u.1.2.1)⟩, fun i y m => ?_, fun y m => ?_,
    ⟨(none · ·), (none · ·)⟩, (none · ·)⟩
  · rw [syndromes]; exact (k.rows i y m).elim (fun m => (h.rows i y m).imp_left (k.base.1 ·)) (.inl ·.2)
  have h := h.copies y (copies ▸ m); obtain ⟨_, -, e, -⟩ := h.of.pieces
  have whole : y.whole.slab.id < a.s.count := by have := h.right.2.1; rwa [e] at this
  have last : a'.w.last = a.w.last := by unfold All.last; rw [k.d]
  refine ⟨k.d ▸ h.some, by rw [last, before]; exact h.last, by rw [last, before, k.d]; exact h.of, right h.right, lacks h.rider whole,
    fun d m => right (h.sources d m), fun z d m => ?_, fun z D μ u => ?_⟩ <;> rw [last]
  · simpa only [Copy.V.source', entry whole, entry (t := d.table.slab) (h.sources d m).2.1] using! h.is z d m
  · have : y.fold a'.w.1.before (a'.θ z) = y.fold a.w.1.before (a.θ z) := by unfold Copy.V.fold; rw [before, entry whole]
    rw [this]; exact h.folds z D μ (k.grown.allows u)
end
theorem Stands.hashNew {tables rootA} (st : a.Stands g r) (le : n ≤ a.s.count) (new : ∀ t ∈ tables, t.coded = [] ∧ n ≤ t.id ∧ a.Right t) :
    hp A (StateT.lift (hashTables.V tables rootA)) a.w a.L fun _ w L => ∃ Ω, let b : Spot' := ⟨w, L, a.ν⟩
      let g' : Aside := { g with Ω, base := g.base ∪ {i | i ∈ tables.map (·.id)} }
      a.On g b { g with Ω } ∧ a.o.After a.s a.L b.o b.s L ∧ a.Grows n g b g' ∧ b.Stands g' r ∧ w.1 = a.w.1 ∧ ∀ t ∈ tables, b.Roots g' t := by
  let _ := A.judge
  refine hp_lift (hp_mono (serves_hashTables (fun t _ => st.1.tables.map (· t.id)) _ st.1.sure st.1.b.1) ?_)
  rintro _ _ L ⟨b, Ω, _, s, rfl, goes, ⟨rfl, -, all, words⟩, holds⟩
  have lt : ∀ i ∈ tables.map (·.id), i < s.count := List.forall_mem_map.2 fun t m => (new t m).2.2.2.1.trans_le goes.after.count
  obtain ⟨k, u, v⟩ := st.goes goes (fun _ _ _ => rfl) (fun t m => (List.mem_append.1 (all ▸ m)).symm.imp_right fun m => ⟨by
    obtain ⟨t, u, rfl⟩ := List.mem_map.1 m; exact lt _ (List.mem_map_of_mem u), (words t m).2⟩) fun h D μ p v => holds h D μ p.1 v trivial
  exact ⟨Ω, k, goes.after, { k.grows st.1 le .refl rfl fun _ _ => .inl with rows _ _ := .inl, base := ⟨fun _ => .inl,
      fun _ => .imp_right (List.forall_mem_map.2 (fun t m => (new t m).2.1) _)⟩ }, ⟨u.grow lt, v⟩, rfl,
    fun t m => ⟨(new t m).1, (new t m).2.2.on k, .inr (List.mem_map_of_mem m), (words _ (List.mem_map_of_mem m)).1⟩⟩
end Spot'
end Readable.Direct
