-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The step that copies regions. -/
import Direct.RegionCopy
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List
variable [Setting] {base : Set ℕ} {R : Region.V} {y : Copy.V} {l : List Copy.V} {x : Stage.V} {w : All} {m low g stage : ℕ}
theorem _root_.Readable.Stage.V.Lodged.region (h : x.Lodged m) {t} (a : t ∈ x.tables.map (·.toTable)) (e : Stage.region.V x t = some R) :
    R ∈ x.regions ∧ R.toTable = t :=
  have u := mem_of_find?_eq_some e
  ⟨u, inj_on_of_nodup_map (f := (·.id)) (by rw [map_map]; exact h.apart.of_cons.of_append_left) (h.each R u).2.1 a (by simpa using find?_some e)⟩
structure Handed (x : Stage.V) (S : Stages.V) (base : Set ℕ) (low : ℕ) (l out : List Copy.V) (all : List Region.V) (n : ℕ) : Prop where
  (count : low ≤ n) (housing : Stages.V.Housing { S with regionCopies := all } base n)
  each : ∀ R' ∈ all, (∀ i ∈ R'.ids, low ≤ i) ∧ ∃ y ∈ l, ∃ R ∈ x.regions, ∃ ks, R.Copies y ks ∧ R' = R.copied y ks
  hands : ∃ ls, out = ls.flatten ∧ Forall₂ (x.Hands all) l ls
theorem Handed.riding {S : Stages.V} {out all n tables} (h : Handed x S base low l out all n) (lodged : x.Lodged m)
    (of : ∀ y ∈ l, y ∈ S.copies ∧ y.Of tables g stage) (old : ∀ t ∈ S.copies.map (·.pieces) ++ S.syndromes, t.id < low) :
    Stages.V.Riding { S with regionCopies := all } := fun R' a =>
  let ⟨u, y, b, R, d, _, C, e⟩ := h.each R' a
  ⟨⟨y, (of y b).1, e ▸ (Copies.sizes (lodged.each R d).1 C (of y b).2).2.2⟩, fun t v k => (old t v).not_ge (u _ k)⟩
variable [Judge]
theorem wp_copyRegion {s : State} (source : y.source = some R.toTable) : wp (Region.copy.V R y) s fun z s' => ∃ n, s.count ≤ n ∧ s' = { s with count := n } ∧
    z.1 = R.copied y z.2 ∧ R.Copies y z.2 ∧ z.1.ids.Nodup ∧ ∀ i ∈ z.1.ids, s.count ≤ i ∧ i < n := by
  refine wp_ite (fun _ => wp_bind (wp_require fun whole => wp_then (wp_mapM (fun ps ks s' => ∃ n, s.count ≤ n ∧ s' = { s with count := n } ∧
    Forall₂ (fun p k => ∃ id, k = R.copyAt y p id) ps ks ∧ (ks.map (·.whole.id)).Nodup ∧ ∀ i ∈ ks.map (·.whole.id), s.count ≤ i ∧ i < n)
    ⟨_, le_rfl, rfl, .nil, .nil, nofun⟩ ?_) fun ks _ ⟨n, a, b, d, e⟩ => wp_pure ⟨n, a, b, rfl, ⟨source, of_decide_eq_true whole, d⟩, by rwa [Region.V.ids, map_map]⟩))
    fun _ => wp_fail
  rintro _ p _ ks _ - ⟨n, a, rfl, d, e, f⟩
  refine wp_bind (wp_fresh fun id le => wp_pure ⟨id + 1, by dsimp only at le; omega, rfl, rel_append d (.cons ⟨id, rfl⟩ .nil), ?_⟩)
  rw [map_append, forall_mem_append, map_singleton, forall_mem_singleton, nodup_append]; dsimp only at le ⊢
  exact ⟨⟨e, nodup_singleton _, fun i u j v => by have := f i u; rw [mem_singleton.1 v]; omega⟩, fun i u => by have := f i u; omega, by omega⟩
theorem wp_handOn (lodged : x.Lodged m) (none : w.1.regionCopies = []) (old : w.1.Housing base low) (le : base ≼ low ∧ low ≤ w.2.s.count)
    (each : ∀ y ∈ l, y.Of x.tables g stage ∧ y.source.isSome ∧ low ≤ y.whole.id ∧ y.whole.id < w.2.s.count) (apart : (l.map (·.whole.id)).Nodup) :
    wp (l.flatMapM (Stage.handOn.V x)) w fun out w' => ∃ all n, Handed x w.1 base w.2.s.count l out all n ∧
      w' = ({ w.1 with regionCopies := all }, (w.withO w.2.o { w.2.s with count := n }).2) := by
  refine wp_flatMapM (fun l out (w' : All) => ∃ all n, Handed x w.1 base w.2.s.count l out all n ∧
    w' = ({ w.1 with regionCopies := all }, (w.withO w.2.o { w.2.s with count := n }).2))
    ⟨_, _, ⟨le_rfl, old.more le.2, by simp [none], [], rfl, .nil⟩, rfl⟩ ?_
  rintro done y rest out _ rfl ⟨all, n, H, rfl⟩
  obtain ⟨ls, rfl, hands⟩ := H.hands; obtain ⟨O, some, a, b⟩ := each y (by simp); obtain ⟨t, source⟩ := Option.isSome_iff_exists.1 some
  have more R' u := (H.each R' u).imp_right (Exists.imp fun _ => And.imp_left (mem_append_left [y]))
  refine wp_elim (fun e => wp_pure ⟨all, n, { H with each := more, hands := ⟨ls ++ [[y]], by simp, rel_append hands (.cons (by rw [Stage.V.Hands, e]; rfl) .nil)⟩ }, rfl⟩)
    fun R e => ?_
  obtain ⟨u, v⟩ := lodged.region (by rw [source]; exact O.source_mem source) e
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_mono (wp_copyRegion (by rw [v, source]; rfl)) ?_))))))
  rintro ⟨_, ks⟩ _ ⟨k, nk : n ≤ k, rfl, rfl : _ = R.copied y ks, C, once, new : ∀ i ∈ (R.copied y ks).ids, n ≤ i ∧ i < k⟩
  have := H.count; have Z := H.housing.more nk
  replace once : (y.whole.id :: (R.copied y ks).ids).Nodup := nodup_cons.2 ⟨fun z => by have := new _ z; omega, once⟩
  refine wp_modifyGet ⟨R.copied y ks :: all, k, ⟨by omega, { Z with each := forall_mem_cons.2 ⟨⟨Copies.fine (lodged.each R u).1 C O once, le.1.lacks a,
      forall_mem_cons.2 ⟨b.trans_le (by omega), fun i z => (new i z).2⟩⟩, Z.each⟩, apart := nodup_append.2 ⟨once, Z.apart, ?_⟩, copies := forall_mem_cons.2 ⟨fun i z => le.1.lacks (by have := new i z; omega), Z.copies⟩ },
    forall_mem_cons.2 ⟨⟨fun i z => by have := new i z; omega, y, by simp, R, u, ks, C, rfl⟩, more⟩, ls ++ [ks], by simp,
    rel_append (hands.imp fun _ _ => ?_) (.cons (by rw [Stage.V.Hands, e]; exact ⟨C, .head _⟩) .nil)⟩, rfl⟩
  · rintro i z _ z' rfl
    obtain ⟨R', p, z'⟩ := mem_flatMap.1 z'; have := (H.housing.each R' p).2.2 i z'
    obtain rfl | z := mem_cons.1 z; swap; · have := new i z; omega
    obtain p | p := mem_append.1 p; swap; · exact ((old.each R' (mem_append_right _ p)).2.2 _ z').not_ge a
    obtain ⟨high, y', q, _, -, _, -, rfl⟩ := H.each R' p
    obtain z' | z' := mem_cons.1 z'; swap; · exact b.not_ge (high _ z')
    rw [map_append] at apart; exact (nodup_append.1 apart).2.2 _ (mem_map_of_mem q) _ (.head _) z'.symm
  · unfold Stage.V.Hands; cases Stage.region.V x _; exacts [id, .imp_right (mem_cons_of_mem _)]
end Readable.Direct
