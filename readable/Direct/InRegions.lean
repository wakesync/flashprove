-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Paged tables give way to regions. -/
import Direct.RegionLaws
import Direct.Dealing
import Direct.StagesLift
import Direct.HonestLogic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL List
theorem sum_before {α} {l : List α} {p q : α → Bool} (f : α → ℕ) (h : ∀ a, p a → q a) : ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum ∧
    ∀ a ∈ l, ¬p a → q a → ((l.filter p).map f).sum + f a ≤ ((l.filter q).map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := h b; have := ih.1
    refine ⟨?_, forall_mem_cons.2 ⟨fun _ _ => ?_, fun a m u v => (fun _ => ?_) (ih.2 a m u v)⟩⟩ <;> clear ih <;> cases e : p b <;> cases e' : q b <;> simp_all <;> omega
theorem addresses_apart {pages} (chunks : List Chunks) : (addresses pages chunks).Apart := by
  let l := (chunks.map (·.room)).zipIdx
  have get i (lt : i < (addresses pages chunks).members.length) : let y := (addresses pages chunks).members[i]!
      (y.2.room, i) ∈ l ∧ y.1 = ((l.filter fun z => y.2.room < z.1 ∨ y.2.room = z.1 ∧ z.2 < i).map (·.1)).sum := by
    have : i < chunks.length := by simpa [addresses] using lt
    simp [addresses, this, l, mem_zipIdx_iff_getElem?]
  refine ⟨Nat.le_pow_clog one_lt_two _, fun i lt => ?_⟩
  obtain ⟨m, e⟩ := get i lt
  refine ⟨e ▸ ((sum_before (q := fun _ => true) (·.1) (by simp)).2 _ m (by simp) rfl).trans_eq (by simp [addresses, l]), fun j lt' => ?_⟩
  obtain ⟨m', e'⟩ := get j lt'; dsimp only; rw [e, e']
  generalize Chunks.room _ = a at m ⊢; generalize Chunks.room _ = b at m' ⊢
  obtain k | k | k : i = j ∨ (b < a ∨ b = a ∧ i < j) ∨ (a < b ∨ a = b ∧ j < i) := by omega
  · exact .inl k
  · exact .inr (.inl ((sum_before (·.1) (by simp; omega)).2 _ m (by simp) (by simpa)))
  · exact .inr (.inr ((sum_before (·.1) (by simp; omega)).2 _ m' (by simp) (by simpa)))
variable [Setting] {tables : List Table.V} {hashed : Bool} {w : All} {base : Set ℕ}
theorem wp_newRegion [Judge] {pages A} {s : State} (some : tables ≠ []) (apart : (tables.map (·.id)).Nodup)
    (ok : ∀ t ∈ tables, t.Housable ∧ t.paged.isSome ∧ t.A = A ∧ t.id < s.count) : wp (newRegion.V tables pages hashed) s fun R s' =>
      s' = { s with count := R.id + 1 } ∧ s.count ≤ R.id ∧ R.Fine ∧ R.members = tables ∧ ∀ t ∈ R.toTable :: tables, t.hashed = hashed := by
  unfold newRegion.V V.classOnly
  refine wp_ite (fun on => ?_) fun _ => wp_fail
  wp_steps; rename_i fit
  simp only [decide_eq_true_eq, all_eq_true] at fit
  refine wp_elim (fun _ => wp_fail) fun x e => wp_bind (wp_fresh fun n le => wp_pure ⟨rfl, le, ?_, rfl, forall_mem_cons.2 ⟨rfl, fun t m => (fit.2.2 t m).2.2.1⟩⟩)
  have is := of_decide_eq_true (find?_some e :); have first := ok _ (head!_mem_self some)
  obtain ⟨hot, counted⟩ := (first.1.live first.2.1).1 x (mem_of_find?_eq_some e)
  have members : Forall₂ (fun t y => t ∈ tables ∧ t.paged = .some y.2) tables x.members := by
    rw [show x.members = _ from congrArg (·.members) is]; exact forall₂_iff_get.2 ⟨by simp [addresses], fun i a _ => ⟨get_mem .., by
      simpa [addresses] using (Option.some_get! _ (ok _ (getElem_mem a)).2.1).symm⟩⟩
  replace members := members.imp fun t y ⟨m, e⟩ => And.intro (ok t m).1 (And.intro e (And.intro ((ok t m).2.2.1.trans first.2.2.1.symm)
    ((fit.2.2 t m).imp_right (And.imp_right fun k => show y.2.bounds.prod = t.J1 * t.J2 by simpa [e] using! k.2.1))))
  have pages : x.pages = pages := congrArg (·.pages) is
  refine ⟨by simp [pages, pageRows], members, x.oneToOne hot counted (is ▸ addresses_apart _ :) (pages ▸ fit.2.1) fun i lt n k => ?_,
    nodup_cons.2 ⟨fun m => ?_, apart⟩, (CanonicallyOrderedAdd.mul_pos.1 fit.1).imp_left (·.trans_eq pages.symm), fun t m => (fit.2.2 t m).2.2.2.2, on⟩
  · obtain ⟨a, b, -, -, -, d⟩ := members.get (members.length_eq ▸ lt) lt
    rw [getElem!_pos x.members i lt] at k ⊢
    simpa [Table.V.liveAt, -get_eq_getElem, b] using! (a.live (b ▸ rfl)).2.2 n (d ▸ k)
  · obtain ⟨t, m, e⟩ := mem_map.1 m; exact (ok t m).2.2.2.not_ge (e ▸ le)
theorem mem_dups {α} {r : α → α → Bool} {l : List α} {a} : (a ∈ l.eraseDupsBy r → a ∈ l) ∧ (a ∈ l → ∃ b ∈ l.eraseDupsBy r, b = a ∨ r a b) :=
  match l with
  | [] => by simp
  | b :: l => by
    have := mem_dups (r := r) (l := l.filter (r · b = false)) (a := a)
    rw [eraseDupsBy_cons]; grind
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (length_filter_le ..)
theorem dups_apart : (l : List ℕ) → l.eraseDups.Nodup
  | [] => .nil
  | b :: l => by rw [eraseDups_cons]; exact nodup_cons.2 ⟨by simp, dups_apart _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (length_filter_le ..)
/-- What inRegions returns, and the regions that it makes. -/
structure Quartered (old new : List Region.V) (b : Binary.V) (low : ℕ) (hashed : Bool) (tables out : List Table.V) : Prop where
  plain : classed = false → (∀ t ∈ tables, t.paged = none) → out = tables
  fresh : ∀ R ∈ new, low ≤ R.id ∧ R.toTable.hashed = hashed ∧ R.members ⊆ tables ∧ ∀ h ∈ b.hashed, h.id ∉ R.ids
  own : ∀ t ∈ tables, t ∈ out ∧ t.paged = none ∧ (∀ R ∈ new ++ old, t.id ∉ R.ids) ∨
    ∃ R ∈ new ++ old, R.toTable ∈ out ∧ ∃ u ∈ R.members, Table.cut.V u = Table.cut.V t
  out : ∀ t ∈ out, t ∈ tables ∧ t.paged = none ∧ (∀ R ∈ new ++ old, t.id ∉ R.ids) ∨
    ∃ R ∈ new ++ old, t = R.toTable ∧ (R ∈ new ∨ t.hashed) ∧ ∀ u ∈ R.members, ∃ t ∈ tables, Table.cut.V u = Table.cut.V t
  some : ∀ R ∈ new, R.members ≠ []
variable (h : w.1.Housing base w.2.s.count) (le : base ≼ w.2.s.count) (fine : w.2.s.Fine) (ok : Enter tables base)
include h le fine ok
theorem on_inRegions [Judge] {L Q} (plain : Quartered w.1.regions [] w.2.b w.2.s.count hashed tables tables → Q tables w L)
    (next : ∀ new s out, let S := { w.1 with regions := new ++ w.1.regions }; Gains w.2.s s 0 → S.Housing base s.count →
      Quartered w.1.regions new w.2.b w.2.s.count hashed tables out → wpg (V.ghost (Mind.pages new)) s L fun _ s => Q out (All.withO (S, w.2) w.2.o s)) :
    wpg (inRegions.V tables hashed) w L Q := by
  unfold inRegions.V
  refine hp_bind (hp_get (hp_ite (fun ⟨a, b⟩ => hp_pure (plain ?_)) fun no => ?_))
  · have k t (m : t ∈ tables) : t ∈ tables ∧ t.paged = none ∧ ∀ R ∈ [] ++ w.1.regions, t.id ∉ R.ids := by simp_all
    exact ⟨fun _ _ => rfl, nofun, (.inl <| k · ·), (.inl <| k · ·), nofun⟩
  replace no (e : classed = false) (k : ∀ t ∈ tables, t.paged = none) : False := no ⟨by simp [(h.none e).1], by simpa using k⟩
  replace ok := ok.resolve_right fun k => no k.1 k.2
  hp_step; rename_i close rooted
  simp only [decide_eq_true_eq, all_eq_true, partition_eq_filter_filter] at close rooted ⊢
  generalize hf : (fun t : Table.V => Option.elim _ t _) = f at rooted ⊢
  have old R (m : R ∈ w.1.regions) := h.each R (mem_append_right _ m)
  have same {t u} (a : t ∈ tables) (b : u ∈ tables) := inj_on_of_nodup_map close.1 a b
  have cases t (m : t ∈ tables) : f t = t ∧ (∀ R ∈ w.1.regions, t.id ∉ R.ids) ∨ ∃ R ∈ w.1.regions, f t = R.toTable ∧ R.toTable.hashed ∧
      (∀ u ∈ R.members, ∃ t ∈ tables, Table.cut.V u = Table.cut.V t) ∧ ∃ u ∈ R.members, Table.cut.V u = Table.cut.V t := by
    subst hf; dsimp only; cases e : find? _ _; · exact .inl ⟨rfl, by simpa using e⟩
    have a := mem_of_find?_eq_some e; obtain ⟨u, b, d⟩ := any_eq_true.1 (find?_some e :); replace d := of_decide_eq_true d
    obtain ⟨p, q⟩ := (close.2 _ a).resolve_left (· u b (d ▸ mem_map_of_mem m)); replace q u a := (mem_map.1 (q u a)).imp fun _ => And.imp_right Eq.symm
    exact .inr ⟨_, a, rfl, p, q, u, b, let ⟨v, x, y⟩ := q u b; same m x (d.symm.trans (of_cut y).1) ▸ y⟩
  have free t (m : t ∈ tables) (p : (f t).paged.isSome) := (cases t m).resolve_right fun ⟨R, a, e, _⟩ => by simp [e, (old R a).1.table] at p
  rw [filter_map, Function.comp_def _ f, map_congr_left (g := id) fun t m => (free t (mem_filter.1 m).1 (mem_filter.1 m).2).1, map_id] at rooted ⊢
  generalize hp : tables.filter _ = paged at rooted ⊢
  have sub : paged.Sublist tables := hp ▸ filter_sublist
  have mem t : t ∈ paged ↔ t ∈ tables ∧ (f t).paged.isSome := hp ▸ mem_filter
  let ids (R : Region.V) := R.id :: R.ids
  refine hp_of (wp_mapM (fun done new v => ∃ n, w.2.s.count ≤ n ∧ v = w.withO w.2.o { w.2.s with count := n } ∧ new.Pairwise (Function.onFun List.Disjoint ids) ∧
    Forall₂ (fun A R => R.members = paged.filter (·.A = A) ∧ R.members ≠ [] ∧ R.Fine ∧ w.2.s.count ≤ R.id ∧ R.id < n ∧
      ∀ t ∈ R.toTable :: R.members, t.hashed = hashed) done new) ⟨_, le_rfl, rfl, .nil, .nil⟩ ?_) ?_
  · rintro done A rest new _ e ⟨n, up, rfl, apart, all⟩
    obtain ⟨t, m, rfl⟩ := mem_map.1 (mem_eraseDups.1 (e ▸ (by simp : A ∈ done ++ A :: rest)))
    have some : paged.filter (·.A = t.A) ≠ [] := ne_nil_of_mem (mem_filter.2 ⟨m, by simp⟩)
    have low {A u} (m : u ∈ paged.filter (·.A = A)) : u.id ≺ base := (ok u (sub.subset (mem_of_mem_filter m))).2
    refine wp_elim (fun _ => by wp_step) fun _ _ => wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_mono (wp_newRegion (A := t.A) some
      (close.1.sublist ((filter_sublist.trans sub).map _)) fun u m => let ⟨a, b⟩ := mem_filter.1 m; let ⟨a, d⟩ := (mem u).1 a
        ⟨(ok u a).1, (free u a d).1 ▸ d, of_decide_eq_true b, (low m).trans_le (le.trans up)⟩) ?_
    rintro R _ ⟨rfl, (k : n ≤ _), f, is, like⟩
    refine ⟨_, by omega, rfl, pairwise_append.2 ⟨apart, by simp, fun R' a => forall_mem_singleton.2 fun i x y => ?_⟩,
      rel_append (all.imp fun _ _ => .imp_right (.imp_right (.imp_right (.imp_right (.imp_left (by omega))))))
        (.cons ⟨is, is ▸ some, f, by omega, by omega, is ▸ like⟩ .nil)⟩
    obtain ⟨A, b, is', -, -, _, _, -⟩ := mate_of all a
    simp only [ids, Region.V.ids, mem_cons, mem_map, is, is'] at x y
    obtain rfl | ⟨u, x, rfl⟩ := x <;> obtain y | ⟨v, y, z⟩ := y; · omega
    · have := (low y).trans_le le; omega
    · have := (low x).trans_le le; omega
    obtain rfl := same (sub.subset (mem_of_mem_filter y)) (sub.subset (mem_of_mem_filter x)) z
    exact (nodup_append.1 (e ▸ dups_apart _)).2.2 A b t.A (.head _) (by simp_all)
  rintro new _ ⟨n, up, rfl, apart, all⟩
  have each R (m : R ∈ new) := (mate_of all m).choose_spec.2
  have inside R (m : R ∈ new) u (a : u ∈ R.members) : u ∈ paged := mem_of_mem_filter ((each R m).1 ▸ a)
  have low R m u a := (ok u (sub.subset (inside R m u a))).2
  have kept t (m : t ∈ tables) (p : (f t).paged = none) : f t ∈ ((tables.map f).filter (not ∘ (·.paged.isSome))).eraseDupsBy (·.id = ·.id) := by
    obtain ⟨_, a, rfl | e⟩ := (mem_dups (r := (·.id = ·.id))).2 (mem_filter (p := not ∘ (·.paged.isSome)).2 ⟨mem_map_of_mem (f := f) m, by simp [p]⟩); · exact a
    obtain ⟨u, b, rfl⟩ := mem_map.1 (mem_of_mem_filter (mem_dups.1 a)); replace e := of_decide_eq_true e
    obtain ⟨x, -⟩ | ⟨R, k, x, -⟩ := cases t m <;> obtain ⟨y, -⟩ | ⟨R', k', y, -⟩ := cases u b <;> rw [x, y] at e
    · rwa [same m b e]
    · exact ((old R' k').2.1 (e ▸ (ok t m).2 :)).elim
    · exact ((old R k).2.1 (e.symm ▸ (ok u b).2 :)).elim
    · rwa [x, one_region h.apart (mem_append_right _ k) (mem_append_right _ k') (.head _) (mem_cons.2 (.inl e)), ← y]
  have alone t (m : t ∈ tables) (p : (f t).paged = none) (k : ∀ R ∈ w.1.regions, t.id ∉ R.ids) : ∀ R ∈ new ++ w.1.regions, t.id ∉ R.ids :=
    forall_mem_append.2 ⟨fun R a b => by
      obtain ⟨u, x, y⟩ := mem_map.1 b; obtain ⟨v, z⟩ := (mem u).1 (inside R a u x); simp [same v m y, p] at z, k⟩
  refine hp_bind (hp_lift <| hp_lift <| hp_lift <| hp_lift <| hp_lift <| hp_mono (next new _ _ (fine.more up) ⟨fun R m => ?_, ?_,
    forall_mem_append.2 ⟨fun R m u a => ⟨low R m u a, let k := (each R m).2.2.2.2.2; (k u (.tail _ a)).trans (k _ (.head _)).symm⟩, h.own⟩, h.copies, h.addressed, h.only⟩
    ⟨(no · · |>.elim), fun R m => ⟨(each R m).2.2.2.1, (each R m).2.2.2.2.2 _ (.head _), fun u a => sub.subset (inside R m u a), fun y a b => rooted y a
      (map_subset _ (inside R m) b)⟩, fun t m => ?_, fun t m => ?_, fun R m => (each R m).2.1⟩) fun _ _ _ q => hp_bind (hp_modifyGet (hp_pure q)))
  · obtain m | m := mem_append.1 ((perm_append_comm_assoc ..).subset m); swap; · exact (h.more up).each R m
    exact ⟨(each R m).2.2.1, le.lacks (each R m).2.2.2.1, forall_mem_cons.2 ⟨(each R m).2.2.2.2.1, forall_mem_map.2 fun u a => (low R m u a).trans_le (le.trans up)⟩⟩
  · refine ((perm_append_comm_assoc ..).flatMap_right _).nodup_iff.2 (flatMap_append ▸ nodup_append.2
      ⟨nodup_flatMap.2 ⟨fun R m => (each R m).2.2.1.apart, apart⟩, h.apart, ?_⟩)
    rintro i a _ b rfl; obtain ⟨R, m, a⟩ := mem_flatMap.1 a; obtain ⟨R', m', b⟩ := mem_flatMap.1 b; obtain ⟨-, x, y⟩ := h.each R' m'
    obtain rfl | z := mem_cons.1 a; · exact (y _ b).not_ge (each R m).2.2.2.1
    obtain ⟨u, d, rfl⟩ := mem_map.1 z; have lt := low R m u d; obtain ⟨p, q⟩ := (mem u).1 (inside R m u d)
    exact (mem_cons.1 b).elim (fun e => x (e ▸ lt)) fun b => (mem_append.1 m').elim (lt.not_ge <| h.copies R' · _ b) ((free u p q).2 R' · b)
  · obtain ⟨x, k⟩ | ⟨R, k, x, -, -, y⟩ := cases t m; swap
    · exact .inr ⟨R, mem_append_right _ k, mem_append_left _ (x ▸ kept t m (x ▸ (old R k).1.table.2.2.2.1)), y⟩
    by_cases p : (f t).paged = none; · exact .inl ⟨mem_append_left _ (x ▸ kept t m p), x ▸ p, alone t m p k⟩
    have a := (mem t).2 ⟨m, Option.isSome_iff_ne_none.2 p⟩
    obtain ⟨R, b, is, -⟩ := mate_of all.flip (mem_eraseDups.2 (mem_map_of_mem a))
    exact .inr ⟨R, mem_append_left _ b, mem_append_right _ (mem_map_of_mem b), t, is ▸ mem_filter.2 ⟨a, by simp⟩, rfl⟩
  obtain a | a := mem_append.1 m <;> clear m
  · obtain ⟨a, p⟩ := mem_filter.1 (mem_dups.1 a); obtain ⟨t, m, rfl⟩ := mem_map.1 a; replace p : (f t).paged = none := by simpa using p
    exact (cases t m).imp (fun ⟨x, k⟩ => ⟨x.symm ▸ m, p, x.symm ▸ alone t m p k⟩) fun ⟨R, k, x, y, z, _⟩ => ⟨R, mem_append_right _ k, x, .inr (x ▸ y), z⟩
  · obtain ⟨R, m, rfl⟩ := mem_map.1 a
    exact .inr ⟨R, mem_append_left _ m, rfl, .inl m, fun u a => ⟨u, sub.subset (inside R m u a), rfl⟩⟩
theorem wp_inRegions : wp (inRegions.V tables hashed) w fun out w' => ∃ new s, w' = All.withO ({ w.1 with regions := new ++ w.1.regions }, w.2) w.2.o s ∧
    Gains w.2.s s 0 ∧ w'.1.Housing base s.count ∧ Quartered w.1.regions new w.2.b w.2.s.count hashed tables out :=
  wp_wpg fun _ => on_inRegions h le fine ok (⟨rfl, [], _, rfl, .refl fine, h, ·⟩) fun _ _ _ a b d => hp_wp (wp_ghost ⟨rfl, _, _, rfl, a, b, d⟩)
end Readable.Direct
