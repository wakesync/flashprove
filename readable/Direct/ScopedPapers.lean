-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The papers of a key in form pass all checks of form. -/
import Direct.ScopedKey
namespace Readable.Key
open KL KL.Klv KL.Bridge List Program
variable {K : Key} {N : Labels} {H : Hiding} {A : Asides}
/-- The codes of the indexes. -/
def Coded (K : Key) : Prop := ∀ P ∈ [K.weights.commit, K.safeguard.commit, K.batch], ∀ x ∈ P.near, x.2.johnson ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140
theorem Tidy.side (t : K.Tidy) (g) : (K.side g).Tidy := by cases g; exacts [t.weights, t.safeguard]
theorem Tidy.each (t : K.Tidy) (g l) : let C := K.side g; let P := C.program l
    P.Tidy C.start ∧ Tied P.steps P.tosses P.result.1 ∧ P.result.2 ∈ P.visible C.start ∧ P.drawn = [] ∧ P.Ruled (· = 0) := (t.side g).each _ (by cases l <;> simp [Committed.program])
theorem Tidy.owns (t : K.Tidy) : ∀ i ∈ K.batch.own.map (·.id), 2 ^ 24 + 16 ≤ i ∧ i < 2 ^ 24 + 2 ^ 21 := forall_mem_map.2 t.own.2
instance (i) : Decidable (Numbered i) := by unfold Numbered; infer_instance
theorem Coded.side (c : K.Coded) (g) : ∀ x ∈ (K.side g).commit.near, x.2.johnson ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140 := c _ (by cases g <;> simp [Key.side])
theorem once_ids (c : K.Coded) (g) : let P := (K.side g).commit; let z := ((K.thin N A).pair.side g).start false; let X := P.index.elim [] (fun _ => [indexZ, indexErrors, indexNought]) ++ P.data.map (·.1)
    z.ids = [0, 1, 2, 3, 4, 5, 6, 7] ++ X ∧ z.shown = [0, 2, 3] ++ X := by
  have n : ((K.thin N A).pair.side g).near false = (K.side g).commit.near := by
    have : (K.side g).commit.near.filter (·.2.exact) = (K.side g).commit.near := by
      cases e : (K.side g).commit.near; exacts [rfl, if_pos (of_decide_eq_true (c.side g _ e).1).1]
    cases g <;> exact this
  have d : (((K.thin N A).pair.side g).part false).data = (K.side g).commit.shapes ∧ (((K.thin N A).pair.side g).part false).own = [] := by cases g <;> exact ⟨rfl, rfl⟩
  simp only [Programs.start, State.ids, Programs.lent, Part.book, n, d, near, shapes]
  cases (K.side g).commit.index <;> simp [Function.comp_def]
theorem batch_ids : let S := (K.thin N A).pair; let X := K.batch.index.elim [] (fun _ => [indexZ, indexErrors, indexNought]) ++ K.batch.base
    S.batch.book.base = X ∧ S.begin.ids = [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ X ++ K.batch.own.map (·.id) ∧ S.begin.shown = [9, 10, 0, 2, 3] ++ X ∧ S.config.own = K.batch.brought := by
  have b : (K.thin N A).pair.batch.book.base = K.batch.index.elim [] (fun _ => [indexZ, indexErrors, indexNought]) ++ K.batch.base := by
    cases e : K.batch.index <;> simp [thin, papersBy, Papers.pair, Papers.programs, Part.book, near, e, shapes, base, Function.comp_def]
  have o : (K.thin N A).pair.batch.own.map (·.1) = K.batch.own.map (·.id) := map_map
  exact ⟨b, by rw [← b, ← o, append_assoc]; exact congrArg ([8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ ·) map_append, by rw [← b]; rfl, congrArg _ o⟩
variable (t : K.Tidy) (c : K.Coded)
include t
theorem Tidy.batch_begins : let S := (K.thin N A).pair; Begins S.config K.start K.batch S.begin ∧ S.begin.ids.Nodup := by
  obtain ⟨-, a, b, d⟩ := @batch_ids K N A; obtain ⟨n, r⟩ := t.batch.1.base; have o := t.owns; have o' := t.own.1
  refine ⟨⟨⟨rfl, rfl, rfl⟩, ?_, ?_, forall_mem_cons.2 ⟨⟨.head _, rfl⟩, forall_mem_singleton.2 ⟨.tail _ (.head _), rfl⟩⟩, ?_, d ▸ Subset.refl _⟩, ?_⟩ <;> cases e : K.batch.index <;>
    simp only [a, b, d, e, Option.elim, Option.toList, Option.isSome, map_cons, map_nil, start, brought, State.clean, subset_def, nodup_append, nodup_cons, nodup_nil, mem_append, mem_cons, not_mem_nil, Numbered, IsListed] at r ⊢ <;> generalize map _ K.batch.own = X at * <;> and_intros <;> grind (splits := 40)
include c
theorem Tidy.once_begins (g l) : let S := (K.thin N A).pair.side g; Begins (S.cfg false) (K.side g).start ((K.side g).program l) (S.start false) ∧ (S.start false).ids.Nodup := by
  obtain ⟨a, b⟩ := once_ids (N := N) (A := A) c g; obtain ⟨n, r⟩ := (t.each g false).1.listed; replace r := forall_mem_map.2 r; have d := (t.each g l).2.2.2.1; have k := (t.side g).link
  refine ⟨⟨by cases g <;> exact ⟨rfl, rfl, rfl⟩, ?_, ⟨fun i m => ⟨?_, nofun⟩, nofun⟩, by cases g <;> exact forall_mem_singleton.2 ⟨.head _, rfl⟩, ?_, nofun⟩, ?_⟩ <;> cases l <;> cases e : (K.side g).commit.index <;>
    simp only [a, b, d, e, k, base, Committed.program, Committed.start, if_true, if_false, Bool.false_eq_true, Option.elim, Option.toList, Option.isSome, map_cons, map_nil, subset_def, nodup_append, nodup_cons, nodup_nil, mem_append, mem_cons, not_mem_nil, Numbered, IsListed] at * <;>
    generalize map _ (K.side g).commit.data = X at * <;> and_intros <;> grind (splits := 40)
theorem Tidy.apart : (∀ g, (((K.slim N).pair.side g).start false).ids.Nodup) ∧ (K.slim N).pair.begin.ids.Nodup :=
  let A : Asides := ⟨fun _ => {}, {}, [], [], []⟩; ⟨fun g => by have := (t.once_begins (N := N) (A := A) c g false).2; cases g <;> exact this, (t.batch_begins (N := N) (A := A)).2⟩
/-- **One-time programs run.** -/
theorem Tidy.once (g l) (sized : (K.side g).Sized) (last : (H.once g l).last.map (·.1) <+ [14]) (rule : (A.once g).rule.ids ⊆ wts :: (K.side g).commit.data.map (·.1)) : let P := (K.side g).program l
    K.OnceScoped N H A g l ∧ ((if g then (K.ready N H).guard else (K.ready N H).model) l).1.ops = opsFrom P.checks P.run P.tosses 0 := by
  obtain ⟨a, b, d, -⟩ := t.each g l; have s := (t.once_begins (N := N) (A := A) c g l).1; have i := (once_ids (N := N) (A := A) c g).1
  have n := allMade_eq ▸ a.new.1.of_append_right
  have w {L} (k : Tied L _ _) := k.watches (cfg := ((K.thin N A).pair.side g).cfg false) (h := (K.side g).hidden l (H.once g l)) (D := (((K.thin N A).pair.side g).start false).ids) n rfl sized.2.1 (by simp [i]) rfl
  have z : ((K.side g).program l).result.1 ∈ visible (K.side g).start _ := mem_append_right _ (by rw [a.tossed.1, allMade_eq]; exact (w b).2.2.2)
  obtain ⟨x, y⟩ := a.scoped (named := (K.onceGoal N A g l).ids) (h := (K.side g).hidden l (H.once g l)) s last (w (Tied.lines a (a.off s) b)).1 (fun j m => by
    have := (w b).2.2.1; have := @rule j
    replace m : j ∈ [wts, 13, ((K.side g).program l).result.2, ((K.side g).program l).result.1] ∨ j ∈ (A.once g).rule.ids := by
      cases l <;> simp [onceGoal, Props.ids, Props.add, Programs.past, Programs.answered, answered, equal, ids, one, leaf, Term.neg, Head.ids, Committed.tie, -mem_flatMap] at m ⊢ <;> tauto
    simp only [i, mem_append, mem_cons] at *; grind) (w b).2.1 (cons_subset.2 ⟨d, cons_subset.2 ⟨z, nil_subset _⟩⟩)
  rw [filter_eq_self.2] at y; swap; · exact fun _ _ => decide_eq_true fun _ _ => nofun
  cases g <;> exact ⟨x, y⟩
omit c in
/-- **The batch runs.** -/
theorem Tidy.batched (none : ∀ x, H.batch.watch x = []) (last : H.batch.last.map (·.1) <+ [14]) (rule : A.batch.rule.ids ⊆ H.batch.last.map (·.1) ++ (K.thin N A).pair.begin.ids) :
    K.BatchScoped N H A ∧ (K.ready N H).batch.1.ops = opsFrom (K.batch.checks.filter (·.shared (K.slim N).pair.config)) K.batch.run K.batch.tosses 0 := by
  have i := (@batch_ids K N A).2.1
  refine t.batch.1.scoped (t.batch_begins (N := N) (A := A)).1 last (watches (Q := fun _ => False) (r := 0) nofun (by simp [i]) fun _ x _ => by rw [none]; exact ⟨rfl, fun _ _ _ => nofun⟩) (fun j m => ?_) nofun nofun
  have := @rule j
  replace m : j ∈ [1, 2, 3, 8, 9, 10] ∨ j ∈ A.batch.rule.ids := by
    simp [batchGoal, Props.ids, Props.add, Debt.ids, Word.ids, Programs.word, Pair.other, -mem_flatMap] at m ⊢; tauto
  simp only [i, mem_append, mem_cons] at *; grind
omit t c in
theorem guard_base : (K.slim N).guard.part.book.base = K.safeguard.commit.data.map (·.1) := map_map
omit t c in
theorem mem_lists {P : Program} {i} (m : i ∈ P.lists.map (·.1)) : ∃ x ∈ P.data, x.1 = i ∧ x.2.2 matches .first _ | .depth _ := by
  obtain ⟨_, k, rfl⟩ := mem_map.1 m; obtain ⟨⟨_, _, g⟩, u, v⟩ := mem_filterMap.1 k; cases g <;> cases v <;> exact ⟨_, u, rfl, rfl⟩
omit c in
theorem Tidy.lists {i} (m : i ∈ (K.slim N).lists.map (·.1)) : i = 2 ^ 40 ∨ IsListed i ∧ ∀ x ∈ K.batch.data, x.1 = i → x.2.2 matches .first _ | .depth _ := by
  simp only [slim, papersBy] at m; split at m; · exact .inl (mem_singleton.1 m)
  obtain ⟨x, u, rfl, v⟩ := mem_lists m; exact .inr ⟨t.batch.1.listed.2 x u, fun y w e => inj_on_of_nodup_map t.batch.1.listed.1 w u e ▸ v⟩
omit c in
theorem Tidy.unfed : Klv.unfed (K.slim N) ∧ ∀ q ∈ (K.slim N).lists, q.1 ∉ K.batch.drawn.map (·.1) := by
  have a i (m : i ∈ K.batch.drawn.map (·.1)) := t.batch.1.new.2 i (mem_append_left _ (mem_append_left _ m))
  refine ⟨decide_eq_true fun i m k => ?_, fun q m k => ?_⟩ <;> replace k := a _ k
  · have := forall_mem_map.2 (t.each true false).1.listed.2 i (guard_base ▸ m :); unfold Numbered IsListed at *; omega
  · have := (t.lists (mem_map_of_mem m)).imp_right And.left; unfold Numbered IsListed at *; omega
omit c in
/-- **The batch's index.** -/
theorem Tidy.fits (indexed : K.batch.index.isSome) (none : ∀ x, H.batch.watch x = []) (last : H.batch.last.map (·.1) <+ [14]) (few : K.batch.asks ≤ 2 ^ 47) (some : K.strings ≠ []) : let T := K.bare N H
    Final.Once.Proof.BatchFits (K.slim N) (K.ready N H) ∧ (∀ s, ((K.kept N H).sealed s).isSome) ∧ dom ∉ Public.reads (Public.front (K.ready N H).batch.1.ops) ∧
    (readsOf T).length ≤ 32 ∧ ∀ x ∈ T.index.words, Public.sizes (frontOf T) = .some (x.2.n, x.2.len, x.1) := by
  let A : Asides := ⟨fun _ => {}, {}, [], [], []⟩
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 indexed
  obtain ⟨x, n⟩ : ∃ x, K.batch.near = .some x := ⟨_, congrArg (Option.map _) e⟩
  have ops := (t.batched (N := N) (A := A) none last nofun).2; have b := (@batch_ids K N A).1; have o := t.owns
  simp only [e, Option.elim] at b
  obtain ⟨f1, f2, f3, ⟨F, g1, g2, g3, g4⟩, f5, f6⟩ := t.batch.1.keyed (t.batch_begins (N := N) (A := A)).1 n (by simp only [start, e, Option.toList, map_cons, map_nil, brought, mem_append, mem_cons, not_mem_nil]; clear * - o; grind (splits := 30)) (filter_subset_self (p := Claim.shared (K.slim N).pair.config) _)
  rw [← ops] at f1 f6
  have r i (m : i ∈ Public.reads (K.batch.head.map (·.triple))) : i ∉ dom :: ([givenAns, givenZ, guardAns, guardZ, indexZ, indexErrors] ++ (K.slim N).lists.map (·.1)) := fun k => by
    have u := mem_append.1 (g4 m); have v := t.batch.1.base.2 i (mem_append.2 (u.imp_right (map_subset _ g1 ·)))
    rcases (mem_append (s := dom :: _)).1 k with k | k; · clear * - v k; simp only [Numbered, IsListed, mem_cons, not_mem_nil] at v k; grind (splits := 30)
    rcases u with u | u'; · obtain ⟨_, j, rfl⟩ := mem_map.1 k; exact t.unfed.2 _ j u
    obtain ⟨y, u, rfl⟩ := mem_map.1 u'
    exact (t.lists k).elim (fun e => by have := (t.batch.1.listed.2 _ (g1 u)).1; omega) fun e => g3 y u (e.2 y (g1 u) rfl)
  have bs : (K.slim N).part.book.base = _ := b
  have fit : Final.Once.Proof.BatchFits (K.slim N) (K.ready N H) := by
    obtain ⟨o, a1, a2, a3, a4⟩ := f6 0
    refine (Option.any_eq_true ..).2 ⟨_, f1 ▸ f3, decide_eq_true ⟨rfl, fun i m k => r i (f1 ▸ m) (.tail _ k), by simp [bs], (Option.any_eq_true ..).2 ⟨o, a1, decide_eq_true ⟨a2, a3 ▸ few, a4 _ fun e m => ?_⟩⟩, .inl rfl⟩⟩
    exact all_avoids (by simp) fun d u v => f5 e m ((t.batch.1.checks d (mem_of_mem_filter u)).2.1 v)
  have fr : frontOf (K.bare N H) = K.batch.head.map (·.triple) := (if_pos ⟨(b ▸ .head _ : indexZ ∈ (K.thin N A).pair.batch.book.base), fun e => some (congrArg (·.labels) e)⟩).trans (f2 ..)
  refine ⟨fit, fun s => ?_, fun m => r _ (f1 ▸ m) (.head _), (dups_le (m := F.map (·.1)) fun i m => ?_).trans (by simpa using g2.trans (by decide)), fun y m => ?_⟩
  · have z : (K.slim N).part.data.lookup indexZ = .some [1] := by simp only [slim, papersBy, n]; rfl
    have k : (K.kept N H).batch.1.ops = (K.ready N H).batch.1.ops := if_pos (by rw [z]; rfl)
    obtain ⟨o, a, -⟩ := f6 (answersIn x.1 s); have fr := @t.batch.1.free; have v := t.batch.1.base.2 dom
    simp only [Kept.sealed, keyedAhead, show (K.kept N H).batch.2 = (K.kept N H).batch.1 from rfl, k, f1, f3, Option.bind_some, a, if_true]
    rw [if_pos]; rfl
    refine ⟨fit, fun m => ?_, fun m => (fr (by simp)).2 (mem_append_left _ m), z, lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun e => ?_, fun m => ?_⟩
    · rcases t.lists m with e | ⟨⟨e, -⟩, -⟩ <;> exact absurd e (by decide)
    · exact (mem_append.1 (bs ▸ show indexWord ∈ (K.slim N).part.book.base from mem_map.2 ⟨y, m, e.symm⟩ :)).elim (by decide) (fr (by simp)).2
    · rcases (mem_append.1 (bs ▸ m : dom ∈ _ ++ _)).imp_right v with e | ⟨-, e⟩ | ⟨e, -⟩ <;> exact absurd e (by decide)
  · obtain ⟨m, k⟩ := mem_filter.1 m
    exact (mem_append.1 (g4 (fr ▸ m))).resolve_left fun u => let ⟨y, u, e⟩ := mem_map.1 u; bne_iff_ne.1 (lookup_eq_none_iff.1 (of_decide_eq_true k) y u) e.symm
  · obtain ⟨f, m, k⟩ := mem_filterMap.1 m; replace m : f ∈ K.batch.near.elim [] keyFacts ++ [] := mem_of_mem_filter m
    rw [n] at m; rw [fr, f3]; rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ <;> cases k <;> rfl
/-- **The indexes of the one-time programs.** -/
theorem Tidy.fitsOnce (g) (sized : (K.side g).Sized) (last : (H.once g false).last.map (·.1) <+ [14]) (few : (K.side g).commit.asks ≤ 2 ^ 45) : let k := K.kept N H
    (k.half g).part.near.isSome → (k.half g).fit (bif g then k.guard else k.model) := by
  let A : Asides := ⟨fun _ => {}, {}, [], [], []⟩
  intro k; rw [Half.fit, show (k.half g).part.near = (K.side g).commit.near by cases g <;> rfl]
  cases n : (K.side g).commit.near; · nofun
  obtain ⟨q, e, -⟩ := Option.map_eq_some_iff.1 n
  obtain ⟨a, b, d, u, -⟩ := t.each g false; have ops := (t.once (N := N) (H := H) (A := A) c g false sized last nofun).2
  obtain ⟨f1, -, f3, ⟨F, g1, -, -, g4⟩, f5, f6⟩ := a.keyed (t.once_begins (N := N) (A := A) c g false).1 n (by simp [Committed.start, e]) (Subset.refl _)
  have ops' : (bif g then k.guard else k.model).1.ops = _ := Eq.trans (by cases g <;> exact if_pos ⟨(congrArg _ n :), rfl⟩) ops
  have bs : (k.half g).part.book.base = (K.side g).commit.data.map (·.1) := by cases g <;> exact map_map
  rw [u] at g4; rw [← ops'] at f1 f6; have l := forall_mem_map.2 a.listed.2
  refine fun _ => decide_eq_true ⟨f1 ▸ f3, by cases g <;> rfl, fun j m => ?_, ?_, ⟨(c.side g _ n).1, by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 n; rfl, (c.side g _ n).2⟩, ?_, .inl (by cases g <;> rfl)⟩
  · have := map_subset _ g1 (g4 (f1 ▸ m)); exact ⟨bs ▸ this, fun k => absurd (l j this).1 (by clear * - k; revert j; decide)⟩
  · rw [bs]; exact ⟨fun m => absurd (l _ m).1 (by decide), fun m => absurd (l _ m).1 (by decide)⟩
  · obtain ⟨o, a1, a2, a3, a4⟩ := f6 0
    refine (Option.any_eq_true ..).2 ⟨o, a1, decide_eq_true ⟨a2, a3 ▸ few, a4 _ fun j m k => f5 j m (mem_append_left _ ?_)⟩⟩
    replace k : j ∈ [(K.side g).commit.result.1, (K.side g).commit.result.2] := by have := ((Act.add_ids ..).1 k).resolve_right (by simp); cases g <;> exact this
    obtain ⟨p, _, -, -, b⟩ := b; obtain ⟨T, v, w⟩ := mem_flatMap.1 b
    rcases k with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; swap; exact d
    exact mem_append_right _ (mem_map.2 ⟨_, mem_flatMap.2 ⟨T, by rw [a.tossed.1, take_length]; exact mem_of_mem_drop (mem_of_mem_take v), w⟩, rfl⟩)
theorem Tidy.formedOnce (sized : ∀ g, (K.side g).Sized) (last : ∀ g, (H.once g false).last.map (·.1) <+ [14]) (few : ∀ g, (K.side g).commit.asks ≤ 2 ^ 45) (apart : (K.kept N H).apart) : (K.kept N H).formedOnce :=
  have k g := t.fitsOnce (N := N) c g (sized g) (last g) (few g); decide_eq_true ⟨⟨(t.unfed (N := N)).1, apart⟩, k false, k true⟩
/-- **No file fills what a key fills.** -/
theorem Tidy.blank (indexed : K.batch.index.isSome) (laws : ∀ L ∈ A.batch.laws, L.needs.avoids ∧ L.gives.avoids) (rule : A.batch.rule.avoids) (own : ∀ f ∈ A.granted, ¬Public.grants f ∧ ∀ i ∈ f.ids, i ∉ keyLeaves) :
    blank (K.thin N A) ∧ ∀ f ∈ K.batch.near.elim [] keyFacts, Public.grants f := by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 indexed
  obtain ⟨x, n⟩ : ∃ x, K.batch.near = .some x := ⟨_, congrArg (Option.map _) e⟩
  obtain ⟨j, s⟩ := c _ (by simp) x n; have ex := (of_decide_eq_true j).1
  have g : ∀ f ∈ K.batch.near.elim [] keyFacts, Public.grants f := by simp [n, keyFacts, Public.grants, ex, nilFact, zero, one, leaf]
  have w : (K.thin N A).index.words = [x, x] := by
    show filterMap _ (filter _ (_ ++ _)) = _; rw [filter_append, filter_eq_self.2 g, filter_eq_nil_iff.2 fun f m => (own f m).1, n]; rfl
  have fr i m := (t.batch.1.free (i := i) m).2; have o := t.owns
  refine ⟨decide_eq_true ⟨fun i m => ?_, decide_eq_true ⟨fun i m k => ?_, nofun, laws, forall_mem_singleton.2 rule, fun f m => (mem_append.1 m).imp (g f) (own f · |>.2)⟩, fun _ => ⟨by simp [w], rfl⟩, ?_⟩, g⟩
  · replace fr := fr i (by clear * - m; revert i; decide)
    refine ⟨lookup_eq_none_iff.2 fun y u => bne_iff_ne.2 fun e => fr (mem_append_right _ ?_), fun k => ?_, fun k => fr (mem_append_left _ k)⟩
    · obtain ⟨⟨_, _, x⟩, a, v⟩ := mem_filterMap.1 u; cases x <;> cases v <;> exact e ▸ mem_map_of_mem (f := (·.1)) a
    · rcases t.lists (N := N) k with e | ⟨⟨e, -⟩, -⟩ <;> exact absurd e (by clear * - m; revert i; decide)
  · rw [batch_ids.2.2.2] at m
    rcases mem_append.1 m with m | _ | ⟨_, m⟩
    exacts [fr i (by clear * - k; revert i; decide) (mem_append_left _ (append_nil _ ▸ m :)), by revert k; decide, absurd (o i m).1 (by clear * - k; revert i; decide)]
  · simp only [w, forall_mem_cons, not_mem_nil, false_imp_iff, implies_true, and_self, and_true, true_and]
    refine ⟨?_, j, ?_, s, by simp only [thin, papersBy, n]; rfl, rfl⟩ <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 n; swap; rfl
    unfold indexSizes; split <;> simp
theorem Tidy.sees (spans : K.weights.spare = 0 ∧ K.spans ≠ 0 ∧ (K.batch.lists = [] → K.spans = 1) ∧ (K.terms.prompted.isSome → K.batch.lists = [])) : K.Sees N := by
  let A : Asides := ⟨fun _ => {}, {}, [], [], []⟩
  have r {P : Program} {R} (k : P.Ruled R) : ∀ x ∈ P.rules, R x := fun x m => by obtain ⟨y, u, v⟩ := mem_filterMap.1 m; cases y <;> cases v; exact k.1 _ _ _ _ u
  obtain ⟨b, i, -⟩ := @batch_ids K N A; have s := t.batch_begins (N := N) (A := A)
  refine ⟨fun g l => ⟨?_, r (t.each g l).2.2.2.2⟩, ⟨(t.batch.1.sees s.1 t.batch.2 :), fun m => r t.batch.2 _ m rfl⟩, fun g => ⟨(t.each g false).2.2.2.1, map_eq_nil_iff.1 (eq_nil_iff_forall_not_mem.2 fun i m =>
    let ⟨x, u, _, v⟩ := mem_lists m; ((t.side g).data x u).1 v), (t.each g false).1.listed.1, fun x m => (of_decide_eq_true (c.side g x m).1).1⟩, fun i m => of_decide_eq_true (t.unfed (N := N)).1 i (guard_base ▸ m), ?_, spans⟩
  · have := (t.each g l).1.sees (t.once_begins (N := N) (A := A) c g l).1 (t.each g l).2.2.2.2; cases g <;> exact this
  · rw [show (K.slim N).part.book.base = _ from b]
    refine ⟨(i ▸ s.2).of_append_left.of_append_right, fun m => ?_⟩
    rcases (mem_append.1 m).imp_right (t.batch.1.base.2 _) with e | ⟨-, e⟩ | ⟨e, -⟩ <;> exact absurd e (by first | decide | cases K.batch.index <;> simp)
omit c in
theorem Tidy.undrawn : (K.papers N H A).onceDrawn = [] := by
  have k g l w n (made : List (ℕ × ℕ × Made)) watch (m : .draw w n made watch ∈ K.onceMoves N H A g l) : ∀ q ∈ made, ¬q.2.2 matches .matrix .. := by
    simp only [onceMoves, trusting, onceSteps, moves, pickMoves, mem_append, mem_map, mem_cons, reduceCtorEq, and_false, exists_false, or_false, not_mem_nil] at m
    obtain ⟨x, u, rfl⟩ := draw_mem m; exact (t.each g l).1.bare.1 x u
  have e : (K.papers N H A).common.made = [] := filter_eq_nil_iff.2 fun q m u => of_decide_eq_true (t.unfed (N := N)).1 _ (of_decide_eq_true u) (mem_map_of_mem m)
  rw [Papers.onceDrawn, drawnKinds, e, (flatMap_eq_nil_iff (β := ℕ) (l := _ :: _)).2]; rfl
  have a g l : ((K.onceMoves N H A g l).flatMap fun | .draw _ _ made _ => made.filterMap (fun | (_, _, .matrix kind ..) => some kind | _ => none) | _ => []) = [] :=
    flatMap_eq_nil_iff.2 fun x m => by
      cases x <;> try rfl
      exact filterMap_eq_nil_iff.2 fun ⟨_, _, how⟩ u => by have := k g l _ _ _ _ m _ u; cases how <;> first | rfl | exact absurd rfl this
  rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩); exacts [rfl, a .., a .., a .., a ..]
omit t c in
/-- RowsApart, from fits. -/
theorem Runs.defined (r : K.Runs N H A) (L F) : (K.files N H A L F).kernel.defined = Public.front (K.ready N H).batch.1.ops := by
  have := counted_open (rules := some [A.batch.rule]) ⟨rfl, rfl⟩ rfl r.form.2 (Subset.refl _) (by simp) r.sound.2
  obtain ⟨-, _, a, -⟩ := Swift.counted_ok (forall_mem_singleton.2 nofun) this
  unfold files; cases K.shared <;> exact congrArg _ a.ops.symm
end Readable.Key
