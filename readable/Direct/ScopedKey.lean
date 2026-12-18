-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a key in form gives its papers. -/
import Direct.ScopedFit
import Direct.Labels
import Direct.Sees
namespace Readable
open KL KL.Klv KL.Bridge List
variable {cfg : Config} {h : Hidden} {S : List ℕ} {O : List (ℕ × ℕ × ℕ)} {ts : List Toss}
theorem watches {Q : ℕ → Prop} : ∀ {l ts D r}, (∀ pre post, l = pre ++ .draw :: post → Q (r + draws pre) → 13 ∈ pre.flatMap (·.writes) ++ D) → copy ∈ D →
    (∀ j, ∀ t ∈ ts[j]?, (t.move (h.watch t)).plain ∧ ∀ z : State, copy ∈ z.ids → (Q (r + j) → 13 ∈ z.ids) → ∀ f ∈ h.watch t, (watchErr cfg z (t.runs.toList.map (·.1)) t.made.toList f).isSome) → Watches cfg h D l ts
  | [], _, _, _, _, _, _ | .draw :: _, [], _, _, _, _, _ => by simp [Watches]
  | .draw :: l, t :: ts, D, r, a, b, c => ⟨⟨(c 0 t rfl).1, fun z k => (c 0 t rfl).2 z (k b) fun q => k (a [] l rfl q)⟩, watches (Q := Q) (r := r + 1)
      (fun pre post e q => a (.draw :: pre) post (congrArg _ e) (by rwa [add_assoc, show 1 + _ = draws (.draw :: pre) from (draws_append (l := [.draw])).symm] at q)) b fun j t m => by rw [add_assoc, add_comm 1]; exact c (j + 1) t m⟩
  | .send .. :: l, ts, D, r, a, b, c | .commit .. :: l, ts, D, r, a, b, c | .query .. :: l, ts, D, r, a, b, c | .define .. :: l, ts, D, r, a, b, c | .ghost .. :: l, ts, D, r, a, b, c => by
    simp only [Watches]
    exact watches (Q := Q) (r := r) (fun pre post e q => by have := a (_ :: pre) post (congrArg _ e) q; simp only [flatMap_cons, mem_append] at *; tauto) (mem_append_right _ b) c
theorem Walk.bare : ∀ {l pre}, Walk S O ts pre l → ∀ id a s c, .ghost id (.such a s c) ∈ l → c = []
  | [], _, _ => nofun
  | _ :: _, _, w => by rintro _ _ _ c (_ | ⟨_, m⟩); exacts [by cases c; exacts [rfl, nomatch w.1], w.2.bare _ _ _ _ m]
theorem Walk.sees : ∀ {l pre a b}, Walk S O ts pre l → seenBy S ts pre ⊆ a → (l.any (·.opensIndex) → indexWord ∈ a) → let W := l.flatMap (·.writes) ++ allMade (ts.drop (draws pre))
    (indexColumns :: W).Nodup → (∀ i ∈ W, i ∉ a ∧ i ∉ b) → a.Disjoint b → Sees l (ts.drop (draws pre)) a b
  | [], _, _, _, _, _, _, _, _, _ => by simp [Sees]
  | x :: l, pre, a, b, w, s, o, n, f, d => by
    have go {id} (nd : x.isDraw = false) (wr : x.writes = [id]) : (id ∉ indexColumns :: a ∧ id ∉ b) ∧ (x.shows = [id] → Sees l (ts.drop (draws pre)) (id :: a) b) ∧
        (x.shows = [] → Sees l (ts.drop (draws pre)) a b ∧ Sees l (ts.drop (draws pre)) a (id :: b)) := by
      have k : draws (pre ++ [x]) = draws pre := by simp [draws, nd]
      have ih a b := @w.2.sees _ _ a b
      simp only [seenBy, k, flatMap_append, flatMap_cons, flatMap_nil, append_nil, wr, any_cons, cons_append, nil_append, nodup_cons, mem_cons, forall_eq_or_imp, subset_def, disjoint_left] at ih s o n f d ⊢
      generalize flatMap _ l ++ _ = W at *
      refine ⟨by grind, fun e => ih _ _ ?_ ?_ ?_ ?_ ?_, fun e => ⟨ih _ _ ?_ ?_ ?_ ?_ ?_, ih _ _ ?_ ?_ ?_ ?_ ?_⟩⟩ <;> clear ih <;> simp only [e, mem_append, mem_cons] at * <;> grind
    have no {is} (k : is ⊆ seenBy S ts pre) : is.any (· ∈ b) = false := any_eq_false.2 fun i m => by simpa using d (s (k m))
    have w1 := w.1
    cases x with
    | send => exact ⟨(go rfl rfl).1.2, (go rfl rfl).2.1 rfl⟩
    | commit => exact ((go rfl rfl).2.2 rfl).1
    | query =>
      obtain ⟨-, _, c, -⟩ := w1
      exact ⟨fun e => cons_subset.2 ⟨s (mem_append_right _ (mem_map_of_mem (f := (·.1)) c)), cons_subset.2 ⟨e ▸ o (by simp [Step.opensIndex, e]), nil_subset _⟩⟩, (go rfl rfl).1.2, (go rfl rfl).2.1 rfl⟩
    | define => simp only [Sees, no w1.1]; exact ⟨Subset.trans w1.1 s, (go rfl rfl).1.2, (go rfl rfl).2.1 rfl⟩
    | ghost id g =>
      by_cases p : ∃ u sh, g = .such u sh []
      · obtain ⟨u, sh, rfl⟩ := p; exact ⟨(go rfl rfl).1.1, ((go rfl rfl).2.2 rfl).2⟩
      push Not at p
      rw [Step.Ok] at w1; swap; · exact p
      have q a b c (e : Step.ghost id g = .ghost a (.such b c [])) := p _ _ (Step.ghost.inj e).2
      simp only [Sees]
      rw [Step.hides, no (by simp only [Fact.told, Option.isSome_ite, decide_eq_true_eq] at w1; exact w1.2.2)]
      exacts [⟨told_mono s w1, (go rfl rfl).1.2, (go rfl rfl).2.1 (by rw [Step.shows]; exacts [rfl, nofun, q])⟩, q]
    | draw =>
      by_cases lt : draws pre < ts.length; swap; · rw [drop_eq_nil_of_le (not_lt.1 lt)]; trivial
      have ih a b := @w.2.sees _ _ a b
      rw [drop_eq_getElem_cons lt] at *
      simp only [seenBy, show draws (pre ++ [.draw]) = draws pre + 1 by simp [draws, Step.isDraw], madeBy_succ lt, allMade, flatMap_append, flatMap_cons, flatMap_nil, Step.writes.eq_1, show Step.draw.shows = [] from rfl,
        map_append, map_map, Function.comp_def, any_cons, nodup_cons, nodup_append, mem_append, subset_def, disjoint_left, Sees, not_mem_nil] at ih s o n f d ⊢
      refine ⟨by grind, ih _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> clear ih <;> (try simp only [mem_append]) <;> grind
theorem sees_defines {l} : ∀ {D pre a}, D.all (· matches Step.define ..) → Walk S [] [] pre D → seenBy S [] pre ⊆ a → Sees l ts ((D.flatMap (·.writes)).reverse ++ a) [] → Sees (D ++ l) ts a []
  | [], _, _, _, _, _, k => k
  | x :: D, pre, a, d, w, s, k => by
    obtain ⟨u, d'⟩ := Bool.and_eq_true_iff.1 d; cases x <;> try cases u
    simp only [cons_append, Sees]
    refine (if_neg (by simp)).mpr ⟨Subset.trans w.1.1 s, nofun, sees_defines d' w.2 (fun i m => ?_) (by simpa [Step.writes.eq_5, -mem_flatMap] using k)⟩
    have := @s i; simp [seenBy, madeBy, Step.shows, Step.writes, -mem_flatMap] at m this ⊢; rcases m with m | m | m; exacts [.inr (this (.inl m)), .inr (this (.inr m)), .inl m]
theorem nodup_dups {α} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := match l with
  | [] => .nil
  | a :: l => by rw [eraseDups_cons]; exact nodup_cons.2 ⟨by simp, have := length_filter_le (fun b => !b == a) l; nodup_dups _⟩
termination_by l.length
decreasing_by simp; omega
theorem dups_le {α} [BEq α] [LawfulBEq α] {l m : List α} (k : l ⊆ m) : l.eraseDups.length ≤ m.length := (subperm_of_subset (nodup_dups _) fun _ a => k (mem_eraseDups.1 a)).length_le
namespace Program
variable {B : Start} {P : Program} (t : P.Tidy B)
include t
theorem Tidy.bare : P.Bare := ⟨fun x m q u => ((t.tossed.2 x m).2.2 q u).2.2.2, t.walk.bare⟩
theorem Tidy.base : P.base.Nodup ∧ ∀ i ∈ P.base, i ∈ P.drawn.map (·.1) ∧ Numbered i ∨ IsListed i := by
  have a i (m : i ∈ P.drawn.map (·.1)) := t.new.2 i (mem_append_left _ (mem_append_left _ m)); have b := forall_mem_map.2 t.listed.2
  exact ⟨nodup_append.2 ⟨t.new.1.of_append_left.of_append_left, t.listed.1, fun i m j k e => by have := a i m; have := b j k; unfold Numbered IsListed at *; omega⟩,
    fun i m => (mem_append.1 m).imp (fun m => ⟨m, a i m⟩) (b i)⟩
set_option maxHeartbeats 800000 in
theorem Tidy.sees {z r} (b : Begins cfg B P z) (none : P.Ruled r) : P.Sees z.shown := by
  obtain ⟨h1, h2, h3⟩ := t.head; obtain ⟨d, s⟩ := defines_draws h1; obtain ⟨f1, f2⟩ := t.fresh b
  have e : P.front = P.head := by unfold front Program.lines Program.head; cases P.index <;> rfl
  simp only [Sees, secret, none.2, e]
  refine ⟨disjoint_nil_right _, fun x m => (by have := all_eq_true.1 h1 x m; cases x <;> first | exact ⟨_, _, _, rfl, disjoint_nil_right _⟩ | cases this), ?_⟩
  have n := t.new; have f i (m : i ∈ reserved) := (t.free (i := i) (.tail _ (.tail _ (.tail _ m)))).1; have o i m := b.old i (b.clean.1 i m).1; have sh := b.shown
  have k : Readable.Sees P.steps P.tosses ((P.head.flatMap (·.writes)).reverse ++ z.shown) [] := by
    have op := (t.opens (t.off b)).2; unfold indexShape at op
    simp only [written, allMade_eq, flatMap_append, forall_mem_cons, nodup_append, mem_append] at n f
    refine t.walk.sees ?_ (fun k => ?_) ?_ ?_ (disjoint_nil_right _) <;> clear f1 f2 h1 h3 d s e <;> cases e : P.index <;>
      simp only [h2, e, seenBy, found, draws, countP_nil, madeBy, take_zero, drop_zero, flatMap_nil, map_nil, map_cons, Option.toList, Option.elim, subset_def, nodup_cons, nodup_append, mem_append, mem_reverse, mem_cons, not_mem_nil] at sh o op ⊢ <;> try grind
    obtain ⟨x, u, v⟩ := any_eq_true.1 k; obtain ⟨c, -⟩ | ⟨_, _, _, _, _, rfl⟩ := opened_cases x; · simp [c] at v
    refine absurd (.inl (.inr (.inr ?_))) f.2.2.2.1
    rw [← Opens.none op]; exact mem_flatMap.2 ⟨_, mem_flatMap.2 ⟨_, u, .head _⟩, .head _⟩
  cases i : P.index; · simpa [Program.head, i] using k
  exact sees_defines h1 h3 (by simpa [seenBy, madeBy] using And.intro (append_subset.1 sh.1).2 (sh.2 (by simp [i]))) k
omit t
theorem Tied.lines {z} (t : P.Tidy B) (off : ∀ q ∈ B.oracles, q.1 ≠ indexWord) (k : Tied P.steps P.tosses z) : Tied P.lines P.tosses z := by
  obtain ⟨pre, post, e, a, b⟩ := k; obtain ⟨x, -, -, y, -⟩ := opened_same (n := P.indexShape.1) (rows := P.indexShape.2) pre
  exact ⟨P.head ++ pre.flatMap _, post.flatMap _, by rw [t.lines off, e, flatMap_append, append_assoc], by rw [flatMap_append]; exact mem_append_right _ (y a),
    by rwa [draws_append, (defines_draws t.head.1).1, x, zero_add]⟩
end Program
/-- The toss of the copy's points may watch the copy. -/
theorem Tied.watches {l z rows C D} (k : Tied l ts z) (n : (allMade ts).Nodup) (own : cfg.own = []) (j : C.johnson) (c : copy ∈ D)
    (e : h.watch = fun t => if t.made.any (·.1 = z) then [.pinned 13 copy z rows C, .outside copy z rows C] else []) :
    Watches cfg h D l ts ∧ [.pinned 13 copy z rows C, .outside copy z rows C] ⊆ ts.flatMap h.watch ∧ 13 ∈ l.flatMap (·.writes) ∧ z ∈ allMade ts := by
  obtain ⟨p, q, rfl, a, b⟩ := k
  obtain ⟨T, u, v'⟩ := mem_flatMap.1 b; obtain ⟨⟨z, r, _⟩, v, ⟨⟩⟩ := mem_map.1 v'; dsimp only at *; replace u := mem_of_mem_take u
  have z0 : z ∈ allMade (ts.drop (draws p)) := mem_flatMap.2 ⟨T, u, mem_map_of_mem (f := (·.1)) v⟩
  have is (t : Toss) : t.made.any (·.1 = z) ↔ z ∈ t.made.toList.map (·.1) := by rw [← Array.any_toList]; simp only [any_eq_true, mem_map, decide_eq_true_eq]
  refine ⟨Readable.watches (Q := (draws p ≤ ·)) (r := 0) (fun pre post e k => mem_append_left _ ?_) c fun i t m => ?_, fun f m => mem_flatMap.2 ⟨T, mem_of_mem_drop u, by simp only [e]; rwa [if_pos ((is T).2 (mem_map_of_mem v))]⟩,
    by rw [flatMap_append]; exact mem_append_left _ a, mem_flatMap.2 ⟨T, mem_of_mem_drop u, mem_map_of_mem (f := (·.1)) v⟩⟩
  · rcases append_eq_append_iff.1 e with ⟨_, rfl, -⟩ | ⟨_ | _, rfl, x⟩
    · rw [flatMap_append]; exact mem_append_left _ a
    · simpa using a
    · cases x; simp [draws, Step.isDraw] at k
  simp only [e]; split; swap; · exact ⟨rfl, fun _ _ _ => nofun⟩
  obtain ⟨⟨_, s, how⟩, w, rfl⟩ := mem_map.1 ((is t).1 ‹_›)
  have tm := mem_of_getElem? m
  have mem {t : Toss} {x} (a : t ∈ ts) (b : x ∈ t.made.toList) : (x.1, x.2.2) ∈ madeBy ts ts.length := mem_flatMap.2 ⟨t, by rwa [take_length], mem_map_of_mem b⟩
  cases inj_on_of_nodup_map (allMade_eq ▸ n) (mem tm w) (mem (mem_of_mem_drop u) v) rfl
  have look := lookup_of_mem ((nodup_flatMap.1 n).1 t tm) w
  refine ⟨by simp [Toss.move, Move.plain, look], fun y a b => ?_⟩
  have := b (by
    by_contra lt; rw [← take_append_drop (draws p) ts, allMade, flatMap_append] at n
    exact (nodup_append.1 n).2.2 _ (mem_flatMap.2 ⟨t, mem_of_getElem? ((getElem?_take_of_lt (by omega)).trans m), mem_map_of_mem (f := (·.1)) w⟩) _ z0 rfl)
  simp [watchErr, look, State.clean, own, j, a, this, Made.two]
end Readable
