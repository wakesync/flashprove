-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A program in form has the form that keys ask. -/
import Direct.ScopedLines
import KL.PathsTest
namespace Readable
open KL KL.Act List
/-- No step reads this array. -/
def Avoids (e : ℕ) : Ops → Prop
  | .reject => True
  | .check cs => ∀ c ∈ cs, e ∉ ids c.terms
  | .draw _ _ _ o | .send _ _ o | .commit _ _ _ o => Avoids e o
  | .query _ _ M _ _ _ o => e ≠ M ∧ Avoids e o
  | .define _ _ ts o => e ∉ ids ts ∧ Avoids e o
  | .ghost _ g o => e ∉ g.ids ∧ Avoids e o
  | .routine _ R o => e ∉ R.ids ∧ Avoids e o
variable {e : ℕ} {keep : Need}
theorem all_avoids (k : e ∉ keep.ids) : ∀ {cs : List Claim}, (∀ c ∈ cs, e ∉ ids c.terms) → e ∉ (keep.all (bodies cs)).ids
  | [], _ => k
  | _ :: _, h => fun m => ((add_ids ..).1 m).elim (by simpa [body] using h _ (.head _)) (all_avoids k fun c n => h c (.tail _ n))
theorem trim_define {id ps ts o} (a : e ∉ ids ts ∨ id ∉ (trim keep o).2.ids) (b : e ∉ (trim keep o).2.ids) : e ∉ (trim keep (.define id ps ts o)).2.ids := by
  simp only [trim]; split; swap; exact b
  simp_all [add_ids, body]
theorem trim_avoids (k : e ∉ keep.ids) : ∀ {o}, Avoids e o → e ∉ (trim keep o).2.ids
  | .reject, _ => by simp [trim]
  | .check _, h => all_avoids k h
  | .draw _ _ made o, h => by
    have := trim_avoids k (o := o) h; simp only [trim]; generalize filter _ made = l
    induction l <;> simp_all
  | .send _ _ o, h => by have := trim_avoids k (o := o) h; simp_all [trim]
  | .commit _ _ _ o, h => trim_avoids k (o := o) h
  | .query .., h => by have := trim_avoids k h.2; have := h.1.symm; simp_all [trim]
  | .define .., h => trim_define (.inl h.1) (trim_avoids k h.2)
  | .ghost .., h | .routine .., h => by have := trim_avoids k h.2; have := h.1; simp only [trim]; split <;> simp_all [add_ids]
variable {S : List ℕ} {O : List (ℕ × ℕ × ℕ)} {ts : List Toss} {n rows : ℕ} {cs : List Claim}
theorem later_opened (one : ∀ q ∈ O, q.1 = indexWord → q = (indexWord, n, rows)) : ∀ {l pre hot now} {clear : Bool}, Walk S O ts pre l → draws (pre ++ l) = ts.length →
    (indexWord :: indexColumns :: ((pre ++ l).flatMap (·.writes) ++ allMade ts)).Nodup → (∀ M t, (M, .spots n t) ∈ madeBy ts (draws pre) → (M, t) ∈ hot) → (pre.foldl Step.clears true = true → clear = true) →
    ∃ o, Public.later n rows (opsFrom cs ((l.flatMap (opened n rows)).filter (!·.hides)) (ts.drop (draws pre)) now) hot clear = some o ∧ o.narrow ∧ o.asks = (opsFrom [] l (ts.drop (draws pre)) now).asks ∧
      ∀ e ≠ indexColumns, e ∉ seenBy S ts (pre ++ l) → (∀ c ∈ cs, e ∉ ids c.terms) → Avoids e o
  | [], _, _, _, _, _, _, _, _, _ => ⟨_, rfl, rfl, rfl, fun _ _ _ => id⟩
  | x :: l, pre, hot, now, clear, w, d, k, s, c => by
    have ih hot clear now := later_opened one (hot := hot) (clear := clear) (now := now) w.2 (by simpa using d) (by simpa using k)
    have made {r q} (m : q ∈ madeBy ts r) : q.1 ∈ allMade ts := let ⟨t, a, b⟩ := mem_flatMap.1 m; let ⟨y, u, v⟩ := mem_map.1 b; mem_flatMap.2 ⟨t, mem_of_mem_take a, v ▸ mem_map_of_mem u⟩
    have off {i} (m : i ∈ indexColumns :: x.writes) {hot : List (ℕ × ℕ)} (s : ∀ M t, (M, .spots n t) ∈ madeBy ts (draws pre) → (M, t) ∈ hot) M t (u : (M, .spots n t) ∈ madeBy ts (draws pre)) : (M, t) ∈ hot.filter (·.1 ≠ i) :=
      mem_filter.2 ⟨s M t u, by have := made u; simp only [flatMap_append, flatMap_cons, nodup_cons, nodup_append, mem_append, mem_cons] at k m; grind⟩
    have ne {i} (m : i ∈ x.writes) : i ≠ indexWord ∧ i ≠ indexColumns := by simp only [flatMap_append, flatMap_cons, nodup_cons, mem_append, mem_cons] at k; grind
    have un {e is} (a : is ⊆ seenBy S ts pre) (b : e ∉ seenBy S ts (pre ++ x :: l)) : e ∉ is := fun m => b (seenBy_append (a m))
    simp only [draws_append, foldl_append, foldl_cons, foldl_nil, append_assoc, singleton_append] at ih d
    have w1 := w.1
    cases x with
    | send id shape =>
      obtain ⟨o, a, b⟩ := ih _ false now (off (.tail _ (.head _)) s) nofun
      exact ⟨.send id shape o, (if_neg (ne (.head _)).1).trans (congrArg _ a), b⟩
    | commit id m r rule =>
      obtain ⟨o, a, b, f, g⟩ := ih _ true now s fun _ => rfl
      exact ⟨.commit id m r o, (if_neg (ne (.head _)).1).trans (congrArg _ a), Bool.and_eq_true_iff.2 ⟨decide_eq_true w1.2.1, b⟩, congrArg (2 + ·) f, g⟩
    | define id vs body =>
      obtain ⟨o, a, b, f, g⟩ := ih _ clear now (off (.tail _ (.head _)) s) c
      exact ⟨.define id vs body o, (if_neg (ne (.head _)).1).trans ((if_neg (ne (.head _)).2).trans (congrArg _ a)), b, f, fun e u v y => ⟨un w1.1 v, g e u v y⟩⟩
    | ghost id g =>
      by_cases p : ∃ u sh, g = .such u sh []
      · obtain ⟨u, sh, rfl⟩ := p; exact ih _ clear now s c
      push Not at p
      rw [Step.Ok] at w1; swap; · exact p
      obtain ⟨o, a, b, f, y⟩ := ih _ clear now (off (.tail _ (.head _)) s) c
      simp only [Fact.told, Option.isSome_ite, decide_eq_true_eq] at w1
      erw [filter_cons_of_pos (by rw [Step.hides]; exacts [rfl, fun _ _ _ e => p _ _ (Step.ghost.inj e).2])]
      exact ⟨.ghost id g o, (if_neg (ne (.head _)).1).trans (congrArg _ a), b, f, fun e u v z => ⟨un w1.2.2 v, y e u v z⟩⟩
    | query id f M t i r =>
      obtain ⟨a1, how, a2, -, a3⟩ := w1
      have m {e} (v : e ∉ seenBy S ts (pre ++ .query id f M t i r :: l)) : e ≠ M := by simpa using un (e := e) (is := [M]) (cons_subset.2 ⟨mem_append_right _ (mem_map_of_mem (f := (·.1)) a2), nil_subset _⟩) v
      by_cases p : f = indexWord; swap
      · obtain ⟨o, a, b, g, y⟩ := ih _ true now (off (.tail _ (.head _)) s) fun _ => rfl
        rw [flatMap_cons, opened_other p]
        exact ⟨.query id f M t i r o, (if_neg (not_or.2 ⟨(ne (.head _)).1, p⟩)).trans (congrArg _ a), b, congrArg (_ + ·) g, fun e u v z => ⟨m v, y e u v z⟩⟩
      subst p; obtain ⟨rfl, a4, -⟩ := a3 rfl
      cases one _ ((mem_append.1 a1).resolve_right fun m => (nodup_cons.1 k).1 (by simp only [flatMap_append, mem_append, mem_cons]; exact .inr (.inl (.inl (oracle_writes m))))) rfl
      obtain ⟨o, a, b, g, y⟩ := ih _ true now (off (.tail _ (.head _)) (off (.head _) s)) fun _ => rfl
      refine ⟨.query indexColumns indexWord M t i r (.define id _ _ o), (if_neg (by decide)).trans ((if_pos rfl).trans ((if_pos ⟨c a4, rfl, s _ _ a2, rfl, by simp⟩).trans (congrArg _ ((if_neg (ne (.head _)).1).trans ((if_neg (ne (.head _)).2).trans (congrArg _ a)))))),
        b, congrArg (_ + ·) g, fun e u v z => ⟨m v, by simpa [ids, KL.one, leaf, Head.ids] using u, y e u v z⟩⟩
    | draw =>
      have lt : draws pre < ts.length := by rw [← d]; simp [draws, Step.isDraw]
      have nd : ((madeBy ts (draws pre + 1)).map (·.1)).Nodup := (allMade_eq ▸ (k.of_cons.of_cons.sublist (sublist_append_right ..))).sublist
        (.map _ (Sublist.flatMap (take_sublist_take_left lt) _))
      have iw : indexWord ∉ ts[draws pre].made.toList.map (·.1) := fun m => (nodup_cons.1 k).1 (.tail _ (mem_append_right _ (mem_flatMap.2 ⟨_, getElem_mem lt, m⟩)))
      rw [drop_eq_getElem_cons lt]
      erw [madeBy_succ lt] at ih nd
      generalize ts[draws pre] = T at *
      simp only [map_append, map_map, Function.comp_def, nodup_append] at nd
      obtain ⟨o, a, b, g, y⟩ := ih (Public.spots n T.made.toList ++ hot.filter (·.1 ∉ T.made.toList.map (·.1))) true (now + 1) (fun M t u => mem_append.2 ((mem_append.1 u).symm.imp (fun u => by
        obtain ⟨⟨_, j, _⟩, v, ⟨⟩⟩ := mem_map.1 u
        exact mem_filterMap.2 ⟨_, v, if_pos ⟨rfl, lookup_of_mem nd.2.1 v⟩⟩) fun u => mem_filter.2 ⟨s M t u, decide_eq_true fun v => nd.2.2 _ (mem_map_of_mem u) _ v rfl⟩)) fun _ => rfl
      exact ⟨.draw now _ _ o, (if_neg iw).trans (congrArg _ a), b, congrArg (_ + ·) g, y⟩
def Step.triple : Step → ℕ × List Var × List KL.Term | .define id vs ts => (id, vs, ts) | _ => (0, [], [])
/-- Definitions ahead of the answers. -/
theorem front_defines {h ans vs body rest tail} : ∀ {D pre shown}, D.all (· matches Step.define ..) → indexAns ∉ D.flatMap (·.writes) → Walk S [] [] pre (D ++ [.define indexAns vs body]) → seenBy S [] pre ⊆ shown →
    let L := D ++ .define indexAns vs body :: rest; let o := opsFrom cs (L.filter (!·.hides)) ts 0; let F := D.map (·.triple) ++ [(indexAns, vs, body)]
    Public.front o = F ∧ Public.opening (movesFrom h L ts ++ tail) shown = F ∧
    Public.keyed n rows ans o = (Public.keyed n rows ans (.define indexAns vs body (opsFrom cs (rest.filter (!·.hides)) ts 0))).map (D.foldr fun x => .define x.triple.1 x.triple.2.1 x.triple.2.2)
  | [], _, _, _, _, w, s => ⟨rfl, if_pos (Subset.trans w.1.1 s), (Option.map_id_apply).symm⟩
  | x :: D, pre, shown, a, b, w, s => by
    obtain ⟨u, a'⟩ := Bool.and_eq_true_iff.1 a; cases x <;> try cases u
    rename_i id _ _
    have ne : id ≠ indexAns := fun e => b (e ▸ .head _)
    obtain ⟨x, y, z⟩ := front_defines (h := h) (ans := ans) (rest := rest) (tail := tail) (shown := id :: shown) a' (fun m => b (.tail _ m)) w.2 fun i m => by
      have := @s i; simp [seenBy, madeBy, Step.shows, Step.writes, -mem_flatMap] at m this ⊢; rcases m with m | m | m; exacts [.inr (this (.inl m)), .inr (this (.inr m)), .inl m]
    exact ⟨congrArg _ ((if_neg ne).trans x), (if_pos (Subset.trans w.1.1 s)).trans (congrArg _ ((if_neg ne).trans y)), (if_neg ne).trans ((congrArg _ z).trans (Option.map_map ..))⟩
theorem reads_defines {vs body rest} : ∀ {D pre}, D.all (· matches Step.define ..) → Walk S [] [] pre (D ++ [.define indexRows vs body]) →
    Public.reads (D.map (·.triple) ++ (indexRows, vs, body) :: rest) ⊆ seenBy S [] pre
  | [], _, _, w => by simpa [Public.reads] using w.1.1
  | x :: D, pre, a, w => by
    obtain ⟨u, a'⟩ := Bool.and_eq_true_iff.1 a; cases x <;> try cases u
    refine append_subset.2 ⟨w.1.1, fun i m => ?_⟩
    split at m; cases m
    obtain ⟨m, k⟩ := mem_filter.1 m; have := reads_defines a' w.2 m
    simp [seenBy, madeBy, Step.shows, Step.writes, Step.triple] at k this ⊢; tauto
theorem walk_defines : ∀ {D pre}, D.all (· matches Step.define ..) → draws pre = 0 → Walk S [] [] pre D → ∀ x ∈ D, names x.triple.2.2 = [] ∧ ids x.triple.2.2 ⊆ seenBy S [] (pre ++ D)
  | [], _, _, _, _ => nofun
  | x :: D, pre, a, d, w => by
    obtain ⟨u, a'⟩ := Bool.and_eq_true_iff.1 a; cases x <;> try cases u
    exact forall_mem_cons.2 ⟨⟨eq_nil_iff_forall_not_mem.2 fun k m => by simpa [d] using w.1.2.1.1 k m, Subset.trans w.1.1 seenBy_append⟩, by simpa using walk_defines a' (by rw [draws_append, d]; rfl) w.2⟩
namespace Program
variable {B : Start} {P : Program}
def asks (P : Program) : ℕ := (opsFrom [] P.steps P.tosses 0).asks
set_option maxHeartbeats 1000000 in
/-- **The index's definitions, and the steps under a key.** -/
theorem Tidy.keyed (t : P.Tidy B) {cfg z x} (b : Begins cfg B P z) (near : P.near = some x) (deaf : ∀ e ∈ [indexWord, indexErrors], e ∉ B.shown ++ B.brought) (sub : cs ⊆ P.checks) : let o := opsFrom cs P.run P.tosses 0
    Public.front o = P.head.map (·.triple) ∧ (∀ h tail, Public.opening (P.moves h ++ tail) z.shown = P.head.map (·.triple)) ∧ Public.sizes (P.head.map (·.triple)) = some (x.2.n, x.2.len, x.1) ∧
    (∃ few ⊆ P.data, few.length ≤ 16 ∧ (∀ x ∈ few, ¬x.2.2 matches .first _ | .depth _) ∧ Public.reads (P.head.map (·.triple)) ⊆ P.drawn.map (·.1) ++ few.map (·.1)) ∧
    (∀ e ∈ [indexWord, indexErrors], e ∉ P.visible B ++ B.brought) ∧
    ∀ ans, ∃ o', Public.keyed x.2.n x.1 ans o = some o' ∧ o'.narrow ∧ o'.asks = P.asks ∧ ∀ keep : Need, (∀ e ∈ [indexWord, indexErrors], e ∉ keep.ids) → indexErrors ∉ (trim keep o').2.ids := by
  obtain ⟨⟨n, D⟩, e, rfl⟩ := Option.map_eq_some_iff.1 near
  obtain ⟨⟨n0, n1⟩, a, ⟨c, r, body, l⟩, few, u, v, y, w⟩ := t.index _ e
  obtain ⟨D, rfl⟩ : ∃ E, D = E ++ [.define indexRows [c, r] body] := ⟨_, (dropLast_append_getLast? _ l).symm⟩
  have f := @t.free; obtain ⟨h1, -, h3⟩ := t.head; have new := t.new.1; have lines := t.lines (t.off b); have one q m k := (t.one (t.off b) q m k).1
  have vis : ∀ i ∈ [indexWord, indexErrors], i ∉ P.visible B ++ B.brought := fun i m k => by
    have := deaf i m; have := f (i := i) (by simp at m ⊢; tauto)
    have s : P.steps.flatMap (·.shows) ⊆ P.steps.flatMap (·.writes) := fun j m => let ⟨x, a, b⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨x, a, by unfold Step.shows at b; split at b <;> first | exact b | cases b⟩
    have := @s i
    simp only [visible, seenBy, found, written, t.tossed.1, e, mem_append, flatMap_append, Option.toList, map_cons, map_nil, mem_cons, not_mem_nil] at *; grind
  simp only [Program.head, indexShape, indexSizes, written, definitions, e, Option.elim, getLast?_concat, dropLast_concat, allMade_eq, codeOf, forall_mem_cons, flatMap_append] at f h3 new lines one vis ⊢
  have fr h ans tail := front_defines (cs := cs) (ts := P.tosses) (n := n) (rows := r.top + 1) (h := h) (ans := ans) (rest := P.steps.flatMap (opened n (r.top + 1))) (tail := tail) (shown := z.shown) (pre := [])
    (D := D ++ [.define indexRows [c, r] body] ++ [word n (c.top + 1) (r.top + 1)]) (all_append.trans (Bool.and_eq_true_iff.2 ⟨a, rfl⟩)) (by have := f.2.2.2.2.2.1.1; simp [word, Step.writes] at this ⊢; tauto) (by simpa [answers] using h3)
    (by simpa [seenBy, madeBy] using And.intro (append_subset.1 b.shown.1).2 (b.shown.2 (by simp [e])))
  have wd := walk_defines a rfl w
  simp only [run, moves, lines, answers, append_assoc, cons_append, nil_append, map_append, map_cons, map_nil, Step.triple, word, Nat.add_sub_cancel] at fr ⊢
  refine ⟨(fr {} 0 []).1, fun h tail => (fr h 0 _).2.1, ?_, ⟨few, u, v, y, Subset.trans (reads_defines (all_append.symm.trans a |> Bool.and_eq_true_iff.1).1 w) (by simp [seenBy, madeBy])⟩, vis, fun ans => ?_⟩
  · have tr : ∀ {D : List Step}, D.all (· matches Step.define ..) → D.map (·.triple.1) = D.flatMap (·.writes) := fun {D} a => by
      induction D with
      | nil => rfl
      | cons x D ih => obtain ⟨u, a'⟩ := Bool.and_eq_true_iff.1 a; cases x <;> try cases u
                       exact congrArg _ (ih a')
    have d0 : dom ∉ D.flatMap (·.writes) := fun m => by have := t.new.2 dom (by simp [written, definitions, e, -mem_flatMap, m]); exact absurd this (by unfold Numbered; decide)
    simp only [Public.sizes, reverse_append, reverse_cons, reverse_nil, nil_append, cons_append, Public.encoding]
    rw [if_pos, Nat.sub_add_cancel n0]
    refine ⟨trivial, trivial, by simp, by simp, by simp, by omega, ?_, by simp, ?_⟩
    · simp only [map_append, map_map, Function.comp_def]; erw [tr (all_append.symm.trans a |> Bool.and_eq_true_iff.1).1]
      simp only [nodup_append, mem_append, not_or] at new f; simp [nodup_append, -mem_flatMap]; grind
    · simp only [forall_mem_append, forall_mem_map, forall_mem_cons] at wd ⊢
      exact ⟨fun x m => (wd.1 x m).1, wd.2.1.1, rfl, rfl, nofun⟩
  obtain ⟨o, o1, o2, o3, o4⟩ := later_opened (cs := cs) (pre := []) (hot := []) (clear := true) (now := 0) one t.walk t.tossed.1
    (by simp only [nodup_append, mem_append, not_or, nodup_cons, nil_append, mem_cons] at new f ⊢; grind) nofun fun _ => rfl
  have av i (m : i ∉ P.visible B ++ B.brought) (k) := o4 i k (fun k => m (mem_append_left _ k)) fun c g k => m ((t.checks c (sub g)).2.1 k)
  refine ⟨_, (fr {} ans []).2.2.trans (congrArg _ ((if_pos (by simp)).trans (congrArg _ o1))), ?_⟩
  have sp i : i ∉ ids (Public.spelled ans ⟨1, 0⟩ ⟨r.top, 1⟩) := by simp [mem_ids, Public.spelled]; rintro _ _ _ _ _ _ (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> nofun
  have er : ∀ x ∈ D ++ [.define indexRows [c, r] body], indexErrors ∉ ids x.triple.2.2 := fun x m k => by
    have := (wd x m).2 k; have g := f.2.1; have := @map_subset _ _ _ _ (·.1) u indexErrors
    simp only [seenBy, nil_append, (defines_draws a).2, base, madeBy, flatMap_append, mem_append] at *; simp [Step.writes, -mem_flatMap, -mem_map] at *; tauto
  rw [← singleton_append (l := [_]), ← append_assoc]; beta_reduce; rw [foldr_append]
  revert er; generalize D ++ _ = E; clear * - o2 o3 av vis sp; intro er
  induction E with
  | nil => exact ⟨o2, o3, fun keep k => trim_define (.inr (trim_define (.inl (sp _)) (trim_avoids k.1 (av _ vis.1 (by decide))))) (trim_define (.inl (sp _)) (trim_avoids k.2.1 (av _ vis.2.1 (by decide))))⟩
  | cons x E ih => have := ih fun y m => er y (.tail _ m); exact ⟨this.1, this.2.1, fun keep k => trim_define (.inl (er x (.head _))) (this.2.2 keep k)⟩
end Program
end Readable
