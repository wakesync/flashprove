-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps in form run in the kernel, and the verifier makes all of them but the picks. -/
import Direct.Tidy
import Direct.Papers
namespace Readable
open KL List
def allMade (ts : List Toss) : List ℕ := ts.flatMap (·.made.toList.map (·.1))
variable {cfg : Config} {S : List ℕ} {O : List (ℕ × ℕ × ℕ)} {ts : List Toss} {h : Hidden}
/-- The kernel's state behind the steps pre, with these numbers still to come. -/
structure At (cfg : Config) (S : List ℕ) (O : List (ℕ × ℕ × ℕ)) (ts : List Toss) (pre : List Step) (z : State) (todo : List ℕ) : Prop where
  now : z.now = draws pre
  shown : seenBy S ts pre ⊆ z.shown
  clean : z.clean cfg z.shown ∧ cfg.own ⊆ z.ids
  oracles : ∀ q ∈ O ++ pre.flatMap (·.oracle), q.1 ∈ z.oracles ∧ z.fixed.lookup q.1 = some [q.2.1 - 1, q.2.2 - 1]
  made : ∀ q ∈ madeBy ts (draws pre), q.2.facts q.1 ⊆ z.sure
  new : todo.Nodup ∧ ∀ i ∈ todo, i ∉ z.ids
  quiet : Quiet z
theorem lookup_ids {z : State} {i s} (h : z.fixed.lookup i = some s) : i ∈ z.ids := mem_map_of_mem (f := (·.1)) (mem_of_lookup h)
theorem At.fix {pre z id todo shape x} {s : Bool} (a : At cfg S O ts pre z (id :: todo)) (nd : x.isDraw = false) (sh : x.shows = if s then [id] else []) (o k u) (su : z.sure ⊆ u) (so : z.oracles ⊆ o)
    (ox : ∀ q ∈ x.oracle, q.1 = id ∧ id ∈ o ∧ shape = [q.2.1 - 1, q.2.2 - 1]) :
    At cfg S O ts (pre ++ [x]) { z with fixed := (id, shape) :: z.fixed, shown := if s then id :: z.shown else z.shown, oracles := o, known := k, sure := u } todo := by
  have d : draws (pre ++ [x]) = draws pre := by simp [draws, nd]
  have n := a.new.2 id (.head _); have nn := nodup_cons.1 a.new.1
  refine ⟨d ▸ a.now, fun i m => ?_, ⟨fun i m => ?_, subset_cons_of_subset _ a.clean.2⟩, fun q m => ?_, fun q m => Subset.trans (a.made q (d ▸ m)) su, ⟨nn.2, fun i m k => ?_⟩, a.quiet⟩
  · have := @a.shown i; simp only [seenBy, d, flatMap_append, flatMap_singleton, sh, mem_append] at m this; cases s <;> simp at m ⊢ <;> grind
  · have := a.clean.1 i; have := @a.clean.2 id; cases s <;> simp [State.ids] at * <;> grind
  · rw [flatMap_append, ← append_assoc, flatMap_singleton, mem_append] at m
    rcases m with m | m
    · have := a.oracles q m
      refine ⟨so this.1, (lookup_cons ..).trans ?_⟩
      rw [beq_false_of_ne fun e : q.1 = id => n (e ▸ lookup_ids this.2)]; exact this.2
    · obtain ⟨rfl, b, rfl⟩ := ox q m; exact ⟨b, lookup_cons_self⟩
  · rcases mem_cons.1 k with rfl | k; exacts [nn.1 m, a.new.2 i (.tail _ m) k]
/-- What tosses watch is in order where these numbers are fixed. -/
def Watches (cfg : Config) (h : Hidden) (D : List ℕ) : List Step → List Toss → Prop
  | [], _ | .draw :: _, [] => True
  | .draw :: l, t :: ts => ((t.move (h.watch t)).plain ∧ ∀ z : State, D ⊆ z.ids → ∀ f ∈ h.watch t, (watchErr cfg z (t.runs.toList.map (·.1)) t.made.toList f).isSome) ∧ Watches cfg h D l ts
  | x :: l, ts => Watches cfg h (x.writes ++ D) l ts
theorem walk_runs {rest} (ok : ∀ t ∈ ts, t.Ok) : ∀ {l pre z D}, Walk S O ts pre l → draws (pre ++ l) = ts.length → Watches cfg h D l (ts.drop (draws pre)) → D ⊆ z.ids →
    At cfg S O ts pre z (l.flatMap (·.writes) ++ allMade (ts.drop (draws pre)) ++ rest) → let ms := movesFrom h l (ts.drop (draws pre))
    ms.all (·.plain) ∧ ∃ y, run cfg ms z = some y ∧ At cfg S O ts (pre ++ l) y rest ∧ l.flatMap (·.writes) ++ z.ids ⊆ y.ids ∧ (ts.drop (draws pre)).flatMap h.watch ++ z.lucky ⊆ y.lucky ∧
      ∀ tail cs, opsOf cfg tail y = .check cs → opsOf cfg (ms ++ tail) z = opsFrom cs (l.filter (!·.hides)) (ts.drop (draws pre)) z.now
  | [], pre, z, _, _, d, _, _, a => by
    rw [append_nil] at d; rw [d, drop_length] at *
    exact ⟨rfl, z, rfl, by simpa [allMade] using a, Subset.refl _, Subset.refl _, fun _ _ => id⟩
  | x :: l, pre, z, D, w, d, t, sub, a => by
    have d' : draws (pre ++ [x] ++ l) = ts.length := by simpa using d
    have go {m y id} (nd : x.isDraw = false) (wr : x.writes = [id]) (s : step cfg z m = some y) (plain : m.plain) (e : movesFrom h (x :: l) = fun ts => m :: movesFrom h l ts) (ids : y.ids = id :: z.ids) (luck : y.lucky = z.lucky)
        (b : At cfg S O ts (pre ++ [x]) y (l.flatMap (·.writes) ++ allMade (ts.drop (draws pre)) ++ rest))
        (ops : ∀ cs ts, (m.ops z.now (· ⊆ z.shown)).getD _root_.id (opsFrom cs (l.filter (!·.hides)) ts z.now) = opsFrom cs ((x :: l).filter (!·.hides)) ts z.now) :
        let ms := movesFrom h (x :: l) (ts.drop (draws pre))
        ms.all (·.plain) ∧ ∃ y, run cfg ms z = some y ∧ At cfg S O ts (pre ++ x :: l) y rest ∧ (x :: l).flatMap (·.writes) ++ z.ids ⊆ y.ids ∧ (ts.drop (draws pre)).flatMap h.watch ++ z.lucky ⊆ y.lucky ∧
          ∀ tail cs, opsOf cfg tail y = .check cs → opsOf cfg (ms ++ tail) z = opsFrom cs ((x :: l).filter (!·.hides)) (ts.drop (draws pre)) z.now := by
      have k : draws (pre ++ [x]) = draws pre := by simp [draws, nd]
      obtain ⟨p, v, r, c, i, u, o⟩ := walk_runs ok (D := x.writes ++ D) w.2 d' (by rw [k]; cases x <;> first | exact t | cases nd) (by rw [wr, ids]; exact cons_subset_cons _ sub) (k ▸ b)
      simp only [k, e] at p r u o ⊢
      refine ⟨Bool.and_eq_true_iff.2 ⟨plain, p⟩, v, Option.bind_eq_some_iff.2 ⟨_, s, r⟩, by simpa using c, fun j n => i ?_, luck ▸ u, fun tail cs n => ?_⟩
      · simp only [flatMap_cons, wr, ids, mem_append, mem_cons] at n ⊢; simp at n; grind
      · rw [cons_append, opsOf, s]; dsimp only; rw [o _ _ n, b.now, k, ← a.now, ops]
    have clean {is} (k : is ⊆ seenBy S ts pre) : z.clean cfg is := fun i m => a.clean.1 i (a.shown (k m))
    have w1 := w.1
    cases x with
    | send id shape => exact go (m := .send id shape) rfl rfl (if_neg (a.new.2 _ (.head _))) rfl rfl rfl rfl (a.fix (s := true) rfl rfl _ _ _ (Subset.refl _) (Subset.refl _) nofun) fun _ _ => rfl
    | commit id n rows rule =>
      exact go (m := .commit id n rows) rfl rfl ((if_pos (show _ ∧ _ from w1)).trans (congrArg _ (if_neg (a.new.2 _ (.head _))))) rfl rfl rfl rfl
        (a.fix (s := false) rfl rfl _ _ _ (Subset.refl _) (subset_cons_self ..) (forall_mem_singleton.2 ⟨rfl, .head _, rfl⟩)) fun _ _ => rfl
    | query id o M s i r =>
      obtain ⟨b, how, c, e, -⟩ := w1
      exact go (m := .query id o M ⟨s, 0⟩ ⟨i, 1⟩ ⟨r, 2⟩) rfl rfl ((if_pos ⟨(a.oracles _ b).1, (a.oracles _ b).2, a.shown (mem_append_right _ (mem_map_of_mem (f := (·.1)) c)), a.made _ c e, by simp⟩).trans (congrArg _ (if_neg (a.new.2 _ (.head _))))) rfl rfl rfl rfl
        (a.fix (s := true) rfl rfl _ _ _ (Subset.refl _) (Subset.refl _) nofun) fun _ _ => rfl
    | define id vs body =>
      have k : decide (ids body ⊆ z.shown) = true := decide_eq_true (Subset.trans w1.1 a.shown)
      exact go (m := .define id vs body) rfl rfl ((if_pos ⟨clean w1.1, a.now ▸ w1.2.1, w1.2.2⟩).trans (congrArg _ (if_neg (a.new.2 _ (.head _))))) rfl rfl rfl rfl
        (a.fix rfl (if_pos k).symm _ _ _ (Subset.refl _) (Subset.refl _) nofun) fun _ _ => by simp only [Move.ops, k]; rfl
    | ghost id g =>
      by_cases p : ∃ u sh, g = .such u sh []
      · obtain ⟨u, sh, rfl⟩ := p
        exact go (m := .ghost (.shaped id sh)) rfl rfl (congrArg (Option.map _) (if_neg (a.new.2 _ (.head _)))) rfl rfl rfl rfl
          (a.fix (s := false) rfl rfl _ _ _ (subset_cons_self ..) (Subset.refl _) nofun) fun _ _ => rfl
      push Not at p
      rw [Step.Ok] at w1; swap; · exact p
      have k := told_mono a.shown w1
      have k' : (Fact.is id g).told (· ⊆ z.shown) = some (id, g) := if_pos (by simpa [Fact.told] using k)
      refine go (m := .ghost (.is id g)) rfl rfl ((if_pos (clean (by simp only [Fact.told, Option.isSome_ite, decide_eq_true_eq] at w1; exact w1.2.2))).trans (congrArg _ (if_neg (a.new.2 _ (.head _))))) rfl
        (funext fun _ => by rw [movesFrom]; exact p) rfl rfl (a.fix rfl ?_ _ _ _ (subset_cons_self ..) (Subset.refl _) nofun) fun _ _ => ?_
      · rw [if_pos k, Step.shows]; exacts [rfl, nofun, fun _ _ _ e => p _ _ (Step.ghost.inj e).2]
      · rw [filter_cons_of_pos (by rw [Step.hides]; exacts [rfl, fun _ _ _ e => p _ _ (Step.ghost.inj e).2])]; simp only [Move.ops, k']; rfl
    | draw =>
      have k : draws (pre ++ [.draw]) = draws pre + 1 := by simp [draws, Step.isDraw]
      have lt : draws pre < ts.length := by rw [← d]; simp [draws, Step.isDraw]
      rw [drop_eq_getElem_cons lt] at *
      have mb : madeBy ts (draws pre + 1) = madeBy ts (draws pre) ++ ts[draws pre].made.toList.map fun q => (q.1, q.2.2) := by rw [madeBy, take_add_one, getElem?_eq_getElem lt, flatMap_append]; simp [madeBy]
      obtain ⟨o1, o2, o3⟩ := ok _ (getElem_mem lt)
      generalize ts[draws pre] = T at *
      obtain ⟨n1, n2⟩ := a.new
      simp only [allMade, flatMap_cons, Step.writes, nil_append] at n1 n2
      have fresh q (m : q ∈ T.made.toList) : q.1 ∉ z.ids := n2 _ (by simp only [mem_append]; exact .inl (.inr (.inl (mem_map_of_mem m))))
      clear go
      have s : step cfg z (T.move (h.watch T)) = some _ := (if_pos ⟨by omega, by split at o2 <;> omega, n1.sublist (((sublist_append_left ..).trans (sublist_append_right ..)).trans (sublist_append_left ..)), fun q m => ⟨fresh q m, (o3 q m).2.1⟩,
        forall_mem_cons.2 ⟨rfl, t.1.2 z sub⟩, by simp [a.quiet.1, a.quiet.2]⟩ : step cfg z (T.move (h.watch T)) = some _)
      obtain ⟨p, v, r, c, i, u, o⟩ := walk_runs (rest := rest) ok (D := D) (z := Option.get _ (Option.isSome_iff_exists.2 ⟨_, s⟩)) w.2 d' (k ▸ t.2) (by simp only [s, Option.get_some, State.ids, map_append]; exact subset_append_of_subset_right _ sub) (by
        simp only [s, Option.get_some, k]
        refine ⟨by rw [k, ← a.now], fun i m => ?_, ⟨fun i m => ?_, by simp only [State.ids, map_append]; exact subset_append_of_subset_right _ a.clean.2⟩, fun q m => ?_, fun q m => ?_, ⟨?_, fun i m e => ?_⟩, a.quiet⟩
        · have := @a.shown i; simp only [seenBy, k, mb, flatMap_append, flatMap_singleton, Step.shows, Step.writes, mem_append, map_append, map_map, Function.comp_def] at m this ⊢; simp only [not_mem_nil] at m; tauto
        · simp only [State.ids, map_append, map_map, Function.comp_def, mem_append] at m ⊢
          exact m.elim (fun m => ⟨.inl m, let ⟨q, b, c⟩ := mem_map.1 m; fun e => fresh q b (c ▸ a.clean.2 e)⟩) fun m => (a.clean.1 i m).imp_left .inr
        · have := a.oracles q (by simpa [Step.oracle] using m)
          refine ⟨this.1, ?_⟩
          rw [lookup_append, lookup_eq_none_iff.2, Option.none_or, this.2]
          exact forall_mem_map.2 fun x b => bne_iff_ne.2 fun e : q.1 = x.1 => fresh x b (e ▸ lookup_ids this.2)
        · rw [k, mb] at m
          rcases mem_append.1 m with m | m; · exact subset_append_of_subset_right _ (a.made q m)
          obtain ⟨x, b, rfl⟩ := mem_map.1 m
          exact fun f c => mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨x, b, c⟩))
        · exact n1.sublist (((Sublist.refl _).append (sublist_append_right ..)).append (.refl _))
        · simp only [State.ids, map_append, map_map, Function.comp_def, mem_append, allMade, nodup_append] at e m n1
          refine e.elim (fun e => ?_) (n2 i (by simp only [mem_append]; tauto))
          rcases m with (m | m) | m; exacts [n1.1.2.2 _ m _ (.inl e) rfl, n1.1.2.1.2.2 _ e _ m rfl, n1.2.2 _ (.inr (.inl e)) _ m rfl])
      simp only [s, Option.get_some, k] at r i u o p
      refine ⟨Bool.and_eq_true_iff.2 ⟨t.1.1, p⟩, v, Option.bind_eq_some_iff.2 ⟨_, s, r⟩, by simpa using c, fun j n => i ?_, fun j n => u ?_, fun tail cs n => ?_⟩
      · simp only [State.ids, map_append, mem_append] at n ⊢; exact n.imp_right .inr
      · simp only [flatMap_cons, mem_append, mem_cons] at n ⊢; tauto
      · rw [movesFrom, cons_append, opsOf, s]; dsimp only; rw [o _ _ n]; rfl
theorem draw_mem {w n made watch} : ∀ {l ts}, .draw w n made watch ∈ movesFrom h l ts → ∃ x ∈ ts, made = x.made.toList := by
  intro l ts m; fun_induction movesFrom h l ts <;> rcases m with _ | ⟨_, m⟩ <;> rename_i ih <;> first | exact ⟨_, .head _, rfl⟩ | exact ih m | exact (ih m).imp fun _ => .imp_left (.tail _)
end Readable
