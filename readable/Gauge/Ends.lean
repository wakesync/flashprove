-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The index, the delegation point, the end of a run and the tests. -/
import Gauge.Steps
import Gauge.Computed
import Protocol.Hiding.Batch
namespace Readable.Gauge
open KL
theorem calm_of {α} {m : P α} (h : ∀ s, ∃ a t, m s = .ok a t) : Calm m := fun s _ _ e => let ⟨_, _, u⟩ := h s; nomatch u.symm.trans e
macro "calmly" : tactic => `(tactic| repeat first | exact .require (by decide) | refine .bind ?_ fun _ => ?_ | exact calm_of fun _ => ⟨_, _, rfl⟩)
theorem dependent_none {l : List Step} {d : DegreeOf} (h : ∀ id vs body, .define id vs body ∈ l → ∀ i ∈ ids body, i ∉ d) : (dependent l d).2 = d := by
  induction l with
  | nil => rfl
  | cons x l ih => have := ih fun _ _ _ m => h _ _ _ (.tail _ m); cases x <;> first | exact this | rwa [dependent, if_pos (h _ _ _ (.head _))]
theorem ids_reid (r : ℕ → ℕ) (ts : List KL.Term) : ids (ts.map (.reid r)) = (ids ts).map r := by
  have this (h : Head) : (h.reid r).ids = h.ids.map r := by cases h <;> rfl
  simp [ids, Term.reid, List.flatMap_map, List.map_flatMap, this]
theorem ids_renamed (f ts) : ids (renamed f ts) = ids ts := by
  simp only [ids, renamed, List.flatMap_map]; congr; funext t; congr; funext ⟨h, _⟩; cases h <;> rfl
/-- No step reads an array of a higher grade. -/
def Closed (g : ℕ → ℕ) : Step → Prop
  | .define id _ body => ∀ i ∈ ids body, g i ≤ g id | .ghost id x => g id ≤ 1 ∧ ∀ i ∈ x.ids, g i ≤ g id | .send id _ | .query id .. => g id = 1 | _ => True
theorem reached_le {g n i roots} {l : List Step} (h : ∀ x ∈ l, Closed g x) (r : ∀ i ∈ roots, g i ≤ n) (m : i ∈ (reachable l.toArray {} roots []).1) : g i ≤ n := by
  simp only [reachable, List.foldr_toArray', List.size_toArray] at m
  induction l generalizing i with
  | nil => exact r i (by simpa using m)
  | cons x l ih =>
    have c := h x (.head _); replace ih := @ih; simp only [List.foldr_cons] at m; generalize List.foldr _ _ l = R at m ih
    replace ih i := ih (i := i) fun x m => h x (.tail _ m)
    cases x <;> try exact ih i m
    all_goals
      dsimp only at m; split at m; swap; · exact ih i m
      refine (Std.HashSet.mem_insertMany_list.1 m).elim (ih i) fun u => .trans ?_ (ih _ ‹_ ∧ _›.1)
      first | exact c i (by simpa using u) | exact c.2 i (by simpa using u)
theorem pieces_read {p : ℕ → Prop} {drawn} (d : ∀ r, ∀ x ∈ drawn r, ∀ h ∈ x.2.2, ∀ j ∈ h.ids, p j) : ∀ {l : List Step} {i r fed}, (∀ id shape, .send id shape ∈ l → p id) →
    (∀ q ∈ fed, p q.2.id) → ∀ x ∈ pieces drawn l i r fed, ∀ h ∈ x.2.2, ∀ j ∈ h.ids, p j
  | [], _, _, _, _, _ => fun _ m => nomatch m
  | x :: l, _, _, _, a, b => by
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 fun q m => ?_⟩,
      pieces_read d (fun _ _ m => a _ _ (.tail _ m)) fun q m => b q ((List.dropWhile_sublist _).subset m)⟩
    · cases x <;> simp [Head.ids]; exacts [fun _ _ _ m => d _ _ m, fun _ => a _ _ (.head _)]
    · simpa [Head.ids] using b q ((List.takeWhile_sublist _).subset m)
theorem ids_inputTerms {xs j i} (m : i ∈ ids (inputTerms xs j)) : ∃ x ∈ xs, ∃ h ∈ x.2.2, i ∈ h.ids := by
  obtain ⟨t, a, f, b, c⟩ := mem_ids.1 m
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem a
  simp only [inputTerms, List.getElem_zipWith, List.mem_cons, List.mem_map, Option.mem_toList] at b
  obtain rfl | ⟨h, u, rfl⟩ := b; exacts [(nomatch c), ⟨_, List.getElem_mem _, h, u, c⟩]
variable [Setting] {ω : World} {s : Transcript} {e : State}
@[denG] theorem den_drawn {A : Matrix} {name kind shape bound} : den ω (A.drawn name kind shape bound) (pure ⟨shape, 0⟩) := acts (quiet := by calmly) fun ω _ _ _ _ _ _ _ m u v => by
  cases u; ranG [Matrix.drawn] at v; obtain ⟨-, -, rfl, rfl⟩ := v
  exact ⟨_, m.le_next, ⟨rfl, fun _ => has_computed⟩, { m.computed zero_le_one with }⟩
instance : Plain KL.Run.MatKind := {}
def V.sealIndex (n : ℕ) (a : ArrV) : V (WordV × LeafV) := pure (⟨n, a.shape[1]!⟩, ⟨[2, a.shape[1]!], 0⟩)
theorem Means.cleared (m : Means ω s e) (h : ∀ id vs body, .define id vs body ∈ s.steps → ∀ i ∈ ids body, 2 ^ 25 ≤ i) : Means ω { s with steps := #[], defined := {} } e :=
  { m with steps := by simp, defined := by simp, tight := ⟨fun i a b => by
      have := m.tight.1 i a b
      rwa [rests, dependent_none fun _ _ _ u j v => by have := h _ _ _ (Array.mem_toList_iff.1 u) j v; simp [wordsNumber]; omega] at this, by simp⟩ }
omit [Setting] in
theorem sealed {n kinds a x t} (v : sealIndex n kinds a s = .ok x t) : (∀ id vs body, .define id vs body ∈ s.steps → ∀ i ∈ ids body, 2 ^ 25 ≤ i) ∧
    x = (⟨indexWord, n, a.shape[1]!, true⟩, ⟨indexAns, [2, a.shape[1]!]⟩) ∧ ∃ steps, t = { s with steps := #[], defined := {}, indexSteps := steps, kinds, positions := n } := by
  obtain ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩, a⟩ := a <;> try (cases v; done)
  obtain ⟨_, _, ⟨⟩, w⟩ := ok_bind.1 v; obtain ⟨_, _, r, ⟨⟩⟩ := ok_bind.1 w; obtain ⟨c, -, rfl⟩ := ok_require.1 r
  exact ⟨fun _ _ _ u => by simpa using Array.all_eq_true'.1 (of_decide_eq_true c).2.2.2.2.2.2.2.2 _ (Array.mem_push_of_mem _ u), rfl, _, rfl⟩
@[denG] theorem den_sealIndex {n kinds a b} (h : den ω a b) : den ω (sealIndex n kinds a) (V.sealIndex n b) := acts (fun ω _ _ _ _ _ _ _ m u v => by
  cases u; obtain ⟨c, rfl, _, rfl⟩ := sealed v; exact ⟨ω, le_rfl, h.1 ▸ ⟨⟨rfl, rfl⟩, den_start⟩, { m.cleared c with }⟩)
  (.bind (by calmly) fun _ => by dsimp only; split; exacts [by calmly, by rintro _ _ _ ⟨⟩; decide])
theorem den_index {n length width all v} (h : den ω (layIndex length width all) v) : den ω (defineIndex n length width all) (v >>= V.sealIndex n) := by
  intro ω' le s e b e' m run
  have key := den_bind (M := P) h (fun _ _ _ _ => den_sealIndex (n := n) (kinds := all.flatMap (·.2.kinds))) _ le { s with steps := #[], defined := {} } e b e'
  have last {a s t} (u : (layIndex length width all >>= sealIndex n (all.flatMap (·.2.kinds))) s = .ok a t) : t.steps = #[] := by
    obtain ⟨_, _, -, u⟩ := ok_bind.1 u; obtain ⟨-, -, _, rfl⟩ := sealed u; rfl
  unfold defineIndex; generalize layIndex length width all >>= _ = x at key last
  simp only [bind, EStateM.bind, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, require]
  split_ifs with c; swap; · show _ ∉ _; decide
  have none := Array.isEmpty_iff.1 (of_decide_eq_true c).2.1
  replace key := key (m.cleared (by simp [none])) run
  simp only [pure, EStateM.pure]
  cases u : x _ <;> rw [u] at key; swap; · exact key
  obtain ⟨ω₂, l, d, k⟩ := key
  exact ⟨ω₂, l, d, (none.trans (last u).symm) ▸ { k with defined _ _ _ _ a _ b := m.defined _ _ _ _ a _ (l.trans b) }⟩
theorem dependent_le {l : List Step} {d : DegreeOf} (h : ∀ x ∈ l, ω.Fits x) (g : ∀ i, d.getD i 0 ≤ ω.grade i - 1) : ∀ i, (dependent l d).2.getD i 0 ≤ ω.grade i - 1 := by
  induction l generalizing d with
  | nil => exact g
  | cons x l ih =>
    replace ih := @ih; replace ih d := ih (d := d) fun x m => h x (.tail _ m)
    cases x <;> try exact ih _ g
    rw [dependent]; split; · exact ih _ g
    refine ih _ fun i => ?_
    rw [Std.HashMap.getD_insert]; split; swap; · exact g i
    cases eq_of_beq ‹_›
    refine List.max_le_of_forall_le _ _ (List.forall_mem_map.2 fun t a => .trans (List.sum_le_sum fun ⟨f, is⟩ _ => ?_) ((h _ (.head _)).2 t a).2)
    cases f <;> cases is <;> first | exact g _ | exact Nat.mul_le_mul_right _ (g _) | rfl
/-- What stands for an array rests on no words. -/
def Copied (ω ω' : World) (d : DegreeOf) (copy : Std.HashMap ℕ ℕ) : Prop := ∀ i n, ω.Reads n i → (2 ≤ ω.grade i → i ∈ d) → ω'.Reads 1 (copy.getD i i)
theorem again {l : List Step} (fits : ∀ x ∈ l, ω.Fits x) {d copy ω' s} (m : Means ω' s e) (c : Copied ω ω' d copy)
    (tight : ∀ pre id vs body post, l = pre ++ .define id vs body :: post → ∀ i ∈ ids body, 2 ≤ ω.grade i → i ∈ (dependent pre d).2) :
    ∃ copy' s' ω'', defineAgain (dependent l d).1 copy s = .ok copy' s' ∧ ω' ≤ ω'' ∧ Means ω'' s' e ∧ Copied ω ω'' (dependent l d).2 copy' := by
  induction l generalizing d copy ω' s with
  | nil => exact ⟨_, _, _, rfl, le_rfl, m, c⟩
  | cons x l ih =>
    have on pre id vs body post (u : l = pre ++ .define id vs body :: post) := tight (x :: pre) id vs body post (congrArg _ u)
    replace ih := @ih fun x m => fits x (.tail _ m)
    cases x <;> try exact ih m c on
    rename_i id vs body; simp only [dependent] at on ⊢; split <;> rename_i u
    · exact ih m c (by simpa only [if_pos u] using on)
    simp only [if_neg u] at on
    have read : ∀ i ∈ ids (body.map (.reid fun i => copy.getD i i)), ω'.Reads 1 i :=
      ids_reid .. ▸ List.forall_mem_map.2 fun i a => c i _ (has_of_within (fits _ (.head _)).2 a) (tight [] _ _ _ _ rfl i a)
    obtain ⟨_, _, _, r, le, z⟩ := ih (copy := copy.insert id (nextId s)) (m.define (vs := vs) (x := (nextId s, "again")) (within_one read)
      (fun i a k => absurd ((ω'.mask (.inr k)).symm.trans_le (read i a).2) (by decide)) (absurd · (by decide))) (fun i n a b => by
        rw [Std.HashMap.getD_insert]; split; · exact has_computed.reads
        exact (c i n a fun k => (Std.HashMap.mem_insert.1 (b k)).resolve_left ‹_›).mono m.le_next) on
    exact ⟨_, _, _, r, m.le_next.trans le, z⟩
def V.polynomialIn (w y : LeafV) (n : ℕ) : V (ArrV → V LeafV) := V.upTo (min (n + 1) 999) y.grade >>= fun _ => pure fun p =>
  V.upTo 1 (ArrV.mk w.shape p).grade >>= fun _ => pure ⟨y.shape, 1⟩
theorem Means.defines (m : Means ω s e) {a : Arr} (h : ∀ t ∈ a.body.2, ω.Within false 1 t) (name) :
    ∃ id s' ω', (Readable.define name a : P Leaf) s = .ok ⟨id, a.shape⟩ s' ∧ ω ≤ ω' ∧ ω'.Has 1 id ∧ Means ω' s' e :=
  let ⟨ω', h⟩ := m.remember (name := name) (field := 0) h (.inl ⟨rfl, rfl⟩)
  ⟨_, _, ω', by simp only [liftM, ok_lift, Readable.define, W.run_map, W.run_bind, W.run_get, m.plain.2.2.1, and_self], h⟩
@[denG] theorem den_polynomialIn {w y w' y' n} (h : den ω w w') (g : den ω y y') : den ω (polynomialIn w y n) (V.polynomialIn w' y' n) := by
  intro ω le s e _ _ m run
  obtain ⟨few, ⟨⟩⟩ := upTo_ok run
  have has := (g.2 (by unfold top; omega)).mono le
  have fits x (a : x ∈ s.steps.toList) := m.steps x (Array.mem_toList_iff.1 a)
  unfold polynomialIn
  by_cases c : w.id = wordsNumber; swap; · rw [decide_eq_false c]; show _ ∉ _; decide
  have := dependent_le (d := {(wordsNumber, 1)}) fits (fun i => by
    rw [← LawfulSingleton.insert_empty_eq, Std.HashMap.insert_eq_insert, Std.HashMap.getD_insert]; split; swap; · simp
    cases eq_of_beq ‹_›; rw [ω.mask (.inl rfl)]) y.id
  simp only [c, decide_true, require, if_true, bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, m.plain.2.1, Bool.not_false]
  rw [decide_eq_true (by have := has.2; omega)]
  refine ⟨ω, le_rfl, fun ω₁ l₁ p p' d ω₂ l₂ s₁ e₁ _ _ m₁ run => ?_, m⟩
  obtain ⟨one, ⟨⟩⟩ := upTo_ok run
  obtain ⟨q, s₂, ω₃, r₂, l₃, point, m₂⟩ := m₁.defines (a := { p with shape := w.shape }) (fun t a => (d.2 _ l₂ _ (w'.shape.map fun _ => ())
    (List.forall₂_of_length_eq_of_get (by simp [h.1]) fun _ _ _ => trivial) (one.trans_lt (by decide)) _ t a).mono le_rfl one) "point"
  obtain ⟨copy, s₃, ω₄, r₃, l₄, m₃, copied⟩ := again fits (d := {(wordsNumber, 1)}) (copy := {(wordsNumber, q)}) m₂ (fun i n a b => by
    obtain rfl | ne := eq_or_ne wordsNumber i; · simpa using point.reads
    rw [show Std.HashMap.getD _ i i = i by simp [Std.HashMap.getD_insert, ne]]
    exact World.Reads.mono ⟨a.1, Nat.le_of_not_lt fun k => by simpa [ne] using b k⟩ (l₁.trans (l₂.trans l₃))) m.tight.2
  obtain ⟨z, s₄, ω₅, r₄, l₅, last, m₄⟩ := m₃.defines (a := Leaf.mk (copy.getD y.id y.id) y.shape) (Graded.leaf (fun _ => copied _ _ has.reads
    fun k => m.tight.1 _ k (by have := has.1.1; unfold Masks; omega)) (by decide) 0) "at the point"
  simp only [EStateM.bind, r₂, r₃, r₄]
  exact ⟨ω₅, l₃.trans (l₄.trans l₅), ⟨g.1, fun _ => last⟩, m₄⟩
@[denG] theorem den_handOver {X y more} : den ω (handOver X y more) (modifyGet fun s => (⟨[X.cards * X.fed], 1⟩, { s with known := 0, handed := true })) :=
  acts (quiet := by calmly) fun ω _ _ _ _ _ _ _ m u v => by
    cases u; ranG [handOver] at v; obtain ⟨-, -, rfl, rfl⟩ := v
    exact ⟨ω, le_rfl, ⟨rfl, fun _ => has_next (narrow := false)⟩, { m.named with known := by simp, inputs := ⟨fun _ => rfl, by rintro _ ⟨⟩; exact next_small (narrow := false)⟩ }⟩
instance : Sem Program Unit := ⟨fun _ x _ => (x.circuit.isSome ∧ wordsNumber ∉ (reachable x.steps.toArray {} (Menu.read x) []).1) ∧ Menu.opens x, fun _ => id⟩
theorem grade_small {i} (h : 2 ^ 25 ≤ i ∧ i < 2 ^ 34) : ω.grade i = 1 :=
  (if_neg (by unfold Computed; omega)).trans ((if_neg (by unfold Masks wordsNumber; omega)).trans (if_pos h))
theorem World.Fits.closed {x} (h : ω.Fits x) : Closed ω.grade x := by
  cases x <;> first | trivial | exact grade_small h | exact fun _ a => (has_of_within h.2 a).2 | exact ⟨h.1.2, fun i a => (h.2 i a).2⟩
theorem Means.blind (m : Means ω s e) (handed : e.handed) {orders a b} (ha : ω.grade a ≤ 1) (hb : ω.grade b ≤ 1) :
    den ω { (s.program s.inputArrays orders).arranged orders with result := (a, b) } () := by
  have old x (u : x ∈ s.steps.toList) := (m.steps x (Array.mem_toList_iff.1 u)).closed
  have closed : ∀ x ∈ ((s.program s.inputArrays orders).arranged orders).steps, Closed ω.grade x := by
    refine List.forall_mem_map.2 fun x u => (?_ : Closed _ x → _) ?_
    · cases x <;> first | exact id | simp [Step.renamed, Closed, ids_renamed]
    simp only [Transcript.program, List.splitAt_eq, List.mem_append, List.mem_map, Option.mem_toList] at u
    obtain (u | ⟨q, u, rfl⟩) | u := u; rotate_right; · exact old x (List.mem_of_mem_drop u)
    · exact old x (List.mem_of_mem_take u)
    intro i a; rw [grade_small (m.inputs.2 q u)]
    obtain ⟨x, a, h, b, c⟩ := ids_inputTerms a
    obtain a | a := List.mem_append.1 a; · obtain ⟨_, -, rfl⟩ := List.mem_map.1 a; cases b
    refine pieces_read (p := (ω.grade · ≤ 1)) (fun r => List.forall_mem_cons.2 ⟨by simp [Head.ids], List.forall_mem_map.2 fun k _ => ?_⟩)
      (fun _ _ u => (old _ (List.mem_of_mem_take u)).le) (fun q u => ?_) x a h b i c
    · rintro _ ⟨⟩; cases u : Array.find? _ _; · simp [Head.ids]
      replace u := Array.mem_of_find?_eq_some u
      rw [show s.tosses[r]!.padded.made = s.tosses[r]!.made by unfold Toss.padded; split <;> rfl] at u
      by_cases lt : r < s.tosses.size
      · simpa [Head.ids] using (m.read.2.2.2.1 _ (Array.getElem_mem lt) _ (getElem!_pos s.tosses r lt ▸ u)).2
      · rw [getElem!_neg s.tosses r lt] at u; cases u.1
    · obtain ⟨q, w, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 u); exact (m.read.2.1 q (Array.mem_filter.1 w).1).2
  have words := ω.mask (.inl rfl)
  have zero i := reached_le (i := i) (n := 0) (roots := s.record.vouched.flatMap (·.read.flatten.map (·.id))) closed
    (List.forall_mem_flatMap.2 fun v u => List.forall_mem_map.2 fun x a => (m.read.2.2.2.2 v u x a).2)
  refine ⟨⟨Option.isSome_map.trans (m.inputs.1 handed), fun u => absurd (words ▸ reached_le (n := 1) closed (fun i v => ?_) u) (by decide)⟩,
    decide_eq_true ⟨fun u => absurd (words ▸ zero _ u) (by decide), List.all_eq_true.2 fun x u => ?_⟩⟩; swap
  · simp only [Menu.read, List.mem_append, List.mem_filterMap] at v
    obtain ((v | v) | ⟨x, v, w⟩) | ⟨⟨_, x⟩, v, w⟩ := v
    · obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ := v; exacts [(has_small (by decide) (by decide)).2, ha, hb]
    · obtain ⟨t, p, v⟩ := mem_ids.1 v; obtain ⟨_, q, p⟩ := List.mem_flatMap.1 p; obtain ⟨c, z, rfl⟩ := List.mem_map.1 q
      exact (m.read.1 c (Array.mem_toList_iff.1 z) i (ids_renamed .. ▸ mem_ids.2 ⟨t, p, v⟩)).2
    · cases x <;> cases w; exact (closed _ v).1
    · cases x <;> cases w; exact (m.read.2.2.1 _ (Array.mem_toList_iff.1 v) _ _ rfl).2
  have := closed x u; cases x <;> first | rfl | exact decide_eq_true fun v => absurd (this.symm.trans_le (zero _ v)) (by decide)
def V.finish : V Unit := get >>= fun s => V.require s.handed
omit [Setting] in
theorem finish_ok {e' u} (h : V.finish e = .ok u e') : e.handed ∧ e' = e := by
  replace h : V.require e.handed e = _ := h; unfold V.require at h; split at h <;> cases h; exact ⟨‹_›, rfl⟩
@[denG] theorem den_finish : den ω finish V.finish := acts (quiet := by calmly) fun ω _ _ _ _ _ _ _ m u v => by
  obtain ⟨c, rfl⟩ := finish_ok u; ranG [finish] at v; obtain ⟨-, -, -, -, -, rfl, rfl⟩ := v
  have : ω.grade 0 ≤ 1 := (has_small (by decide) (by decide)).2
  exact ⟨ω, le_rfl, m.blind c this this, m⟩
theorem den_finishTied {x : Tie} {p a} (h : den ω x.points.toLeaf p) (g : den ω x.answers a) : den ω x.finish (V.upTo 1 (max p.grade a.grade) >>= fun _ => V.finish) :=
  acts (quiet := by calmly) fun ω le _ _ _ _ _ _ m u v => by
    obtain ⟨one, u⟩ := upTo_ok u; obtain ⟨c, rfl⟩ := finish_ok u; ranG [Tie.finish, finish] at v; obtain ⟨-, -, -, -, -, rfl, rfl⟩ := v
    exact ⟨ω, le_rfl, m.blind c ((h.2 (by unfold top; omega)).mono le (by omega)).2 ((g.2 (by unfold top; omega)).mono le (by omega)).2, m⟩
@[denG] theorem den_finishBatch {own} : den ω (finishBatch own) (V.finish >>= pure) := den_bind den_finish fun _ _ _ _ h => den_pure h
@[denG] theorem den_blind {x y} (h : den ω x y) : den ω (Menu.blind x) (pure ()) := by
  unfold Menu.blind; rw [decide_eq_true h.1, h.2]
  rintro ω - s e _ _ m ⟨⟩; cases Menu.noted x.record; exacts [show _ ∉ _ by decide, ⟨ω, le_rfl, h, m⟩]
/-- **If the gauge runs, the text passes the tests.** -/
theorem passes {m : P Program} {v : V Unit} {choices e} (h : ∀ ω, den ω m v) (plain : Setting.parameters.advice = false ∧ Setting.parameters.share ≠ 0)
    (ran : v { choices } = .ok () e) {why} (stop : Text.expand ⟨Setting.parameters, m⟩ choices = .error why) : why ∉ tests := by
  have := h ⟨0, 0⟩ _ le_rfl { Setting.parameters with choices } _ _ _ ⟨rfl, by simp [plain], by simp, le_rfl, by simp, .nil, by simp, ⟨fun i a b => ?_, by simp⟩,
    by simp, by simp, by simp, by simp⟩ ran
  · simp only [Text.expand, EStateM.run] at stop; split at stop
    · split at stop <;> cases stop; decide
    cases stop; rename_i u; rwa [u] at this
  · simp only [World.grade, fixedGrade, b, or_false] at a; split_ifs at a <;> simp_all [rests, dependent]
end Readable.Gauge
