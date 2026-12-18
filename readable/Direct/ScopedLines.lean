-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A program in form runs with its index. -/
import Direct.Scoped
import Direct.Opens
namespace Readable
open KL List
variable {cfg : Config} {S S' : List ℕ} {O O' : List (ℕ × ℕ × ℕ)} {ts : List Toss} {h : Hidden} {n rows : ℕ} {l pre pre' : List Step} {x : Step}
theorem opened_cases (x : Step) : x.opensIndex = false ∧ (∀ n rows, opened n rows x = [x]) ∨ ∃ id M s i r, x = .query id indexWord M s i r := by
  cases x <;> try exact .inl ⟨rfl, fun _ _ => rfl⟩
  rename_i f _ _ _ _; by_cases e : f = indexWord; exacts [.inr ⟨_, _, _, _, _, by rw [e]⟩, .inl ⟨decide_eq_false e, fun _ _ => opened_other e⟩]
theorem draws_append {m} : draws (l ++ m) = draws l + draws m := countP_append ..
theorem seenBy_both {m m'} (a : seenBy S ts pre ⊆ seenBy S' ts pre') (d : draws (pre' ++ m') = draws (pre ++ m)) (s : m.flatMap (·.shows) ⊆ m'.flatMap (·.shows)) : seenBy S ts (pre ++ m) ⊆ seenBy S' ts (pre' ++ m') := fun i k => by
  have b := @a i; have c := @seenBy_append S' ts pre' m' i; have := @s i
  simp only [seenBy, d, mem_append, flatMap_append] at k b c ⊢; tauto
theorem opened_same : ∀ l : List Step, let m := l.flatMap (opened n rows); draws m = draws l ∧ l.flatMap (·.shows) ⊆ m.flatMap (·.shows) ∧ m.flatMap (·.oracle) = l.flatMap (·.oracle) ∧
    l.flatMap (·.writes) ⊆ m.flatMap (·.writes) ∧ m.flatMap (·.writes) ⊆ indexColumns :: l.flatMap (·.writes)
  | [] => by simp
  | x :: l => by
    have := opened_same l
    rcases opened_cases x with ⟨-, e⟩ | ⟨_, _, _, _, _, rfl⟩
    · simp only [flatMap_cons, e, singleton_append, draws, countP_cons, subset_def, mem_append, mem_cons] at *; grind
    · simp only [flatMap_cons, opened, cons_append, nil_append, draws, countP_cons, subset_def, mem_append, mem_cons, Step.isDraw, Step.shows, Step.writes, Step.oracle] at *; grind
theorem walk_opened : ∀ {l pre pre'}, Walk S O ts pre l → seenBy S ts pre ⊆ seenBy S' ts pre' → (l.any (·.opensIndex) → indexWord ∈ seenBy S' ts pre') → draws pre' = draws pre →
    (∀ q ∈ O ++ pre.flatMap (·.oracle), q.1 ≠ indexWord → q ∈ O' ++ pre'.flatMap (·.oracle)) → Walk S' O' ts pre' (l.flatMap (opened n rows))
  | [], _, _, _, _, _, _, _ => trivial
  | x :: l, pre, pre', w, a, b, d, o => by
    obtain ⟨e1, e2, e3, -⟩ := opened_same (n := n) (rows := rows) [x]; rw [flatMap_singleton] at e1 e2 e3
    have d' : draws (pre' ++ opened n rows x) = draws (pre ++ [x]) := by simp only [draws_append, d, e1]
    refine walk_append.2 ⟨?_, walk_opened w.2 (seenBy_both a d' (by simpa using e2)) (fun k => seenBy_append (b (by simp [k]))) d' fun q m k => ?_⟩
    · rcases opened_cases x with ⟨u, e⟩ | ⟨id, M, s, i, r, rfl⟩
      · rw [e]; exact ⟨w.1.move a (fun q m k => o q m (by simpa [u] using k)) (d ▸ Subset.refl _) d.ge (by simp [u]), trivial⟩
      obtain ⟨-, how, c, -⟩ := w.1
      have := a (mem_append_right _ (mem_map_of_mem (f := (·.1)) c)); have := b rfl
      refine ⟨⟨by simp [ids, leaf, Head.ids, *], ⟨nofun, ?_⟩, by simp⟩, ⟨by simp [ids, leaf, one, Head.ids, seenBy, Step.shows, Step.writes], ⟨nofun, ?_⟩, by simp⟩, trivial⟩ <;>
        simp [Term.free, Term.vars, varsOf, leaf, one, var, Aff.vars]
    · have := o q; simp only [flatMap_append, e3, mem_append] at m this ⊢; tauto
theorem writes_opened {R} : ∀ {l pre}, Walk S O ts pre l → (indexColumns :: (l.flatMap (·.writes) ++ R)).Nodup → let W := (l.flatMap (opened n rows)).flatMap (·.writes)
    (W ++ R).Nodup ∧ (pre.any (·.opensIndex) → indexColumns ∉ W)
  | [], _, _, k => ⟨k.of_cons, fun _ => nofun⟩
  | x :: l, pre, w, k => by
    have ih := writes_opened (R := R) w.2 (k.sublist (.cons_cons _ (.append (sublist_append_right ..) (.refl _))))
    have sub := (opened_same (n := n) (rows := rows) l).2.2.2.2
    rcases opened_cases x with ⟨u, e⟩ | ⟨id, M, s, i, r, rfl⟩
    · simp only [flatMap_cons, e, singleton_append, nodup_cons, nodup_append, mem_append, subset_def, mem_cons, any_append, any_cons, u] at k ih sub ⊢; grind
    · obtain ⟨-, how, -, -, c⟩ := w.1; have := (c rfl).2.2
      simp only [flatMap_cons, opened, Step.writes, cons_append, nil_append, nodup_cons, mem_append, subset_def, mem_cons, any_append, any_cons, Step.opensIndex] at k ih sub this ⊢; grind
theorem oracle_writes {q} (m : q ∈ l.flatMap (·.oracle)) : q.1 ∈ l.flatMap (·.writes) := by
  obtain ⟨x, a, b⟩ := mem_flatMap.1 m; refine mem_flatMap.2 ⟨x, a, ?_⟩; cases x <;> simp_all [Step.oracle, Step.writes]
theorem madeBy_succ {r} (lt : r < ts.length) : madeBy ts (r + 1) = madeBy ts r ++ ts[r].made.toList.map fun q => (q.1, q.2.2) := by rw [madeBy, take_add_one, getElem?_eq_getElem lt, flatMap_append]; simp [madeBy]
theorem walk_opens (one : ∀ q ∈ O, q.1 = indexWord → q = (indexWord, n, rows)) : ∀ {l pre made}, Walk S O ts pre l → draws (pre ++ l) = ts.length → indexWord ∉ (pre ++ l).flatMap (·.writes) →
    madeBy ts (draws pre) ⊆ made.map (fun q => (q.1, q.2.2)) → Opens n rows l (ts.drop (draws pre)) made
  | [], _, _, _, _, _, _ => by simp [Opens]
  | x :: l, pre, made, w, d, k, s => by
    have ih {made} := walk_opens one (made := made) w.2 (by simpa using d) (by simpa using k)
    rw [draws_append] at ih d
    cases x <;> try (simp only [Opens]; exact ih s)
    · have lt : draws pre < ts.length := by rw [← d]; simp [draws, Step.isDraw]
      rw [drop_eq_getElem_cons lt]; refine ih ?_
      erw [madeBy_succ lt, map_append]; exact append_subset.2 ⟨subset_append_of_subset_right _ s, subset_append_left ..⟩
    · simp only [Opens]; refine ⟨?_, ih s⟩; rintro rfl
      obtain ⟨a, how, b, -, c⟩ := w.1; obtain ⟨rfl, -⟩ := c rfl
      cases one _ ((mem_append.1 a).resolve_right fun m => k (by rw [flatMap_append]; exact mem_append_left _ (oracle_writes m))) rfl
      obtain ⟨⟨_, _, _⟩, u, ⟨⟩⟩ := mem_map.1 (s b); exact ⟨rfl, rfl, _, u⟩
theorem allMade_eq : (madeBy ts ts.length).map (·.1) = allMade ts := by simp [madeBy, allMade, map_flatMap, Function.comp_def]
theorem defines_draws (k : l.all (· matches .define ..)) : draws l = 0 ∧ l.flatMap (·.shows) = l.flatMap (·.writes) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k; cases x <;> try cases a
                   exact ⟨(ih b).1, congrArg (_ :: ·) (ih b).2⟩

abbrev reserved : List ℕ := [indexRows, indexWord, indexAns, indexColumns, 14]
namespace Program
variable {B : Start} {P : Program} (t : P.Tidy B) (apart : ∀ q ∈ B.oracles, q.1 ≠ indexWord)
def head (P : Program) : List Step := P.index.elim [] fun q => let x := indexSizes q.2; q.2 ++ [word q.1 x.1 x.2, answers x.1 x.2]
include t
theorem Tidy.free {i} (m : i ∈ indexZ :: indexErrors :: indexNought :: reserved) : i ∉ P.written ∧ i ∉ P.base := by
  have a (k : i ∈ P.written) : False := by have := t.new.2 i k; revert this; unfold Numbered; clear k; revert i; decide
  refine ⟨a, fun k => (mem_append.1 k).elim (fun k => a (mem_append_left _ (mem_append_left _ k))) fun k => ?_⟩
  obtain ⟨q, u, e⟩ := mem_map.1 k; have := e ▸ (t.listed.2 q u).1; revert this; clear * - m; revert i; decide
theorem Tidy.head : P.head.all (· matches .define ..) ∧ P.head.flatMap (·.writes) = P.definitions.flatMap (·.writes) ++ P.index.elim [] (fun _ => [indexRows, indexWord, indexAns]) ∧
    Walk (P.base ++ [dom, indexZ, indexErrors]) [] [] [] P.head := by
  have := t.index; unfold Program.head definitions; cases e : P.index; · exact ⟨rfl, rfl, trivial⟩
  obtain ⟨-, a, ⟨c, r, body, b⟩, few, u, -, -, w⟩ := this _ e
  have b' := (dropLast_append_getLast? _ b).symm
  refine ⟨all_append.trans (Bool.and_eq_true_iff.2 ⟨a, rfl⟩), by dsimp only [Option.elim]; generalize dropLast _ = D at b'; rw [b']; simp [Step.writes, word, answers], walk_append.2 ⟨w.mono (subset_append_of_subset_left _
    (append_subset.2 ⟨subset_append_left .., subset_append_of_subset_right _ (map_subset _ u)⟩)) (Subset.refl _) fun _ => Subset.refl _, ⟨?_, ⟨nofun, ?_⟩, by simp⟩, ⟨?_, ⟨nofun, ?_⟩, by simp⟩, trivial⟩⟩
  iterate 2
    · generalize dropLast _ = D at b'; rw [b']; simp [ids, Public.encoding, leaf, one, Head.ids, seenBy, Step.shows, Step.writes]
    · simp [Term.free, Term.vars, varsOf, leaf, one, var, Aff.vars, Public.encoding]
include apart
theorem Tidy.one : ∀ q ∈ P.oracles B, q.1 = indexWord → q = (indexWord, P.indexShape) ∧ P.index.isSome := fun q m e => by
  replace m := (mem_append.1 m).resolve_left (apart q · e); unfold indexShape; cases i : P.index <;> simp_all
theorem Tidy.opens : P.Opens := ⟨fun q m => all_eq_true.1 (t.index q m).2.1, walk_opens (pre := []) (fun q m e => (t.one apart q m e).1) t.walk t.tossed.1
  (fun k => (t.free (i := indexWord) (by simp)).1 (by simp only [written, flatMap_append, mem_append]; exact .inl (.inr (.inr k)))) nofun⟩
theorem Tidy.lines : P.lines = P.head ++ P.steps.flatMap (opened P.indexShape.1 P.indexShape.2) := by
  rw [(t.opens apart).lines.1, whole, flatMap_append]; exact congrArg (· ++ _) (opens_defines (t.opens apart).2 (all_eq_true.1 t.head.1)).2
omit t apart
variable (cfg B P) in
/-- The state in which the program starts. -/
structure Begins (z : State) : Prop where
  now : z.now = 0 ∧ Quiet z
  shown : B.shown ++ P.base ⊆ z.shown ∧ (P.index.isSome → [dom, indexZ, indexErrors] ⊆ z.shown)
  clean : z.clean cfg z.shown ∧ cfg.own ⊆ z.ids
  oracles : ∀ q ∈ B.oracles, q.1 ∈ z.oracles ∧ z.fixed.lookup q.1 = some [q.2.1 - 1, q.2.2 - 1]
  old : ∀ i ∈ z.ids, i ∈ P.drawn.map (·.1) ∨ ¬Numbered i ∧ i ∉ reserved
  brought : B.brought ⊆ cfg.own
include t
theorem Tidy.off {z} (b : Begins cfg B P z) : ∀ q ∈ B.oracles, q.1 ≠ indexWord := fun q m e =>
  (b.old _ (lookup_ids (b.oracles q m).2)).elim (fun k => (t.free (by simp [e])).2 (mem_append_left _ k)) (·.2 (by simp [e]))
theorem Tidy.walks {z} (b : Begins cfg B P z) : Walk z.shown B.oracles P.tosses [] P.lines ∧ P.visible B ⊆ seenBy z.shown P.tosses P.lines ∧ draws P.lines = P.tosses.length := by
  obtain ⟨h1, h2, h3⟩ := t.head; obtain ⟨d, s⟩ := defines_draws h1
  obtain ⟨e1, e2, -⟩ := opened_same (n := P.indexShape.1) (rows := P.indexShape.2) P.steps
  have a : seenBy (P.found B) P.tosses [] ⊆ seenBy z.shown P.tosses P.head := fun i m => by
    have := @b.shown.1 i; simp only [seenBy, found, s, h2, d, mem_append] at m this ⊢; cases e : P.index <;> simp [e, draws, madeBy] at m ⊢ <;> tauto
  rw [t.lines (t.off b)]
  refine ⟨walk_append.2 ⟨?_, walk_opened t.walk a (fun k => ?_) d fun q m k => ?_⟩, seenBy_both (pre := []) a (by simp only [draws_append, d, e1]; rfl) e2, by rw [draws_append, d, e1, t.tossed.1, zero_add]⟩
  · cases e : P.index; · simp only [Program.head, e]; trivial
    exact h3.mono (append_subset.2 ⟨(append_subset.1 b.shown.1).2, b.shown.2 (by simp [e])⟩) (nil_subset _) fun _ => by simp [madeBy]
  · cases e : P.index; swap; · simp [seenBy, s, h2, e]
    obtain ⟨x, u, v⟩ := any_eq_true.1 k; obtain ⟨p, q, c⟩ := append_of_mem u
    have w := t.walk; rw [c] at w; obtain ⟨f, -⟩ | ⟨_, _, _, _, _, rfl⟩ := opened_cases x; · simp [f] at v
    rcases mem_append.1 (walk_append.1 w).2.1.1 with m | m; · simpa [e] using (t.one (t.off b) _ m rfl).2
    exact absurd (by simp only [written, c, flatMap_append, mem_append]; exact .inl (.inr (.inr (.inl (oracle_writes m))))) (t.free (i := indexWord) (by simp)).1
  · simp only [oracles, mem_append, flatMap_nil, not_mem_nil, or_false, mem_map] at m ⊢; rcases m with m | ⟨_, _, rfl⟩; exacts [.inl m, absurd rfl k]
theorem Tidy.fresh {z} (b : Begins cfg B P z) : let W := P.lines.flatMap (·.writes) ++ allMade P.tosses ++ [14]; W.Nodup ∧ ∀ i ∈ W, i ∉ z.ids := by
  have n := t.new; have f i (m : i ∈ reserved) := (t.free (i := i) (.tail _ (.tail _ (.tail _ m)))).1; have o := b.old
  have sub := (opened_same (n := P.indexShape.1) (rows := P.indexShape.2) P.steps).2.2.2.2
  simp only [written, allMade_eq, flatMap_append, forall_mem_cons] at n f
  have k := (writes_opened (n := P.indexShape.1) (rows := P.indexShape.2) (R := allMade P.tosses) t.walk (nodup_cons.2 ⟨by have := f.2.2.2.1; simp only [mem_append] at *; tauto,
    n.1.sublist (.append ((sublist_append_right ..).trans (sublist_append_right ..)) (.refl _))⟩)).1
  rw [t.lines (t.off b), flatMap_append, t.head.2.1]
  generalize flatMap _ (flatMap _ _) = W, allMade _ = A, flatMap (·.writes) P.steps = V, flatMap _ P.definitions = D, map _ P.drawn = X at *
  cases P.index <;> simp only [Option.elim, nodup_append, nodup_cons, mem_append, mem_cons, subset_def, not_mem_nil, nodup_nil] at n f o sub k ⊢ <;> and_intros <;> grind
/-- **It runs**, and the verifier makes its steps. -/
theorem Tidy.scoped {z named luck seen} (b : Begins cfg B P z) (last : h.last.map (·.1) <+ [14]) (watch : Watches cfg h z.ids P.lines P.tosses)
    (x : named ⊆ h.last.map (·.1) ++ P.steps.flatMap (·.writes) ++ P.visible B ++ z.ids) (y : luck ⊆ P.tosses.flatMap h.watch) (w : seen ⊆ P.visible B) :
    Scoped cfg (P.moves h) z P.checks named luck seen ∧ (Ahead.read cfg (P.moves h) z.shown P.checks).ops = opsFrom (P.checks.filter (·.shared cfg)) P.run P.tosses 0 := by
  obtain ⟨w1, w2, w3⟩ := t.walks b; obtain ⟨f1, f2⟩ := t.fresh b
  let L : List Step := h.last.map fun q => .ghost q.1 (.such 0 q.2 [])
  have hL : L.flatMap (·.writes) = h.last.map (·.1) ∧ draws L = 0 ∧ movesFrom h L [] = pickMoves h.last ∧ L.filter (!·.hides) = [] ∧ ∀ pre D, Walk z.shown B.oracles P.tosses pre L ∧ Watches cfg h D L [] := by
    simp only [L]; clear last x L; induction h.last with
    | nil => simp [draws, movesFrom, pickMoves, Walk, Watches]
    | cons q l ih => exact ⟨congrArg _ ih.1, ih.2.1, congrArg _ ih.2.2.1, ih.2.2.2.1, fun _ _ => ⟨⟨trivial, (ih.2.2.2.2 _ []).1⟩, (ih.2.2.2.2 [] _).2⟩⟩
  have sl := (Sublist.refl (P.lines.flatMap (·.writes) ++ allMade P.tosses)).append last
  obtain ⟨p, u, r, a, i, l, o⟩ := walk_runs (pre := []) t.tossed.2 w1 w3 watch (Subset.refl _)
    ⟨b.now.1, by simp [seenBy, draws, madeBy], b.clean, by simpa using b.oracles, nofun, ⟨f1.sublist sl, fun i m => f2 i (sl.subset m)⟩, b.now.2⟩
  obtain ⟨p', v, r', a', i', l', o'⟩ := walk_runs (rest := []) (D := []) (h := h) t.tossed.2 (hL.2.2.2.2 P.lines []).1 (by rw [draws_append, hL.2.1, w3]; rfl) (by rw [w3, drop_length]; exact (hL.2.2.2.2 [] _).2) nofun
    (by simpa [w3, allMade, hL.1] using a)
  simp only [w3, drop_length, hL, opsFrom] at p' r' i' l' o'
  have pl : (P.moves h).all (·.plain) := by rw [moves, all_append, p', Bool.and_true]; exact p
  have ran : KL.run cfg (P.moves h) z = some v := by unfold KL.run at *; rw [moves, foldlM_append]; exact Option.bind_eq_some_iff.2 ⟨_, r, r'⟩
  have vis : P.visible B ⊆ v.shown := Subset.trans w2 (Subset.trans seenBy_append a'.shown)
  have c : ∀ c ∈ P.checks, c.pending = [] ∧ (∀ k ∈ KL.names c.terms, k.1 < v.now) ∧ ids c.terms ⊆ v.shown ++ cfg.own ∧ ids c.terms ⊆ v.ids := fun c m =>
    have k i (e : i ∈ ids c.terms) := (mem_append.1 ((t.checks c m).2.1 e)).imp (vis ·) (b.brought ·)
    ⟨(t.checks c m).1, by rw [a'.now, draws_append, hL.2.1, w3]; exact (t.checks c m).2.2, fun i e => mem_append.2 (k i e), fun i e => (k i e).elim (a'.clean.1 i · |>.1) (a'.clean.2 ·)⟩
  refine ⟨⟨pl, v, ran, c, fun j m => ?_, fun f m => l' (l (mem_append_left _ (y m))), Subset.trans w vis⟩, ?_⟩
  · have := x m; have := @i j; have := @i' j; have := fun e => (a'.clean.1 j (vis e)).1
    have := @(opened_same (n := P.indexShape.1) (rows := P.indexShape.2) P.steps).2.2.2.1 j
    simp only [t.lines (t.off b), flatMap_append, mem_append] at *; tauto
  have e : opsOf cfg [.trust 0 ⟨P.checks, []⟩] v = .check (P.checks.filter (·.shared cfg)) := by
    have : step cfg v (.trust 0 ⟨P.checks, []⟩) = some { v with sides := [⟨⟨P.checks, []⟩, [{}]⟩] } := by
      simp only [step, State.onSide, a'.quiet.2]
      exact if_pos fun i m => by simp only [Props.ids, flatMap_nil, append_nil, mem_flatMap] at m; obtain ⟨d, m, n⟩ := m; exact (c d m).2.2.2 n
    simp only [opsOf, this]
    exact (if_pos ⟨rfl, rfl, fun d m => let k := c d (by simpa [State.checks] using m); ⟨k.1, k.2.1, k.2.2.1⟩⟩).trans (by simp [State.checks])
  have := ((run_plain pl b.now.2 ran).2 [.trust 0 ⟨P.checks, []⟩]).2 (.ofList z.shown) [] (by simp)
  rw [e, b.now.1, moves, append_assoc] at this
  exact this.trans ((o _ _ (o' _ _ e)).trans (by rw [b.now.1]; rfl))
end Program
end Readable
