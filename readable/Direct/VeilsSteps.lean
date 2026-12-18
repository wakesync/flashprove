-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From a program's record to its moves. -/
import Direct.Recorded
import Direct.VeilsMoves
import Direct.ScopedPapers
namespace Readable
open KL List
open Direct hiding draws
variable {h : Hidden} {l pre : List Step} {ts : List Toss} {S : List ℕ} {cfg : Config}
def Step.move : Step → Move
  | .send id s => .send id s | .commit id n rows _ => .commit id n rows | .query id f M s i r => .query id f M ⟨s, 0⟩ ⟨i, 1⟩ ⟨r, 2⟩
  | .define id ps body => .define id ps body | .ghost id (.such _ s []) => .ghost (.shaped id s) | .ghost id g => .ghost (.is id g) | .draw => .born 0
abbrev Hears {α} (g : Move → Option α) : Prop := ∀ m, ¬(m matches .send .. | .commit .. | .query ..) → g m = none
theorem moves_map {α} {g : Move → Option α} (quiet : Hears g) :
    draws l ≤ ts.length → (movesFrom h l ts).filterMap g = (l.filter (·.loud)).filterMap (g ·.move) := by
  fun_induction movesFrom h l ts <;> simp_all +contextual [draws, Step.isDraw, Step.loud, Step.move, Toss.move, filterMap_cons, filter_cons]
theorem moves_made : (madeIn (movesFrom h l ts)).map (fun q => (q.1, q.2.2)) = madeBy ts (draws l) := by
  fun_induction movesFrom h l ts <;> simp_all [draws, Step.isDraw, madeIn, madeBy, Toss.move]
theorem moves_shows : draws l ≤ ts.length → seenBy S ts l ⊆ S ++ (movesFrom h l ts).flatMap showsOf := fun d => by
  have : seenBy [] ts l ⊆ (movesFrom h l ts).flatMap showsOf := by
    revert d; fun_induction movesFrom h l ts <;>
      simp_all +contextual [seenBy, draws, Step.isDraw, madeBy, Toss.move, showsOf, Step.shows, Step.writes, subset_def, or_imp, Function.comp_def, forall_and, -mem_flatMap, -mem_map]
  exact fun i m => mem_append.2 ((mem_append.1 (append_assoc .. ▸ m)).imp_right (this ·))
theorem moves_append {m} : draws l = ts.length → movesFrom h (l ++ m) ts = movesFrom h l ts ++ movesFrom h m [] := by
  fun_induction movesFrom h l ts <;> simp_all +contextual [draws, Step.isDraw, movesFrom, eq_comm (a := 0)]
theorem moves_split {a m b} : movesFrom h l ts = a ++ m :: b → ∃ pre x post, l = pre ++ x :: post ∧ a = movesFrom h pre ts ∧
    ((∃ t ∈ ts, m = t.move (h.watch t)) ∨ m = x.move) := by
  fun_induction movesFrom h l ts generalizing a
  iterate 2 simp
  all_goals
    rename_i ih; intro e
    rcases a with _ | ⟨_, a⟩ <;> obtain ⟨rfl, e'⟩ := cons.inj e
    · exact ⟨[], _, _, rfl, by simp [movesFrom], by first | exact .inl ⟨_, .head _, rfl⟩ | exact .inr (by simp only [Step.move, *])⟩
    obtain ⟨pre, x, post, rfl, rfl, k⟩ := ih e'
    exact ⟨_ :: pre, x, post, rfl, by simp only [movesFrom, *], by first | exact k | exact k.imp_left (.imp fun _ => .imp_left (.tail _))⟩
/-- What reads shown arrays alone is shown. -/
theorem run_shows {y} : ∀ {ms : List Move} {z S}, run cfg ms z = some y → S ⊆ z.shown → (∀ a m b, ms = a ++ m :: b → match m with
      | .define _ _ body => ids body ⊆ S ++ a.flatMap showsOf | .ghost (.is id g) => ((Fact.is id g).told (· ⊆ S ++ a.flatMap showsOf)).isSome | _ => True) →
    S ++ ms.flatMap showsOf ⊆ y.shown
  | [], _, _, e, k, _ => by cases e; simpa using k
  | m :: ms, z, S, e, k, all => by
    obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e
    replace s := step_cases s
    rw [flatMap_cons, ← append_assoc]
    refine run_shows e (append_subset.2 ⟨Subset.trans k s.shown, ?_⟩) fun a n b u => by simpa only [flatMap_cons, append_assoc] using all (m :: a) n b (u ▸ rfl)
    have one := all [] m ms rfl
    simp only [flatMap_nil, append_nil] at one
    cases s <;> try (simp [showsOf]; done)
    · simp [showsOf, Subset.trans one k]
    · have hq := ‹ghostLeaf _ = _›; cases ‹KL.Fact› <;> try exact nil_subset _
      cases hq; simp [showsOf, told_mono k one]
theorem split_once {id x y b b'} (u : Step.said x = some id) (v : Step.said y = some id) : ∀ {a a' : List Step}, a ++ x :: b = a' ++ y :: b' →
    ((a ++ x :: b).filterMap Step.said).Nodup → a = a'
  | [], [], _, _ => rfl
  | [], _ :: _, e, n => by cases e; simp [u, v] at n
  | _ :: _, [], e, n => by cases e; simp [u, v] at n
  | _ :: _, _ :: _, e, n => by obtain ⟨rfl, e'⟩ := cons.inj e; rw [split_once u v e' (n.sublist ((sublist_cons_self ..).filterMap _))]
theorem zip_fits {x : Shown} {rows} : ∀ {l : List Step} {covers}, l.length = covers.length → (l.zip covers).all (x.fits rows) →
    covers.map (·.1) = l.filterMap Step.said ∧ ∀ s ∈ l, ∃ c ∈ covers, x.fits rows (s, c)
  | [], [], _, _ => ⟨rfl, nofun⟩
  | s :: l, (i, c) :: covers, e, k => by
    obtain ⟨u, k⟩ := Bool.and_eq_true_iff.1 k; obtain ⟨a, b⟩ := zip_fits (Nat.succ.inj e) k
    have : s.said = some i := by unfold Shown.fits at u; split at u <;> simp_all [Step.said]
    exact ⟨by rw [filterMap_cons_some this, ← a]; rfl, forall_mem_cons.2 ⟨⟨_, .head _, u⟩, fun s m => (b s m).imp fun _ => .imp_left (.tail _)⟩⟩
theorem loud_opened {n rows} : ∀ l : List Step, (l.flatMap (opened n rows)).filter (·.loud) = (l.filter (·.loud)).filter (!·.opensIndex)
  | [] => rfl
  | x :: l => by
    rw [flatMap_cons, filter_append, loud_opened l]
    obtain ⟨a, b⟩ | ⟨_, _, _, _, _, rfl⟩ := opened_cases x; swap; · rfl
    cases e : x.loud <;> simp [a, b, e]
theorem draws_filter {p : Step → Bool} (k : p .draw) : draws (l.filter p) = draws l := by
  rw [draws, countP_filter]; exact countP_congr fun x _ => by cases x <;> simp [Step.isDraw, k]

namespace Program
variable {B : Start} {P : Program} {z y : KL.State} (t : P.Tidy B) (b : Begins cfg B P z) (last : h.last.map (·.1) <+ [14])
def listing (P : Program) (h : Hidden) (wit : List (ℕ × List ℕ)) : Listing := ⟨P.moves h, P.covers.toList, P.revealed, wit⟩
include t b last
/-- The moves are those of steps in form. -/
theorem Tidy.moved : ∃ l, P.moves h = movesFrom h l P.tosses ∧ Walk z.shown B.oracles P.tosses [] l ∧ draws l = P.tosses.length ∧
    l.filter (·.loud) = (P.steps.filter (·.loud)).filter (!·.opensIndex) ∧ l.flatMap (·.writes) ⊆ reserved ++ P.written := by
  obtain ⟨w, -, d⟩ := t.walks b
  let L : List Step := h.last.map fun q => .ghost q.1 (.such 0 q.2 [])
  have k : L.flatMap (·.writes) = h.last.map (·.1) ∧ draws L = 0 ∧ movesFrom h L [] = pickMoves h.last ∧ L.filter (·.loud) = [] ∧ ∀ pre, Walk z.shown B.oracles P.tosses pre L := by
    simp only [L]; clear last L; induction h.last with
    | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
    | cons q l ih => exact ⟨congrArg _ ih.1, ih.2.1, congrArg _ ih.2.2.1, ih.2.2.2.1, fun _ => ⟨trivial, ih.2.2.2.2 _⟩⟩
  refine ⟨P.lines ++ L, by rw [moves_append d, k.2.2.1, moves], walk_append.2 ⟨w, k.2.2.2.2 _⟩, by rw [draws_append, d, k.2.1]; rfl, ?_, fun i m => ?_⟩
  · rw [filter_append, k.2.2.2.1, append_nil, t.lines (t.off b), filter_append, loud_opened, filter_eq_nil_iff.2, nil_append]
    exact fun x m => by have := all_eq_true.1 t.head.1 x m; cases x <;> simp_all [Step.loud]
  · have := @(opened_same (n := P.indexShape.1) (rows := P.indexShape.2) P.steps).2.2.2.2 i; have := last.subset (a := i)
    rw [flatMap_append, k.1, t.lines (t.off b), flatMap_append, t.head.2.1] at m
    simp only [written, flatMap_append]
    revert m; cases P.index <;> simp only [Option.elim, mem_append, mem_cons, not_mem_nil] at * <;> tauto
/-- All that moves show is shown. -/
theorem Tidy.shows (ran : KL.run cfg (P.moves h) z = some y) : (P.moves h).flatMap showsOf ⊆ y.shown := by
  obtain ⟨l, e, w, d, -⟩ := t.moved b last
  refine (append_subset.1 (run_shows ran (Subset.refl _) fun a m c u => ?_)).2
  obtain ⟨pre, x, post, rfl, rfl, ⟨_, -, rfl⟩ | k⟩ := moves_split (e ▸ u); · trivial
  have ok := (walk_append.1 w).2.1; have seen := moves_shows (h := h) (S := z.shown) (l := pre) ((Nat.le_add_right ..).trans (draws_append.symm.trans d).le)
  unfold Step.move at k; split at k <;> cases k <;> try trivial
  · exact Subset.trans ok.1 seen
  · rw [Step.Ok] at ok; exacts [told_mono seen ok, by assumption]
/-- **The test holds of the moves.** -/
theorem hidden (ran : KL.run cfg (P.moves h) z = some y) (apart : z.ids.Nodup) (r : P.Recorded) {tie rows places wit} (test : P.hides tie rows places) :
    ∃ x, (P.listing h wit).Hides x B.oracles (P.steps.filterMap fun | .commit _ _ _ rule => some rule | _ => none) tie rows places := by
  obtain ⟨l, e, w, d, loud, new⟩ := t.moved b last
  rw [hides, r.said, r.covers] at test
  obtain ⟨⟨len, few, primes⟩, fits, wide, tied, room, -⟩ := of_decide_eq_true test
  generalize ex : shownBy _ _ _ _ = x at fits wide tied room
  obtain ⟨keyed, fit⟩ := zip_fits len fits
  have once : ((P.moves h).flatMap (·.news)).Nodup := (run_apart ran apart).1.of_append_left
  have on {α : Type} {g : Move → Option α} (quiet) := (e ▸ moves_map (h := h) (g := g) quiet d.le).trans (congrArg _ loud)
  have step {m} (u : m ∈ P.moves h) := moves_split (e.symm.trans (append_of_mem u).choose_spec.choose_spec)
  have spoken {α : Type} {g : Move → Option α} {f : Step → Option α} (quiet : Hears g) (k : ∀ s, (if s.opensIndex then none else g s.move) = f s ∧ (¬s.speaks → f s = none)) :
      (P.moves h).filterMap g = P.steps.filterMap f ∧ P.steps.filterMap f = ((P.steps.filter (·.loud)).filter (·.speaks)).filterMap f := by
    simp only [on quiet, filterMap_filter]
    constructor <;> refine filterMap_congr fun s _ => ?_ <;> have := k s <;> clear * - this <;> cases s <;> simp_all [Step.loud, Step.speaks, Step.opensIndex]
  have ids := spoken (g := fun | .send id _ | .commit id .. => some id | _ => none) (f := Step.said) (by intro m; cases m <;> simp) (by intro s; fun_cases Step.move s <;> simp [Step.said, Step.speaks, Step.opensIndex])
  let C := P.steps.filterMap fun | .commit f n rows rule => some ((f, n, rows), rule) | _ => none
  have words : commits (P.moves h) = C.map (·.1) := by
    rw [map_filterMap]; exact (spoken (by intro m; cases m <;> simp) (by intro s; fun_cases Step.move s <;> simp [ Step.speaks, Step.opensIndex])).1
  have word {f n rows rule} (u : .commit f n rows rule ∈ P.steps) : (f, n, rows) ∈ commits (P.moves h) := words ▸ mem_map.2 ⟨(_, rule), mem_filterMap.2 ⟨_, u, rfl⟩, rfl⟩
  have keys : (P.covers.toList.map (·.1)).Nodup := by
    rw [keyed, ← ids.2, ← ids.1, filterMap_eq_flatMap_toList]; exact once.sublist (Sublist.flatMap_right _ fun m _ => by cases m <;> simp [Move.news])
  have back {s} (u : s ∈ l) (v : s.loud) : s ∈ P.steps := mem_of_mem_filter (mem_of_mem_filter (loud ▸ mem_filter.2 ⟨u, v⟩))
  have asks : x.opened.filter (·.2.1 ≠ indexWord) = queried (P.moves h) := by
    rw [queried, on (by intro m; cases m <;> simp), ← ex, shownBy, filter_filterMap, filterMap_filter (p := (!Step.opensIndex ·))]
    exact filterMap_congr fun s _ => by fun_cases Step.move s <;> simp [Step.opensIndex, Option.filter]
  have same {f} (ne : f ≠ indexWord) : (queried (P.moves h)).filter (·.2.1 = f) = x.opened.filter (·.2.1 = f) := by
    rw [← asks, filter_filter]; exact filter_congr fun q _ => by by_cases u : q.2.1 = f <;> simp [u, ne]
  refine ⟨{ x with opened := queried (P.moves h) }, ⟨ex ▸ rfl, rfl, ex ▸ rfl⟩, once, decide_eq_true ⟨.nil, nofun, all_eq_true.2 fun m u => ?_⟩, ⟨keyed.trans (ids.1.trans ids.2).symm, few⟩,
    fun id s c u v => ?_, fun q u => ?_, fun q u => ?_, fun q u a s c v => ?_, fun q u => ?_, ⟨tied, by rw [asked, listing, same (by decide)]; exact room⟩,
    ((nodup_dedup _).subperm fun _ m => let ⟨_, u, v⟩ := mem_map.1 (mem_dedup.1 m)
      mem_dedup.2 (mem_filterMap.2 ⟨_, mem_late.1 (mem_of_mem_filter u), congrArg some v⟩)).length_le.trans primes⟩
  · have num i (v : i ∈ reserved ++ P.written) : 13 ≤ i ∧ (i < 2 ^ 44 ∨ i % 8 = 0) :=
      (mem_append.1 v).elim (by clear v; revert i; decide) fun v => by have := t.new.2 i v; unfold Numbered at this; omega
    obtain ⟨pre, s, post, rfl, -, ⟨c, v, rfl⟩ | k⟩ := step u
    · exact decide_eq_true ⟨fun i k => num i (mem_append_right _ (mem_append_right _ (allMade_eq ▸ mem_flatMap.2 ⟨c, v, k⟩))),
        all_eq_true.2 fun q k => by have := ((t.tossed.2 c v).2.2 q k).2.2.2; revert this; cases q.2.2 <;> simp⟩
    have ok := (walk_append.1 w).2.1
    replace num i (v : i ∈ s.writes) := num i (new (mem_flatMap.2 ⟨s, by simp, v⟩))
    unfold Step.move at k; split at k <;> cases k <;> refine decide_eq_true ⟨num, ?_⟩ <;> try rfl
    rw [Step.Ok] at ok; exacts [(Option.isSome_ite.1 ok).1, by assumption]
  · obtain ⟨pre, m, post, rfl, -, ⟨_, -, ⟨⟩⟩ | k⟩ := step u
    unfold Step.move at k; split at k <;> cases k
    obtain ⟨⟨i, c'⟩, u, k⟩ := fit (.send id s) (mem_filter.2 ⟨mem_filter.2 ⟨back (by simp) rfl, rfl⟩, rfl⟩)
    obtain ⟨rfl, j⟩ := of_decide_eq_true k
    cases (lookup_of_mem keys u).symm.trans (lookup_of_mem keys v :); exact j
  · have rules : (P.steps.filterMap fun | .commit _ _ _ rule => some rule | _ => none) = C.map (·.2) := by
      rw [map_filterMap]; exact filterMap_congr fun s _ => by cases s <;> rfl
    rw [listing, words, mem_zipIdx_iff_getElem?, getElem?_map, Option.map_eq_some_iff] at u
    obtain ⟨c, u, k⟩ := u
    rw [rules, getD_eq_getElem?_getD, getElem?_map, u, ← k]
    obtain ⟨s, m, k⟩ := mem_filterMap.1 (mem_of_getElem? u)
    cases s <;> cases k
    obtain ⟨⟨i, c⟩, u, k⟩ := fit _ (mem_filter.2 ⟨mem_filter.2 ⟨m, rfl⟩, rfl⟩)
    cases c <;> try cases k
    obtain ⟨rfl, small, j⟩ := of_decide_eq_true k
    obtain ⟨p, c, v⟩ := append_of_mem m
    refine ⟨_, u, small, (walk_append.1 (v ▸ t.walk :)).2.1.2.2, ?_⟩
    rw [Shown.oracle, same]; · exact j
    rintro rfl; exact (t.free (by simp)).1 (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_append_right _ m, .head _⟩)))
  · subst ex
    obtain ⟨⟨s, i, c⟩, m, k⟩ := mem_filterMap.1 u
    split at k <;> cases k
    cases ‹(s, i, c) = _›
    cases (of_decide_eq_true (all_eq_true.1 fits _ m)).1
    exact ⟨(of_mem_zip m).2, _, mem_commits.1 (word (mem_of_mem_filter (mem_of_mem_filter (of_mem_zip m).1)))⟩
  · obtain ⟨a', s', c', e', k⟩ := r.points q (by subst ex; exact u)
    obtain ⟨pre, m, post, rfl, rfl, ⟨_, -, ⟨⟩⟩ | j⟩ := moves_split (e.symm.trans v)
    unfold Step.move at j; split at j <;> cases j
    have n : ((P.steps.filter (·.loud)).filterMap Step.said).Nodup := (ids.2 ▸ keyed ▸ keys).sublist (filter_sublist.filterMap _)
    replace n := n.sublist ((filter_sublist (p := (!·.opensIndex))).filterMap _)
    rw [e', filter_append, filter_cons_of_pos rfl] at n
    rw [e', filter_append, filter_append, filter_cons_of_pos rfl, filter_cons_of_pos rfl] at loud
    rw [← draws_filter (p := (!·.opensIndex)) rfl, split_once rfl rfl loud.symm n, draws_filter rfl, ← moves_made (h := h)] at k
    obtain ⟨y, k, j⟩ := mem_map.1 k
    exact ⟨y.2.1, j ▸ k⟩
  · replace u := mem_filterMap.1 u; obtain ⟨m, u, k⟩ := u
    cases m <;> cases k
    refine ⟨wide _ (mem_of_mem_filter (asks ▸ mem_queried u)), ?_⟩
    obtain ⟨pre, m, post, rfl, -, ⟨_, -, ⟨⟩⟩ | k⟩ := step u
    unfold Step.move at k; split at k <;> cases k
    refine mem_append.2 ((mem_append.1 (walk_append.1 w).2.1.1).imp_right fun k => ?_)
    replace k := mem_flatMap.1 k; obtain ⟨s, v, k⟩ := k
    cases s <;> try cases k; done
    cases mem_singleton.1 k; exact word (back (mem_append_left _ v) rfl)
end Program
end Readable
