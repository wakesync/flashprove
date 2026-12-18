-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One-time proofs and batches run as plans need it, and the batch that no mode runs. -/
import Direct.HonestPlanWalk
import KL.GuardSound
namespace Readable.Direct
open KL Function

/-- Numbers leave room for the plan's own, tosses make no matrix, and the verifier can compute the ghosts. -/
def roomy (start wit : List ℕ) (ms : List Move) : Bool := wit.Nodup ∧ (∀ i ∈ start ++ wit, i < 2 ^ 44 ∨ i % 8 = 0) ∧ ms.all fun m =>
  (∀ i ∈ m.news, 13 ≤ i ∧ (i < 2 ^ 44 ∨ i % 8 = 0)) ∧ (match m with
    | .draw _ _ made _ => made.all (!·.2.2 matches .matrix ..) | .ghost (.is _ g) => g.plain | _ => true : Bool)
/-- The message ans has this shape, and follows the points z. -/
def follows (ans z : ℕ) (shape : List ℕ) : Bool → List Move → Bool
  | _, [] => true
  | seen, m :: l => (∀ q ∈ m.takes, q.1 = ans → seen ∧ (m matches .send ..) ∧ q.2 = some shape) ∧ follows ans z shape (seen ∨ z ∈ showsOf m) l
/-- **The test of a one-time proof**: the tie's answers are the only ones that are sent of the kept words. -/
def onceRuns (S : Programs) (ms : List Move) (covers : List (ℕ × Covered)) (wit : List ℕ) : Bool := let t := S.offline false
  roomy (S.start false).ids wit ms ∧ follows t.ans t.z [1, S.rows - 1] false ms ∧ (width t.ans = 16 ∧ lateIn covers = []) ∧
    (answersIn covers).filter (·.2.1 ∈ [KL.given, KL.copy]) = [(t.ans, KL.copy, t.z)]
noncomputable instance {covers ms} : Decidable (Lately covers ms) := Classical.dec _
/-- **The test of a batch**: none are. -/
noncomputable def batchRuns (S : Pair) (ms : List Move) (covers : List (ℕ × Covered)) (wit : List ℕ) : Bool :=
  (roomy S.begin.ids wit ms ∧ Lately covers ms) ∧ ∀ q ∈ answersIn covers, q.2.1 ∉ [KL.given, guardWord]

theorem mem_answersIn {covers id f z} : (id, f, z) ∈ answersIn covers ↔ (id, .answers f z) ∈ covers :=
  List.mem_filterMap.trans ⟨fun ⟨⟨_, c⟩, m, e⟩ => by cases c <;> cases e; exact m, fun m => ⟨_, m, rfl⟩⟩
theorem follows_at {ans z shape m b} : ∀ {a seen}, follows ans z shape seen (a ++ m :: b) → ∀ q ∈ m.takes, q.1 = ans →
    (seen ∨ z ∈ a.flatMap showsOf) ∧ (m matches .send ..) ∧ q.2 = some shape
  | [], _, h => fun q u v => ((of_decide_eq_true h).1 q u v).imp_left .inl
  | _ :: _, _, h => fun q u v => (follows_at (of_decide_eq_true h).2 q u v).imp_left fun x => by simpa [or_assoc] using x
theorem run_tidy {cfg y} : ∀ {b : List Move} {z}, run cfg b z = some y → Tidy cfg z → Tidy cfg y ∧ y.ids ⊆ z.ids ++ b.flatMap (·.news)
  | [], _, e, t => Option.some.inj e ▸ ⟨t, by simp⟩
  | m :: b, z, e, t => by
    obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e
    have s := step_cases s
    exact (run_tidy e (t.steps s)).imp_right fun k i u => by simpa [s.news.1, or_left_comm] using k u
/-- What both kinds share. -/
theorem Rig.common {R : Rig} {goal checks} (left : R.start.left = trusting R.P.moves goal checks) (ran : run R.cfg R.start.left R.start.z = some R.fin)
    (final : R.fin.final R.cfg) (tidy : Tidy R.cfg R.start.z) (test : roomy R.start.z.ids (R.wit.map (·.1)) R.P.moves) (low : ∀ q ∈ R.start.made, q.1 < 13) :
    (∀ c ∈ R.fin.checks, ids c.terms ⊆ R.fin.ids) ∧ (∀ id g, .ghost (.is id g) ∈ R.P.moves → Few g.val) ∧
    (∀ d ∈ drawsOf R.P.moves, ∀ q ∈ d.2, ¬q.2.2 matches .matrix ..) ∧ (∀ i ∈ R.fin.ids ++ R.start.made.map (·.1) ++ R.wit.map (·.1), i < 2 ^ 44 ∨ i % 8 = 0) ∧
    ∀ m ∈ R.P.moves, ∀ i ∈ m.news, 13 ≤ i := by
  obtain ⟨-, small, each⟩ := of_decide_eq_true test
  replace each m u := of_decide_eq_true (List.all_eq_true.1 each m u)
  obtain ⟨t, sub⟩ := run_tidy ran tidy
  refine ⟨fun c m i u => (List.mem_append.1 ((final.2.2 c m).2.2 u)).elim (fun x => (t.shown i x).1) (t.own ·), fun id g m => ?_, fun d m q u => ?_, fun i u => ?_,
    fun m u i v => ((each m u).1 i v).1⟩
  · exact .ghost (each _ m).2
  · obtain ⟨x, n, e⟩ := List.mem_filterMap.1 m
    cases x <;> cases e
    simpa using List.all_eq_true.1 (each _ n).2 q u
  · rcases List.mem_append.1 u with u | u; swap; · exact small i (List.mem_append_right _ u)
    rcases List.mem_append.1 u with u | u; swap; · obtain ⟨q, m, rfl⟩ := List.mem_map.1 u; exact .inl ((low q m).trans (by decide))
    refine (List.mem_append.1 (sub u)).elim (small i <| List.mem_append_left _ ·) fun u => ?_
    rw [left, trusting, List.flatMap_append, show List.flatMap _ [_, _] = [] from rfl, List.append_nil] at u
    obtain ⟨m, x, y⟩ := List.mem_flatMap.1 u
    exact ((each m x).1 i y).2

variable {ms : List Move} {covers : List (ℕ × Covered)} {wit : List (ℕ × List ℕ)} {goal vow mine : Props} {checks : List Claim}
theorem onceRig_ok {S : Programs} (yes : S.accepts) (modulus : S.modulus = prime) (left : (S.offline false).moves = trusting ms goal checks)
    (plain : ms.all (·.plain)) (shown : ms.flatMap showsOf ⊆ (S.last false (S.offline false).moves).shown) (test : onceRuns S ms covers (wit.map (·.1))) :
    (onceRig S ms covers wit vow).Ok := by
  obtain ⟨room, after, ⟨wide, early⟩, only⟩ := of_decide_eq_true test
  obtain ⟨z, e, final⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true ((of_decide_eq_true yes).2.2.2.2.2 false).2.2.1).1
  have fin : (onceRig S ms covers wit vow).fin = z := congrArg (Option.getD · _) e
  have ran := e.trans (congrArg some fin.symm)
  have final := fin ▸ (of_decide_eq_true final).1
  have tidy := Programs.tidy yes false
  obtain ⟨c1, c2, c3, c4, c5⟩ := Rig.common (R := onceRig S ms covers wit vow) left ran final tidy room (by simp [onceRig, Plans.start]; decide)
  have only {q} : q ∈ answersIn covers ∧ q.2.1 ∈ [KL.given, KL.copy] ↔ q = ((S.offline false).ans, KL.copy, (S.offline false).z) := by rw [← List.mem_singleton, ← only]; simp
  refine ⟨modulus, ⟨_, _, left⟩, plain, ran, ⟨final, c1⟩, tidy, rfl, ⟨rfl, rfl, rfl, rfl⟩, List.append_subset.2 ⟨(Rig.run_keeps ran).2.1, shown⟩,
    ⟨.head _, by simp [onceRig, Plans.start, Programs.start], by simp [onceRig, Programs.start], fun m => absurd ((Programs.apart yes false).1 _ m).1 (by decide)⟩,
    List.subset_append_right .., by simp [onceRig, Plans.start, Programs.start], c2, c3, c4, ⟨by simp [onceRig, Plans.start], (of_decide_eq_true room).1, fun q m => ⟨?_, fun x u v => ?_⟩⟩,
    ⟨by simp +contextual [onceRig, Plans.start, Programs.start, or_imp, comp_def], by simp [onceRig, Plans.start]⟩, fun a id shape b cut => ⟨?_, fun how m => ?_⟩, fun f n rows m => ?_,
    show Lately covers ms by simp [Lately, primesIn, early]⟩
  · rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> nofun
  · have := c5 x u _ v
    rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> exact absurd this (by dsimp only; decide)
  · have := c5 _ (cut ▸ List.mem_append_right _ (.head _)) id (.head _)
    refine ⟨fun x => ⟨_, .tail _ (.head _), (S.offline false).z, .tail _ (mem_answersIn.1 (only.2 ?_).1)⟩, fun ⟨w, u, z, v⟩ => ?_⟩
    · simpa [onceRig, keptRows] using x
    replace v := (List.mem_cons.1 v).resolve_left fun e => absurd (this.trans_eq (Prod.mk.inj e).1) (by decide)
    have := only.1 ⟨mem_answersIn.2 v, List.mem_map_of_mem (f := (·.id)) u⟩
    simp [onceRig, (Prod.mk.inj this).1]
  · obtain ⟨rfl, rfl⟩ : id = (S.offline false).ans ∧ how = S.answering (S.offline false).z := by simpa [onceRig] using mem_of_lookup m
    rw [show ms = _ from cut] at after
    obtain ⟨seen, -, ⟨⟩⟩ := follows_at after (_, _) rfl rfl
    have seen : (S.offline false).z ∈ a.flatMap showsOf := seen.resolve_left nofun
    refine ⟨wide, ?_⟩
    unfold Programs.answering; dsimp only; split <;>
      simp [How.shape, How.ok, How.reads, KL.tops, closedIn, names, ids, Head.names, Head.ids, Term.free, Term.vars, varsOf, Aff.vars, shift, var, Rig.shownAt, onceRig, Plans.start, seen, -List.mem_flatMap]
  · have := c5 _ m f (.head _)
    obtain ⟨a, b, cut⟩ := List.append_of_mem m
    rw [show ms = _ from cut] at after
    have ne : f ≠ (S.offline false).ans := fun x => Bool.false_ne_true (follows_at after (_, _) rfl x).2.1
    exact ⟨by simp [onceRig, List.lookup, beq_false_of_ne ne], by simp [onceRig, keptRows, KL.given, KL.copy]; omega⟩
theorem batchRig_ok {S : Pair} {maskKen maskOf} (yes : S.passes) (modulus : S.modulus = prime) (left : S.online false = trusting ms goal checks)
    (plain : ms.all (·.plain)) (shown : ms.flatMap showsOf ⊆ (S.final false).shown) (test : batchRuns S ms covers (wit.map (·.1))) :
    (batchRig S ms covers wit vow mine maskKen maskOf).Ok := by
  obtain ⟨⟨room, late⟩, none⟩ := of_decide_eq_true test
  obtain ⟨ran, final, -⟩ := Pair.ran yes false
  have tidy := Pair.tidy yes
  obtain ⟨c1, c2, c3, c4, c5⟩ := Rig.common (R := batchRig S ms covers wit vow mine maskKen maskOf) left ran final tidy room (by simp [batchRig, PairPlans.begin])
  refine ⟨modulus, ⟨_, _, left⟩, plain, ran, ⟨final, c1⟩, tidy, rfl, ⟨rfl, rfl, rfl, rfl⟩, List.append_subset.2 ⟨(Rig.run_keeps ran).2.1, shown⟩,
    ⟨by simp [batchRig, PairPlans.begin, Pair.begin, Programs.start], by simp [batchRig, PairPlans.begin, Pair.begin, Programs.start], by simp [batchRig, Pair.begin, Programs.start],
      fun m => absurd (Pair.big yes (List.mem_append_left _ m)) (by decide)⟩,
    fun _ m => List.mem_append_right _ (List.mem_append_right _ m), by simp [batchRig, PairPlans.begin, Pair.begin, Programs.start], c2, c3, c4,
    ⟨by simp [batchRig, PairPlans.begin], (of_decide_eq_true room).1, List.forall_mem_singleton.2 ⟨nofun, fun x u v => absurd (c5 x u _ v) (by decide)⟩⟩,
    ⟨by simp +contextual [batchRig, PairPlans.begin, Pair.begin, Plans.start, Programs.start, or_imp, comp_def], by simp [batchRig, PairPlans.begin, Plans.start]⟩,
    fun a id shape b cut => ⟨⟨nofun, fun ⟨w, u, z, v⟩ => absurd (List.mem_map_of_mem (f := (·.id)) u) (none _ (mem_answersIn.2 v))⟩, nofun⟩, fun f n rows m => ⟨rfl, ?_⟩, late⟩
  have := c5 _ m f (.head _)
  simp [batchRig, keptRows, Programs.word, Pair.other, KL.given, guardWord]; omega

/-- **The idle batch** of a side with one rule meets the batch half of the kernel's yes. -/
theorem idle_ok {S : Programs} {H : Plans} {rule} (one : S.once.rules = [rule]) : let S' := S.alone; let H' := H.alone 1
    asked (S'.online false) KL.given = 0 ∧ H'.view.masked (S'.cfg true) (S'.last true (S'.online false)) S'.maskShape ∧ H'.determined S' true ∧ ∀ second : Bool,
      (H'.plan true second 0).hopes = [] ∧ (H'.plan true false 0).sameMask (H'.plan true second 0) ∧ (∀ d, .hope d ∉ (H'.plan true second 0).acts) ∧
      ∃ h ∈ H'.last S' true second 0, h.complete (S'.cfg true) ∧ h.look.hides S' true H'.view := by
  intro S' H'
  obtain ⟨z, ran, checks, fixed, shown⟩ : ∃ z, run (S'.cfg true) (S'.online false) (S'.start true) = some z ∧ z.checks = [zero (leaf mask [])] ∧
      z.fixed = (S'.start true).fixed ∧ z.shown = [dom, givenAns, givenZ] := by
    simp [S', run, step, Programs.alone, one, Programs.start, Programs.part, Programs.cfg, State.onSide, State.ids, Rule.apply, when, Part.book, Props.add, Props.ids, Props.names,
      Props.reid, Props.without, Props.sub, reidBy, Debt.ids, Debt.names, Debt.reid, Claim.reid, Term.reid, Word.reid, Word.ids, Programs.word, State.checks, zero, KL.one, leaf,
      ids, names, Head.ids, Head.names, Head.reid, Programs.past, equal, Programs.codeAt]
  have last : S'.last true (S'.online false) = z := congrArg (Option.getD · _) ran
  have mine : (zero (leaf mask [])).shared (S'.cfg true) = false := rfl
  refine ⟨rfl, decide_eq_true ⟨@decide_eq_true _ (_) (.inr fun p _ σ ρ k => k _ (by rw [last, checks]; exact .head _)), nofun, .nil, rfl⟩,
    decide_eq_true ⟨.inl (decide_eq_true (show (S'.last true (S'.online false)).shown ⊆ _ by rw [last, shown]; simp)), nofun, rfl⟩,
    fun second => ⟨rfl, rfl, by simp [H', Plans.alone, Plans.plan], ?_⟩⟩
  obtain ⟨x, s1, ran⟩ := Option.bind_eq_some_iff.1 ran
  obtain ⟨y, s2, ran⟩ := Option.bind_eq_some_iff.1 ran
  obtain ⟨_, s3, ⟨⟩⟩ := Option.bind_eq_some_iff.1 ran
  have next {h : KL.Mind} {m l u} (e : h.left = m :: l) (s : step (S'.cfg true) h.z m = some u) (a : m.news = []) (b : m.takes = none) (owed plan) :
      ∃ g, h.step (S'.cfg true) owed plan H'.slots H'.size (.next false 0) = some g ∧ g.left = l ∧ g.z = u := by simp [KL.Mind.step, e, s, a, b]
  obtain ⟨g1, e1, l1, rfl⟩ := next (h := Plans.start S' true second) rfl s1 rfl rfl (H'.owed S' true 0) (H'.plan true second 0)
  obtain ⟨g2, e2, l2, rfl⟩ := next l1 s2 rfl rfl (H'.owed S' true 0) (H'.plan true second 0)
  obtain ⟨g3, e3, l3, rfl⟩ := next l2 s3 rfl rfl (H'.owed S' true 0) (H'.plan true second 0)
  have e4 : g3.derive (S'.cfg true) (H'.owed S' true 0) (H'.plan true second 0) true .seal = some ⟨[zero (leaf mask [])], []⟩ :=
    if_pos ⟨rfl, .head _, ⟨nofun, nofun⟩, fixed ▸ rfl, nofun⟩
  refine ⟨{ g3 with mine := Props.add ⟨[zero (leaf mask [])], []⟩ g3.mine }, ?_, by simp [KL.Mind.complete, KL.Mind.holds, Props.add, l3, checks, mine], rfl⟩
  rw [Option.mem_def, Plans.last, show (H'.plan true second 0).acts = [.next false 0, .next false 0, .next false 0, .know true .seal] from rfl]
  simp only [List.foldlM_cons, e1, e2, e3, Option.bind_eq_bind, Option.bind_some]
  rw [KL.Mind.step, e4, Option.bind_some, if_pos ⟨show [mask] ⊆ _ by simp [KL.Mind.ids, State.ids, fixed, Programs.start], nofun⟩]; rfl
end Readable.Direct
