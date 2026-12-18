-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A text that is honest for all values of the words has a prover without them. -/
import Direct.HonestBlindPlay
import Direct.HonestText
import Direct.BlindJoin
import Direct.VeilsSteps
noncomputable section
namespace Readable
open KL List Function Direct Rig Program
variable {B : Start} {P : Program} {h : Hidden} {l : List Step} {ts : List Toss} {cfg : Config} {z : KL.State} {Y : Play}
theorem moves_news : (movesFrom h l ts).flatMap (·.news) <+~ l.flatMap (·.writes) ++ allMade ts := subperm_iff_count.2 fun i => by
  fun_induction movesFrom h l ts <;> simp_all [KL.Move.news, Step.writes, allMade, Toss.move, ghostLeaf, count_cons] <;> omega
theorem moves_rounds : Readable.draws l ≤ ts.length → rounds (movesFrom h l ts) = Readable.draws l := by
  fun_induction movesFrom h l ts <;> simp_all [Readable.draws, Step.isDraw, rounds, Toss.move]
theorem moves_mem {x} : Readable.draws l ≤ ts.length → x ∈ l → ¬x.isDraw → x.move ∈ movesFrom h l ts := by
  fun_induction movesFrom h l ts <;> simp_all +contextual [Readable.draws, Step.isDraw, Step.move, or_imp]
theorem moves_stay {d} : movesFrom h (l.filter (·.stays d)) ts = (movesFrom h l ts).filter (undimmed (· ∈ d)) := by
  fun_induction movesFrom h l ts <;> simp only [filter_cons, Step.stays, undimmed, Toss.move, filter_nil, if_true, decide_not] at * <;> (try split) <;> simp only [movesFrom, Toss.move, *] <;> rfl
theorem shows_news (m : KL.Move) : showsOf m <+ m.news := by unfold showsOf; split <;> simp [KL.Move.news, ghostLeaf]
theorem Program.Tidy.ordered (t : P.Tidy B) (b : Begins cfg B P z) (last : h.last.map (·.1) <+ [14]) (is : Y.moves = P.moves h ∧ Y.start = z.shown) (sized : Y.Sized)
    {Y' : Play} (formed : Y'.Formed) (same : Y.kept = Y'.kept ∧ Y'.start ⊆ Y.start) (commits : ∀ f n rows, .commit f n rows ∈ Y.moves → .commit f n rows ∈ Y'.moves)
    (lent : B.oracles.map (·.1) ⊆ Y.kept.map (·.id)) (copy : ∀ w ∈ Y.kept, ∀ id z, (id, .answers w.id z) ∈ Y.covers → id ∈ Y.start ∧ z ∈ Y.start ∨
      .send id [1, w.rows - 1] ∈ Y.moves ∧ ∀ h z, clip [1, w.rows - 1] (w.answers h z) = w.answers h z) : Y.Ordered := by
  obtain ⟨l, e, w, d, -⟩ := t.moved b last
  obtain ⟨f, off⟩ := t.fresh b
  have sub : Y.moves.flatMap (·.news) <+~ P.lines.flatMap (·.writes) ++ allMade P.tosses ++ [14] := by
    rw [is.1, Program.moves, flatMap_append]
    exact moves_news.append (show _ <+ [14] by simpa [pickMoves, flatMap_map, KL.Move.news, ghostLeaf, ← map_eq_flatMap] using last).subperm
  have news : (Y.moves.flatMap (·.news)).Nodup := let ⟨_, p, s⟩ := sub; p.nodup_iff.1 (f.sublist s)
  have at' {a m c} (u : Y.moves = a ++ m :: c) (n : ¬m matches .draw ..) : ∃ pre x, Step.Ok z.shown B.oracles P.tosses pre x ∧ m = x.move ∧
      seenBy z.shown P.tosses pre ⊆ Y.shows a ∧ rounds a = Readable.draws pre ∧ ∀ y ∈ pre, ¬y.isDraw → y.move ∈ a := by
    obtain ⟨pre, x, post, rfl, rfl, ⟨_, -, rfl⟩ | k⟩ := moves_split (e ▸ is.1 ▸ u); · cases n rfl
    have le := (Nat.le_add_right ..).trans (draws_append.symm.trans d).le
    exact ⟨pre, x, (walk_append.1 w).2.1, k, by rw [Play.shows, is.2]; exact moves_shows le, moves_rounds le, fun _ => moves_mem le⟩
  refine ⟨⟨⟨fun m a m' b i u v => ?_, fun w a n rows m => formed.fresh w (same.1 ▸ a) n rows (commits _ _ _ m), fun _ _ _ _ _ u => ?_, fun _ _ _ _ u => ?_⟩, sized,
    same.2 formed.domain, same.1 ▸ formed.kept⟩, fun a m c u => ?_, fun _ _ _ _ _ u => ?_, fun _ _ _ _ _ _ _ _ u => ?_, copy⟩
  · by_contra ne
    have : Std.Symm (List.Disjoint on KL.Move.news) := ⟨fun _ _ => List.Disjoint.symm⟩
    exact (nodup_flatMap.1 news).2.forall a b ne u v
  pick_goal 3
  · rw [u, flatMap_append, flatMap_cons] at news sub
    exact ⟨news.of_append_right.of_append_left.sublist (shows_news m), fun i k n => have k := mem_append_left _ ((shows_news m).subset k)
      (mem_append.1 n).elim (fun n => off i (sub.subset (mem_append_right _ k)) (b.clean.1 i (is.2 ▸ n)).1)
        fun n => (nodup_append.1 news).2.2 i ((Sublist.flatMap_right _ fun m _ => shows_news m).subset n) i k rfl⟩
  all_goals obtain ⟨pre, x, ok, k, seen, r, mem⟩ := at' u nofun; unfold Step.move at k; split at k <;> cases k
  · exact Subset.trans ok.1 seen
  · rw [Step.Ok] at ok; exacts [Subset.trans (of_decide_eq_true (Option.isSome_ite.1 ok).2.2) seen, by assumption]
  · exact fun k m => r ▸ (ok.2.1.1 k m).resolve_right nofun
  · obtain ⟨o, _, m, -⟩ := ok
    refine ⟨seen (mem_append_right _ (mem_map_of_mem (f := (·.1)) m)), (mem_append.1 o).imp (lent <| mem_map_of_mem (f := (·.1)) ·) fun o => ?_⟩
    obtain ⟨y, a, o⟩ := mem_flatMap.1 o
    cases y <;> first | exact (by cases mem_singleton.1 o; exact ⟨_, _, mem _ a nofun⟩) | cases o
theorem Direct.Play.Sized.up {Q : Play} {d} (s : Y.Sized) (moves : Y.moves = Q.moves.filter (undimmed d)) (same : Q.kept = Y.kept ∧ Q.covers = Y.covers) (start : Y.start ⊆ Q.start) : Q.Sized := by
  have sub {m} (u : m ∈ Y.moves) : m ∈ Q.moves := mem_of_mem_filter (moves ▸ u)
  refine ⟨same.2 ▸ s.apart, fun ⟨i, c⟩ m => (s.covers _ (same.2 ▸ m)).imp_right fun k => ?_, fun a id _ b e => ?_⟩
  · cases c; exacts [k.imp fun _ => .imp_left sub, k.imp fun _ => sub, k.imp fun _ => sub, k.imp (same.1 ▸ ·) (.imp fun _ => sub), k.imp fun _ => .imp fun _ => .imp_left sub,
      k.imp (.imp fun _ => .imp_right sub) fun k a _ b e => cons_subset_cons _ (filter_sublist.flatMap _).subset
        (k (a.filter (undimmed d)) _ _ (by rw [moves, e, filter_append]; rfl))]
  · rw [same.2]
    exact (s.sends (a.filter (undimmed d)) id _ _ (by rw [moves, e, filter_append]; rfl)).imp fun _ => .imp_right fun k f z u => (k f z u).imp
      (fun n => mem_append.2 ((mem_append.1 n).imp (start ·) ((filter_sublist.flatMap _).subset ·))) fun k v n rows c m => k v n rows c (moves ▸ mem_filter.2 ⟨m, rfl⟩)
theorem Program.Worded.moves (w : P.Worded B) (apart : ∀ q ∈ B.oracles, q.1 ≠ indexWord) : P.blinded.moves h = (P.moves h).filter (undimmed (· ∈ resting P.steps)) := by
  rw [Program.moves, Program.moves, filter_append, ← moves_stay, (w.blind.tidy w.tidy checks_read).lines apart, w.tidy.lines apart, filter_append, filter_flatMap,
    filter_eq_self.2 fun x m => ?_, (filter_eq_self (l := pickMoves _)).2 (forall_mem_map.2 fun _ _ => rfl)]
  · refine congrArg (movesFrom h <| _ ++ ·) ?_ ▸ rfl
    rw [flatMap_congr (g := fun x => if x.stays (resting P.steps) then opened P.indexShape.1 P.indexShape.2 x else []) fun x m => ?_]
    · show _ = flatMap (opened P.indexShape.1 P.indexShape.2) (filter (·.stays (resting P.steps)) P.steps)
      generalize resting _ = d; induction P.steps with | nil => rfl | cons x l ih => rw [filter_cons, flatMap_cons, ih]; split <;> rfl
    obtain ⟨-, a⟩ | ⟨_, _, _, _, _, rfl⟩ := opened_cases x; · rw [a]; exact filter_cons
    simp [opened, Step.stays, w.off (.inl ⟨_, m, nofun, .head _⟩), w.off (i := indexColumns) (.inr (by unfold Numbered; decide))]
  · have := front_off w.tidy x (mem_append_left _ m)
    cases x <;> first | rfl | exact decide_eq_true (this _ (mem_append_right _ (.head _)))
/-- What rests on neither words nor messages follows from the strings and the start. -/
theorem Direct.Play.calm {R : ℕ → Prop} (k : Y.Formed) {x y : Scene} (fx : Y.Fits x) (fy : Y.Fits y) (raw : x.raw = y.raw) (start : ∀ i ∈ Y.start, R i → x.τ i = y.τ i)
    (closed : ∀ m ∈ Y.moves, ∀ i ∈ showsOf m, R i → match m with
      | .define _ _ body => ∀ j ∈ KL.ids body, R j | .ghost (.is _ g) => ∀ j ∈ g.ids, R j | .draw .. => True | _ => False) (i) (u : R i) : x.τ i = y.τ i := by
  have (a : List KL.Move) : a <+: Y.moves → ∀ i ∈ Y.shows a, R i → x.τ i = y.τ i := by
    induction a using reverseRecOn with
    | nil => simpa [Play.shows] using start
    | append_singleton a m ih =>
      intro pre i u r
      replace ih := ih ((prefix_append ..).trans pre)
      obtain ⟨b, e⟩ := pre; rw [append_assoc, singleton_append] at e
      have mem : m ∈ Y.moves := e ▸ by simp
      refine (Play.shows_snoc.1 u).elim (ih i · r) fun u => ?_
      have := closed m mem i u r
      split at this
      · cases mem_singleton.1 u
        rw [fx.defined _ _ _ mem, fy.defined _ _ _ mem, show x.ρ = y.ρ by unfold Scene.ρ; rw [raw]]
        exact bodyVal_leaves fun j v => ih j (k.defined _ _ _ _ _ e.symm v) (this j v)
      · cases mem_singleton.1 u
        rw [fx.ghosts _ _ mem, fy.ghosts _ _ mem]; exact ghost_leaves fun j v => ih j (k.ghosts _ _ _ _ e.symm v) (this j v)
      · obtain ⟨q, v, rfl⟩ := mem_map.1 u; rw [(fx.draws _ _ _ _ _ _ e.symm).2 q v, (fy.draws _ _ _ _ _ _ e.symm).2 q v, raw]
      · cases this
  exact (em _).elim (this _ prefix_rfl i · u) fun n => (fx.hidden i n).trans (fy.hidden i n).symm
theorem Program.Tidy.source (t : P.Tidy B) (apart : ∀ q ∈ B.oracles, q.1 ≠ indexWord) {m} (u : m ∈ P.moves h) : (m matches .draw .. | .ghost (.shaped ..)) ∨
    (∃ x ∈ P.steps, m = x.move) ∨ ∃ id vs body, m = .define id vs body ∧
      ((∀ j ∈ KL.ids body, j ∉ P.steps.flatMap (·.writes) ∧ j ≠ wordsNumber) ∨ ∃ f M s i r, .query id f M s i r ∈ P.steps) := by
  rcases mem_append.1 u with u | u; swap; · obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact .inl rfl
  obtain ⟨_, x, _, e, -, ⟨_, -, rfl⟩ | rfl⟩ := moves_split (append_of_mem u).choose_spec.choose_spec; · exact .inl rfl
  have n := t.new; have free := @t.free; have l := forall_mem_map.2 t.listed.2
  rcases mem_append.1 (t.lines apart ▸ e ▸ mem_append_right _ (.head _) : x ∈ _ ++ _) with u | u
  · have := all_eq_true.1 t.head.1 x u; cases x <;> cases this
    refine .inr (.inr ⟨_, _, _, rfl, .inl fun j v => ⟨fun c => ?_, fun c => front_off t _ (mem_append_left _ u) j (mem_append_left _ v) (c ▸ words_rest)⟩⟩)
    obtain ⟨a, b, e⟩ := append_of_mem u
    have := (walk_append.1 (e ▸ t.head.2.2 :)).2.1.uses v
    have w : j ∈ P.written := mem_append_left _ (mem_append_right _ (flatMap_append ▸ mem_append_right _ c))
    have a₁ := l j; have a₂ := n.2 j w; have a₃ m := (@free j m).1 w
    have a₄ m := (nodup_append.1 (append_assoc .. ▸ flatMap_append ▸ n.1.of_append_left :)).2.2 j m j c rfl
    have a₅ : j ∈ a.flatMap (·.writes) → j ∈ P.definitions.flatMap (·.writes) ∨ j ∈ [indexRows, indexWord, indexAns] := fun c =>
      (mem_append.1 (t.head.2.1 ▸ e ▸ flatMap_append ▸ mem_append_left _ c)).imp_right (by cases P.index; exacts [nofun, id])
    clear * - this a₁ a₂ a₃ a₄ a₅
    simp only [Program.base, madeBy, mem_append, mem_cons, Numbered, IsListed, nil_append, take_nil, flatMap_nil, map_nil, not_mem_nil, dom] at *; grind
  obtain ⟨y, v, u⟩ := mem_flatMap.1 u
  obtain ⟨-, a⟩ | ⟨_, M, _, _, _, rfl⟩ := opened_cases y; · cases mem_singleton.1 (a .. ▸ u); exact .inr (.inl ⟨_, v, rfl⟩)
  obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := u; swap; · exact .inr (.inr ⟨_, _, _, rfl, .inr ⟨_, _, _, _, _, v⟩⟩)
  obtain ⟨a, b, e⟩ := append_of_mem v; obtain ⟨-, _, c, -⟩ := (walk_append.1 (e ▸ t.walk :)).2.1
  have c : M ∈ _ := mem_map_of_mem (f := (·.1)) (madeBy_all c); have := n.2 M (mem_append_right _ c)
  refine .inr (.inr ⟨_, _, _, rfl, .inl (forall_mem_cons.2 ⟨⟨fun k => (nodup_append.1 n.1).2.2 M (by simp only [flatMap_append, mem_append]; tauto) M c rfl, by rintro rfl; revert this; unfold Numbered; decide⟩,
    forall_mem_singleton.2 ⟨fun k => (@free indexWord (by simp)).1 (by simp only [written, flatMap_append, mem_append]; tauto), by decide⟩⟩)⟩)
theorem move_eq {x : Step} {m} : m = x.move → match m with
    | .send id s => x = .send id s | .query id f M s i r => x = .query id f M s.top i.top r.top | .define id vs body => x = .define id vs body
    | .ghost (.is id g) => x = .ghost id g | .draw .. => False | _ => True := by fun_cases Step.move x <;> rintro rfl <;> trivial
/-- **The test gives that bare messages are open.** -/
theorem Program.Worded.open {first right valid serves} (w : P.Worded B) (test : Menu.opens P ∧ Menu.noted P.record) (r : P.Recorded) (apart : ∀ q ∈ B.oracles, q.1 ≠ indexWord) (k : Y.Formed) {start}
    (is : Y.moves = P.moves h ∧ Y.start = wordsNumber :: start ∧ Y.covers = first ++ P.covers.toList) (early : ∀ id, (id, .bare) ∉ first)
    (drawn : P.drawn.map (·.1) ⊆ start) {T : Partial Y right valid serves} (v : T.Vouches (P.drawn.map (·.1)) P.record.vouched) : Darkened.Open T start := by
  intro x y g g' a b raw same id c
  have noted := all_eq_true.1 test.2; obtain ⟨no, test⟩ := of_decide_eq_true test.1; replace test := all_eq_true.1 test
  obtain ⟨roots, closed⟩ := reachable_closed (roots := P.record.vouched.flatMap (·.read.flatten.map (·.id))) w.blind.order
  generalize Prod.fst (reachable ..) = R at no test roots closed
  have calm := Play.calm (R := fun i => (i ∈ R ∨ i ∉ P.steps.flatMap (·.writes)) ∧ i ≠ wordsNumber) k a.1 b.1 raw
    (fun i u r => same i ((mem_cons.1 (is.2.1 ▸ u)).resolve_left r.2)) fun m u i s r => by
      have lit j (e : j ∈ R) : (j ∈ R ∨ j ∉ P.steps.flatMap (·.writes)) ∧ j ≠ wordsNumber := ⟨.inl e, fun n => no (n ▸ e)⟩
      have read {x} (e : x ∈ P.steps) (n : i ∈ x.writes) := r.1.resolve_right (· (mem_flatMap.2 ⟨x, e, n⟩))
      obtain u | ⟨x, u, e⟩ | ⟨_, _, _, rfl, u | ⟨_, _, _, _, _, u⟩⟩ := w.tidy.source apart (is.1 ▸ u)
      · split at u; exacts [trivial, (nomatch s), nomatch u]
      · have := move_eq e; clear e; unfold showsOf at s
        split at s <;> first | subst this | cases this | cases s
        exacts [of_decide_eq_true (test _ u) (mem_singleton.1 s ▸ read u s), of_decide_eq_true (test _ u) (mem_singleton.1 s ▸ read u s),
          fun j n => lit j (closed _ u nofun i s (read u s) j n), fun j n => lit j (closed _ u nofun i s (read u s) j n)]
      exacts [fun j n => ⟨.inr (u j n).1, (u j n).2⟩, (of_decide_eq_true (test _ u) (mem_singleton.1 s ▸ read u s)).elim]
  obtain ⟨s, m⟩ := (k.covers _ c).2
  obtain u | ⟨_, u, e⟩ | ⟨_, _, _, ⟨⟩, -⟩ := w.tidy.source apart (is.1 ▸ m); · cases u
  cases move_eq e
  obtain ⟨one, said⟩ := of_decide_eq_true (noted (.send id s) (mem_reverse.1 (by rw [r.said]; exact mem_filter.2 ⟨u, rfl⟩)))
    (mem_filterMap.2 ⟨(id, .bare), mem_reverse.1 (by rw [r.covers]; exact (mem_append.1 (is.2.2 ▸ c)).resolve_left (early id)), rfl⟩)
  obtain ⟨n, rfl⟩ := length_eq_one_iff.1 one
  obtain ⟨q, u', s₁⟩ := mem_flatMap.1 said; obtain ⟨⟨_, _⟩, s₂, ⟨⟩⟩ := mem_map.1 s₁
  rw [← a.1.sent _ _ m, ← b.1.sent _ _ m]
  refine clip_congr ?_
  rintro _ (_ | ⟨le, ⟨⟩⟩)
  exact v x g y g' a b (fun i u => same i (drawn u)) q u' (fun l n => have := roots _ (mem_flatMap.2 ⟨q, u', mem_map_of_mem n⟩)
    calm _ ⟨.inl this, fun e => no (e ▸ this)⟩) _ s₂ _ (Nat.lt_succ_of_le le)

theorem clean_worded {ms τ w} : (Y.worded ms).clean (update τ wordsNumber w) = update (Y.clean τ) wordsNumber w := by
  rw [Play.clean, Play.clean, update_comm (by decide)]
  exact congrArg (update · _ _) (funext fun i => by by_cases e : i = wordsNumber <;> simp [Play.cut, Play.worded, e])
variable {X : Given} {share : ℕ} {first wit whom} {ms : List KL.Move}
theorem Direct.Published.worded {τ} (p : Published P.blinded X Y τ) (t : P.Tidy B) (w) : Published P (X.worded share) (Y.worded ms) (update τ wordsNumber w) := by
  obtain ⟨⟨S, a, o⟩, e⟩ := p; obtain ⟨b, c, d, f⟩ := o.given
  have off {i} (u : i ∈ P.base) : update S.start wordsNumber w i = S.start i := update_of_ne (by rintro rfl; exact (t.rests words_rest).1 (by simp [u])) ..
  exact ⟨⟨S.withWords share w, by rw [clean_worded, ← a]; rfl, @Program.Opened.mk _ _ (S.withWords share w) o.gen ⟨congrArg ({ · with share }) b, c, (congrArg (insert _) d).trans (by ext; simp [Given.worded]), f⟩ o.fits
    (fun q m => (off (mem_append_left _ (mem_map_of_mem m))).trans (o.drawn q m)) (fun q m => (off (mem_append_right _ (mem_map_of_mem m))).trans (o.listed q m)) o.errors o.rows⟩,
    fun x m l u => (congrFun (if_congr (mem_cons.trans (or_iff_right (by decide))) rfl rfl) l).trans (e x m l u)⟩
variable (words : Leaves (ZMod prime) → Direct.Values)
/-- **The prover of a class's program.** -/
def Program.Spoken.blinded {R : Rig} {wit₀ whom₀} (z : P.Spoken (X.worded share) R.P first wit whom) (plain : X.Bound) (w : P.Worded B) (opens : Menu.opens P ∧ Menu.noted P.record)
    (right : ∀ σ l, wit₀ σ l → wit (update σ wordsNumber (words l)) l) (serves : ∀ σ g a, whom₀ σ g a → whom (update σ wordsNumber (words g.leaves)) g a) :
    P.blinded.Voiced X first wit₀ whom₀ R B := ⟨plain, fun d => (z.recorded (.tail _ d)).blinded, (fun say => ∃ h, (z.at (P.moves h)).NamedWith words say), by
  rintro D h goal ok formed - old begins starts shown is own kept early _ _ _ test _ cov ⟨last, new, lent, given, special⟩
  let Q := R.P.worded (P.moves h)
  have apart := (w.blind.tidy w.tidy checks_read).off begins
  have moves : R.P.moves = Q.moves.filter _ := is.1.trans (w.moves apart)
  have sub {m} (u : m ∈ R.P.moves) : m ∈ Q.moves := mem_of_mem_filter (moves ▸ u)
  have down {m} (u : m ∈ Q.moves) (l : undimmed (· ∈ resting P.steps) m := by rfl) : m ∈ R.P.moves := moves ▸ mem_filter.2 ⟨u, l⟩
  have seen {i} (m : i ∈ X.shown) : i ∈ R.P.start := ok.play.1 ▸ begins.shown.1 (mem_append_left _ (shown.1 m))
  have copy id f p (c : (id, .answers f p) ∈ R.P.covers) : [id, p] ⊆ R.P.start ∨ ∃ s, .send id s ∈ R.P.moves ∧ ∀ v ∈ R.P.kept, f = v.id → s = [1, v.rows - 1] := by
    obtain ⟨-, -, _, -, ⟨⟨⟩⟩ | ⟨s, u, -⟩⟩ := cov.2.2.1 _ (mem_answers.2 c); · exact .inl fun _ m => seen (given m)
    replace u := mem_sends.1 (mem_of_lookup u); obtain ⟨_, _, e⟩ := append_of_mem u
    refine .inr ⟨s, u, fun v m n => ?_⟩
    obtain ⟨how, k⟩ := Option.isSome_iff_exists.1 ((ok.special _ _ _ _ e).1.2 ⟨v, m, p, n ▸ c⟩)
    exact Option.some.inj (((ok.special _ _ _ _ e).2 how k).2.1.symm.trans (special _ (mem_of_lookup k) v m))
  have b : Begins R.cfg B.worded P { R.start.z with fixed := R.start.z.fixed ++ [(wordsNumber, [])], shown := wordsNumber :: R.start.z.shown } :=
    ⟨begins.now, ⟨cons_subset_cons _ begins.shown.1, fun e => subset_cons_of_subset _ (begins.shown.2 e)⟩, ⟨forall_mem_cons.2 ⟨⟨by simp [State.ids], fun u => new (begins.clean.2 u)⟩,
      fun i u => (begins.clean.1 i u).imp_left (map_subset _ (subset_append_left ..) ·)⟩, fun i u => map_subset _ (subset_append_left ..) (begins.clean.2 u)⟩,
      fun q u => (begins.oracles q u).imp_right fun e => by rw [lookup_append, e]; rfl,
      fun i u => (mem_append.1 (map_append ▸ show i ∈ map _ (_ ++ _) from u)).elim (begins.old i) fun u => .inr (by cases mem_singleton.1 u; unfold Numbered; decide), begins.brought⟩
  have ordered : Q.Ordered := w.tidy.ordered b last ⟨rfl, congrArg _ ok.play.1⟩ (formed.toSized.up moves ⟨rfl, rfl⟩ (subset_cons_self ..)) formed ⟨rfl, subset_cons_self ..⟩
    (fun _ _ _ => (down ·)) lent fun v u id p c => (copy _ _ _ c).imp (fun c => ⟨.tail _ (c (.head _)), .tail _ (c (.tail _ (.head _)))⟩)
      fun ⟨_, a, b⟩ => ⟨b v u rfl ▸ sub a, fun _ _ => by rw [← (kept v u).2]; unfold Rows.answers Rows.shape; split; exacts [by rw [mul_comm]; exact clip_clip .., clip_clip ..]⟩
  have dark i (u : i ∈ resting P.steps) : i = wordsNumber ∨ ∃ vs body, .define i vs body ∈ Q.moves := (Program.rests u).imp_right <| .imp fun _ => .imp fun _ u =>
    mem_append_left _ (moves_mem (x := .define ..) (w.tidy.walks b).2.2.le (w.tidy.lines apart ▸ mem_append_right _ (mem_flatMap.2 ⟨_, u, .head _⟩)) nofun)
  have light i (u : i ∈ R.P.shows R.P.moves) (n : i ∈ resting P.steps) : False := by
    have new' {m} (c : m ∈ Q.moves) (d : i ∈ showsOf m) (e : i ∈ Q.start) := let ⟨_, _, v⟩ := append_of_mem c; (ordered.new _ _ _ v).2 i d (mem_append_left _ e)
    obtain u | u := mem_append.1 u
    · exact (dark i n).elim (fun e => new (e ▸ (begins.clean.1 i (ok.play.1 ▸ u)).1)) fun ⟨_, _, c⟩ => new' c (.head _) (.tail _ u)
    obtain ⟨m, c, d⟩ := mem_flatMap.1 u
    refine (dark i n).elim (fun e => new' (sub c) d (e ▸ .head _)) fun ⟨_, _, e⟩ => ?_
    cases ordered.once _ (sub c) _ e i ((shows_news _).subset d) (.head _)
    have := (mem_filter.1 (moves ▸ c)).2; simp [undimmed, n] at this
  have split := Rig.Ok.split ok begins.now.2 is.2.1
  have k : Darkened Q R.P wordsNumber (· ∈ resting P.steps) := ⟨ordered, formed, moves, fun _ => mem_cons, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨decide_eq_true words_rest, fun i u n => light i u (of_decide_eq_true n)⟩, fun c m i u n => w.blind.roots i (checks_read c (by
      rw [Readable.split, partition_eq_filter_filter, Prod.mk.injEq] at split; rw [split.1, split.2] at m
      exact (mem_append.1 m).elim mem_of_mem_filter mem_of_mem_filter) u) (of_decide_eq_true n), fun _ _ M _ _ _ m n => by
        obtain u | ⟨_, u, e⟩ | ⟨_, _, _, ⟨⟩, -⟩ := w.tidy.source apart (sub m); · cases u
        cases move_eq e; exact w.blind.steps _ u M (.tail _ (.head _)) (of_decide_eq_true n), fun id f p c => by
      simp only [decide_eq_true_eq]
      exact ⟨light _ (mem_append.2 ((copy _ _ _ c).imp (· (.head _)) fun ⟨_, a, _⟩ => mem_flatMap.2 ⟨_, a, .head _⟩)), (mem_append.1 (is.2.2 ▸ c)).elim
        (fun c => by obtain ⟨_, -, _, a, -, ⟨⟩⟩ := early _ c; exact light _ (mem_append_left _ (seen a))) fun c => w.blind.roots _ (mem_append_right _ (mem_filterMap.2 ⟨_, c, rfl⟩))⟩⟩
  have a := ok.apart (c := Transcript.script { X.parameters with choices := z.choices }) (last := Transcript.script { X.parameters with choices := z.choices }) kept
    (fun q m => let ⟨w, a, z, b, c, d⟩ := early q m; ⟨w, a, z, seen b, seen c, d⟩) nofun ⟨rfl, rfl, rfl, rfl, rfl⟩
  have owned {n} : ownNumber n ∉ resting P.steps := w.off (.inr (by unfold ownNumber wordsNumber Numbered KL.mask; split <;> omega))
  obtain ⟨T, vouches, named⟩ := (z.at (P.moves h)).partly ordered.toFormed w.tidy (forall_mem_cons.2 ⟨by unfold Numbered; decide, old⟩) b
    ⟨.tail _ starts.first.2.2.2, forall_mem_cons.2 ⟨fun _ _ e => owned (e ▸ words_rest), fun i m => (starts.fixed i (by simp [m])).2⟩⟩
    ⟨cons_subset_cons _ shown.1, shown.2.1, fun m => shown.2.2 ((mem_cons.1 m).resolve_left (by decide))⟩ ⟨rfl, split, is.2.2⟩ (congrArg _ ok.play.1) own
    ⟨_, fun i u v => let ⟨_, _, e⟩ := own i u; a.own i u (k.down v (by simpa [e] using owned)), fun _ _ _ _ _ _ m => a.positions _ _ _ _ _ _ (down m), a.shared, a.kept,
      fun q m => (a.first q m).imp (fun n s u => n s (down u)) fun ⟨w, a, z, b, c, d⟩ => ⟨w, a, z, .tail _ b, .tail _ c, d⟩, a.late, a.empty⟩
    (fun id f z m => by obtain ⟨_, -, _, b, c, ⟨⟩⟩ := early _ m; simp [b, c, Given.worded]) test cov fun _ _ _ _ _ _ => (down ·)
  have o := w.open opens (z.recorded (.tail _ starts.first.2.2.2)) apart ordered.toFormed ⟨rfl, rfl, is.2.2⟩ (fun _ m => by obtain ⟨_, -, _, -, -, ⟨⟩⟩ := early _ m)
    (fun _ m => ok.play.1 ▸ begins.shown.1 (mem_append_right _ (mem_append_left _ m))) vouches
  let U := (k.prover (words := words) o fun _ _ e => by unfold Ready Direct.Published Play.clean; rw [cut_congr e]; exact ⟨rfl, rfl⟩).total formed
  refine ⟨{ U with complete x g fx fol v l := ((U.complete x g fx fol ⟨v.1.worded w.tidy _, clean_worded ▸ right _ _ v.2⟩ l).imp_right
    fun k a s => k a (by rw [clean_worded]; exact serves _ _ _ s)) }, h, T.say, named, fun x g fx fol r => ?_⟩
  replace fol : R.P.Follows (k.say T words) x g := fol.congr fun _ => if_pos r
  have u := k.lifts (w := words g.leaves) fx; have ran := k.ran o fx fol r
  refine ⟨_, ran.1, ran.2.1, ran.2.2, u.2.1, fun i n => u.2.2.2 i (by simpa), fun q m => (if_pos r).trans ((em ((q.1, Covered.bare) ∈ R.P.covers)).elim (fun c => ?_) fun c => show k.say T words _ x g = _ by rw [Darkened.say, if_neg c])⟩
  obtain ⟨s, n⟩ := (formed.covers _ c).2
  exact (formed.said fol n c nofun).symm.trans ((u.2.2.2 _ (k.covered c trivial)).symm.trans (ordered.said ran.2.1 (sub n) c nofun))⟩
end Readable
