-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The moves of a finished program render the last script of its run. -/
import Direct.Finished
import Direct.HonestRenders
import KL.Draws
noncomputable section
namespace Readable
open KL List Direct
/-- A move that only names a hidden array. -/
def Silent (m : Move) : Prop := ∃ f, m = .ghost f ∧ ¬f matches .is ..
def Step.As : Step → Move → Prop
  | .draw, m => (m matches .draw ..)
  | .send id shape, m => m = .send id shape
  | .commit id n rows _, m => m = .commit id n rows
  | .query id f M s i r, m => m = .query id f M ⟨s, 0⟩ ⟨i, 1⟩ ⟨r, 2⟩
  | .define id vs body, m => m = .define id vs body
  | .ghost id g, m => m = .ghost (.is id g) ∨ ¬g.plain ∧ Silent m
def speaks (m : Move) : Bool := m matches .send .. | .commit .. | .query ..
def madeOf : Move → Option (List (ℕ × ℕ × Made)) | .draw _ _ made _ => some made | _ => none
/-- A move for each step, and silent ones behind. -/
def MovesOf (l : List Step) (ts : List Toss) (ms : List Move) : Prop := ∃ body tail, ms = body ++ tail ∧ Forall₂ Step.As l body ∧
  (∀ m ∈ tail, Silent m) ∧ body.filterMap madeOf = ts.map (·.made.toList)
variable {l : List Step} {ts : List Toss} {ms a b : List Move} {m : Move} {x : Step} {n rows : ℕ} {f : KL.Name → KL.Name}
theorem exists_right {α β : Type} {R : α → β → Prop} {l m} (h : Forall₂ R l m) : ∀ x ∈ l, ∃ y ∈ m, R x y := by
  induction h with
  | nil => nofun
  | cons a _ ih => exact forall_mem_cons.2 ⟨⟨_, .head _, a⟩, fun x u => (ih x u).imp fun _ => .imp_left (.tail _)⟩
theorem MovesOf.cut (h : MovesOf l ts ms) (e : ms = a ++ m :: b) (loud : ¬Silent m) : ∃ p x q, l = p ++ x :: q ∧ Forall₂ Step.As p a ∧ x.As m := by
  obtain ⟨body, tail, rfl, all, quiet, -⟩ := h
  induction all generalizing a with
  | nil => exact absurd (quiet m (by simp [show tail = _ from e])) loud
  | cons u _ ih =>
    cases a <;> obtain ⟨rfl, e'⟩ := cons.inj e
    · exact ⟨[], _, _, rfl, .nil, u⟩
    · obtain ⟨p, x, q, rfl, v, w⟩ := ih e'; exact ⟨_ :: p, x, q, rfl, .cons u v, w⟩
theorem MovesOf.start {p q} (h : MovesOf (p ++ q) ts ms) : ∃ a, a <+: ms ∧ Forall₂ Step.As p a := by
  obtain ⟨body, tail, rfl, all, -⟩ := h
  exact ⟨_, (take_prefix p.length _).trans (prefix_append ..), by simpa using forall₂_take p.length all⟩
theorem draws_as (h : Forall₂ Step.As l a) : Direct.draws l = rounds a := by
  induction h with
  | nil => rfl
  | @cons x m _ _ u _ ih =>
    simp only [Direct.draws, rounds, countP_cons] at ih ⊢; rw [ih]; congr 1
    cases x <;> first | (cases u; rfl) | (obtain rfl | ⟨-, _, rfl, -⟩ := u <;> rfl) | (cases m <;> first | rfl | cases u)
theorem cut_draw {y} : ∀ {ms : List Move} {r}, (ms.filterMap madeOf)[r]? = some y → ∃ a w c watch b, ms = a ++ .draw w c y watch :: b ∧ rounds a = r
  | m :: ms, r, h => by
    cases m
    case draw =>
      cases r; · cases h; exact ⟨[], _, _, _, _, rfl, rfl⟩
      obtain ⟨a, _, _, _, _, rfl, rfl⟩ := cut_draw (ms := ms) h; exact ⟨_ :: a, _, _, _, _, rfl, countP_cons_of_pos rfl⟩
    all_goals obtain ⟨a, _, _, _, _, rfl, rfl⟩ := cut_draw (ms := ms) h; exact ⟨_ :: a, _, _, _, _, rfl, rfl⟩
theorem AllMoved.at {π} {t : Toss} : ∀ {ts ts' : List Toss} {now r : ℕ}, AllMoved π now ts ts' → ts[r]? = some t → ∃ t' ∈ ts'[r]?, t.Moved (π (now + r)) t'
  | _ :: _, _ :: _, _, 0, h, e => by cases e; exact ⟨_, rfl, h.1⟩
  | _ :: _, _ :: _, _, r + 1, h, e => by simpa [add_assoc, add_comm 1] using h.2.at (r := r) e
/-- What a step becomes. -/
def Step.final (f : KL.Name → KL.Name) (n rows : ℕ) (x : Step) : List Step := Readable.opened n rows (x.renamed f)
theorem final_cases (x : Step) : x.final f n rows = [x.renamed f] ∨
    ∃ id M s i r a b c d, x = .query id indexWord M s i r ∧ x.final f n rows = [.define indexColumns a b, .define id c d] := by
  cases x <;> try exact .inl rfl
  rename_i o _ _ _ _
  obtain rfl | e := eq_or_ne o indexWord; exacts [.inr ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, .inl (opened_other e)]
theorem final_loud {y} (h : y ∈ x.final f n rows) (loud : y.loud) : y = x ∧ x.final f n rows = [x] := by
  obtain e | ⟨_, _, _, _, _, _, _, _, _, -, e⟩ := final_cases (f := f) (n := n) (rows := rows) x <;> rw [e] at h ⊢ <;> simp at h
  · subst h; cases x <;> first | exact ⟨rfl, rfl⟩ | cases loud
  · rcases h with rfl | rfl <;> cases loud
theorem final_cut {q} (loud : x.loud) : ∀ {l : List Step} {p}, l.flatMap (Step.final f n rows) = p ++ x :: q →
    ∃ u v, l = u ++ x :: v ∧ p = u.flatMap (Step.final f n rows)
  | [], _, h => by simp at h
  | y :: l, p, h => by
    replace h := append_eq_append_iff.1 (flatMap_cons.symm.trans h); obtain ⟨k, rfl, h⟩ | ⟨_ | ⟨z, k⟩, e, h⟩ := h
    · obtain ⟨u, v, rfl, rfl⟩ := final_cut loud h; exact ⟨y :: u, v, rfl, rfl⟩
    · obtain ⟨u, v, rfl, w⟩ := final_cut (p := []) loud h.symm; exact ⟨y :: u, v, rfl, by rw [flatMap_cons, ← w, e]; simp⟩
    · cases (cons.inj h).1
      obtain ⟨rfl, one⟩ := final_loud (e ▸ mem_append_right _ (.head _)) loud
      exact ⟨[], l, rfl, by rw [one] at e; cases p <;> simp_all⟩
theorem draws_final : Direct.draws (l.filter Step.loud) = Direct.draws (l.flatMap (Step.final f n rows)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [Direct.draws] at ih ⊢; rw [flatMap_cons, countP_append, ← ih]
    obtain e | ⟨_, _, _, _, _, _, _, _, _, rfl, e⟩ := final_cases (f := f) (n := n) (rows := rows) x <;> rw [e]
    · cases x <;> simp [filter_cons, Step.loud, Step.renamed, add_comm]
    · simp [filter_cons, Step.loud]
theorem shows_final (h : Forall₂ Step.As (l.flatMap (Step.final f n rows)) a) (u : x ∈ l) {i} (k : x.told = some i ∨ ∃ vs body, x = .define i vs body) :
    i ∈ a.flatMap showsOf := by
  have get y (v : y ∈ x.final f n rows) := exists_right h y (mem_flatMap.2 ⟨x, u, v⟩)
  obtain e | ⟨_, _, _, _, _, _, _, _, _, rfl, e⟩ := final_cases (f := f) (n := n) (rows := rows) x <;> rw [e] at get
  · obtain ⟨m, v, w⟩ := get _ (.head _)
    refine mem_flatMap.2 ⟨m, v, ?_⟩
    obtain k | ⟨_, _, rfl⟩ := k; swap; · cases w; exact .head _
    cases x <;> cases k <;> cases w <;> exact .head _
  · obtain ⟨m, v, rfl⟩ := get _ (.tail _ (.head _))
    obtain ⟨⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ := k; exact mem_flatMap.2 ⟨_, v, .head _⟩
theorem Opens.sized {id M s i r} : ∀ {l ts made}, Opens n rows l ts made → .query id indexWord M s i r ∈ l → i + 1 = n ∧ r + 1 = rows
  | _ :: _, _, _, h, .head _ => by simp only [Opens] at h; exact (h.1 trivial).imp_right (·.1)
  | x :: _, ts, _, h, .tail _ u => by cases x <;> cases ts <;> simp only [Opens] at h <;> first | exact h.sized u | exact h.2.sized u

variable {s : Transcript} {fed orders} {P : Program} {B : Start} {Y : Play} {first : List (ℕ × Covered)}
/-- The play of a program. -/
structure Program.Plays (P : Program) (Y : Play) (first : List (ℕ × Covered)) : Prop where
  moves : MovesOf P.lines P.tosses Y.moves
  checks : (Y.shared, Y.reads) = split Y.own P.checks
  covers : Y.covers = first ++ P.covers.toList
/-- **The finished program renders the run.** -/
theorem Transcript.renders [Setting] (o : (s.program fed orders).Orders orders) (w : ((s.program fed orders).arranged orders).Within P)
    (y : P.Tidy B) (opens : P.Opens) (h : P.Plays Y first) :
    RendersText Y s.script (moving (placesOf orders)) (s.inputs fed orders) first := by
  have lines := lines_eq y w; generalize s.inputs fed orders = inputs at lines ⊢
  have whole : P.whole = (s.script.lines inputs).map (·.renamed (moving (placesOf orders))) := by
    rw [lines, ← Program.whole_arranged, Program.whole, w.index, w.steps]; rfl
  have mv := h.moves; have sized id M t i r := opens.lines.2.sized (id := id) (M := M) (s := t) (i := i) (r := r)
  have checks : P.checks = s.checks.toList.map fun c => { c with terms := renamed (moving (placesOf orders)) c.terms } := by
    rw [w.checks, Program.arranged_eq]; rfl
  have index : P.index = if s.indexSteps.isEmpty then none else some (s.positions, s.indexSteps.toList.map (·.renamed (moving (placesOf orders)))) := by
    rw [w.index, Program.arranged_eq]; exact apply_ite (Option.map _) ..
  have moved := w.tosses ▸ o.moved
  rw [opens.lines.1, whole, flatMap_map] at mv; rw [whole] at sized
  generalize P.indexShape.1 = n, P.indexShape.2 = rows, placesOf orders = π at *
  change MovesOf (flatMap (Step.final (moving π) n rows) _) _ _ at mv
  have defs : ∀ x ∈ s.indexSteps.toList, ¬x.loud ∧ x.final (moving π) n rows matches [.define ..] := fun x u => by
    have := opens.1 _ (index.trans (if_neg (by rw [Array.isEmpty_iff]; rintro e; simp [e] at u))) _ (mem_map_of_mem u)
    cases x <;> cases this; exact ⟨nofun, rfl⟩
  have front : (∀ x ∈ s.script.front, ¬x.loud ∧ x.final (moving π) n rows matches [.define ..]) ∧ s.indexSteps.toList ⊆ s.script.front ∧
      (P.index ≠ none → ∀ i ∈ [indexWord, indexAns], ∃ vs body, .define i vs body ∈ s.script.front) := by
    have := y.index; rw [index] at this ⊢
    unfold Script.front; split
    · exact ⟨forall_mem_append.2 ⟨defs, by simp [Script.indexed, Step.loud]; exact ⟨rfl, rfl⟩⟩, subset_append_left .., fun _ => by
        simp only [forall_mem_cons]; exact ⟨⟨_, _, mem_append_right _ (.head _)⟩, ⟨_, _, mem_append_right _ (.tail _ (.head _))⟩, nofun⟩⟩
    rename_i no
    split_ifs at this ⊢ with e; · simp [Array.isEmpty_iff.1 e]
    obtain ⟨-, -, ⟨_, _, _, last⟩, -⟩ := this _ rfl
    obtain ⟨x, last', e⟩ := Option.map_eq_some_iff.1 (getLast?_map ▸ last)
    cases x <;> cases e; exact (no _ _ _ _ last').elim
  have quiet : s.script.front.filter Step.loud = [] := filter_eq_nil_iff.2 fun x u => (front.1 x u).1
  obtain ⟨rest, all, loud, sub, hand⟩ : ∃ rest, s.script.lines inputs = s.script.front ++ rest ∧ rest.filter Step.loud = s.script.loud ∧
      s.steps.toList ⊆ rest ∧ ∀ q ∈ s.delegated, rest = s.steps.toList.take q.1 ++ .define q.2.inputs.head! inputs.1 inputs.2 :: s.steps.toList.drop q.1 := by
    refine ⟨_, rfl, ?_⟩
    simp only [script, Script.loud]; cases s.delegated; · exact ⟨rfl, Subset.refl _, nofun⟩
    refine ⟨by rw [filter_append, filter_cons_of_neg (by exact Bool.false_ne_true), ← filter_append, take_append_drop], fun x u => ?_, by rintro _ ⟨⟩; rfl⟩
    rw [← take_append_drop _ s.steps.toList] at u; exact mem_append.2 ((mem_append.1 u).imp_right (.tail _))
  rw [all] at mv sized whole
  have louds : s.script.loud = (s.script.front ++ rest).filter Step.loud := by rw [filter_append, quiet, loud]; rfl
  have forth x (u : x ∈ s.script.front ++ rest) z (v : z ∈ x.final (moving π) n rows) : ∃ m ∈ Y.moves, z.As m := by
    obtain ⟨_, _, e, all, -⟩ := mv
    exact (exists_right all z (mem_flatMap.2 ⟨x, u, v⟩)).imp fun _ => .imp_left fun k => e ▸ mem_append_left _ k
  have back {l a} (k : Forall₂ Step.As (flatMap (Step.final (moving π) n rows) l) a) m (u : m ∈ a) (said : speaks m) :
      ∃ x ∈ l.filter Step.loud, x.As m := by
    obtain ⟨z, v, k⟩ := exists_right k.flip m u
    obtain ⟨x, v, v'⟩ := mem_flatMap.1 v
    have : z.loud := by cases z <;> first | rfl | (cases k; cases said) | (obtain rfl | ⟨-, _, rfl, -⟩ := k <;> cases said)
    cases (final_loud v' this).1; exact ⟨_, mem_filter.2 ⟨v, this⟩, k⟩
  have back' m (u : m ∈ Y.moves) (said : speaks m) : ∃ x ∈ s.script.loud, x.loud ∧ x.As m := by
    obtain ⟨_, _, e, all, tail, -⟩ := mv
    obtain u | u := mem_append.1 (e ▸ u); swap; · obtain ⟨_, rfl, -⟩ := tail m u; cases said
    exact louds ▸ (back all m u said).imp fun _ k => ⟨k.1, (mem_filter.1 k.1).2, k.2⟩
  have within x (u : x ∈ s.script.all) : x ∈ s.script.front ++ rest :=
    (mem_append.1 u).elim (mem_append_right _ <| sub ·) (mem_append_left _ <| front.2.1 ·)
  have value z (fits : Y.Fits z) id vs body (u : .define id vs body ∈ s.script.front ++ rest) :
      z.τ id = bodyVal z.τ (z.ρ ∘ moving π) vs [] body := by
    obtain ⟨_, v, rfl⟩ := forth _ u _ (.head _)
    exact (fits.defined _ _ _ v).trans ((Step.define id vs body).value_renamed (v := 0))
  have early {u a} (k : Forall₂ Step.As (flatMap (Step.final (moving π) n rows) u) a) (more : s.script.front ⊆ u) :
      ∀ i ∈ [indexWord, indexAns], i ∈ Y.shows Y.moves → i ∈ Y.shows a := fun i key seen => by
    by_cases none : P.index = none; swap
    · obtain ⟨_, _, v⟩ := front.2.2 none i key; exact mem_append_right _ (shows_final k (more v) (.inr ⟨_, _, rfl⟩))
    refine mem_append_left _ ((mem_append.1 seen).resolve_right fun seen => absurd (y.new.2 i ?_) (by clear * - key; revert i; unfold Numbered; decide))
    obtain ⟨body, _, e, all, tail, made⟩ := h.moves
    obtain ⟨m, v, seen⟩ := mem_flatMap.1 seen
    have silent (k : Silent m) : False := by obtain ⟨g, rfl, k⟩ := k; cases g <;> first | exact k rfl | cases seen
    replace v := (mem_append.1 (e ▸ v)).resolve_right (silent <| tail m ·)
    obtain ⟨x, v', k⟩ := exists_right all.flip m v
    simp only [Program.lines, none] at v'
    have written (k : i ∈ x.writes) : i ∈ P.written := mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨x, mem_append_right _ v', k⟩))
    cases x
    case draw =>
      cases m <;> cases k
      obtain ⟨t, c, rfl⟩ := mem_map.1 (made ▸ (mem_filterMap (f := madeOf)).2 ⟨_, v, rfl⟩)
      obtain ⟨q, d, rfl⟩ := mem_map.1 seen
      exact mem_append_right _ (mem_map.2 ⟨_, mem_flatMap.2 ⟨t, by simpa using c, mem_map_of_mem d⟩, rfl⟩)
    case ghost => cases k.resolve_right (silent ·.2); exact written seen
    all_goals cases k; first | exact written seen | cases seen
  have parts := Prod.mk.inj (h.checks.trans (partition_eq_filter_filter ..))
  constructor
  case keeps => exact fun _ => rfl
  case send =>
    refine fun id shape => ⟨fun u => ?_, fun u => ?_⟩
    · obtain ⟨x, v, c, k⟩ := back' _ u rfl; cases x <;> cases c <;> cases k; exact v
    · obtain ⟨_, v, rfl⟩ := forth _ (mem_filter.1 (louds ▸ u)).1 _ (.head _); exact v
  case commit => intro id n rows u; obtain ⟨x, v, c, k⟩ := back' _ u rfl; cases x <;> cases c <;> cases k; exact ⟨_, v⟩
  case query => intro id o M t i r u ne; obtain ⟨_, v, rfl⟩ := forth _ (mem_filter.1 (louds ▸ u)).1 _ (((opened_other ne).symm ▸ .head _ : Step.query id o M t i r ∈ Readable.opened n rows (.query id o M t i r))); exact v
  case queried => intro id o M t i r u; obtain ⟨x, v, c, k⟩ := back' _ u rfl; cases x <;> cases c <;> cases k; exact v
  case order =>
    intro a m b id shape e takes
    have said : ¬Silent m := by rintro ⟨_, rfl, -⟩; simp [Move.takes] at takes
    obtain ⟨p, x, q, cut, k, as⟩ := mv.cut e said
    have tk : x.loud ∧ x.takes = some (id, shape) := by
      cases x
      case draw => cases m <;> cases as; cases takes
      case ghost => cases as.resolve_right (said ·.2); simp [Move.takes] at takes
      all_goals cases as; cases takes <;> exact ⟨rfl, rfl⟩
    replace cut := final_cut tk.1 cut; obtain ⟨u, v, cut, rfl⟩ := cut
    refine ⟨u.filter Step.loud, x, v.filter Step.loud, by rw [louds, cut, filter_append, filter_cons_of_pos tk.1], tk.2,
      (draws_final.trans (draws_as k)).le, fun i j => ?_, early k ?_, fun d c le => mem_append_right _ (shows_final k ?_ (.inr ⟨inputs.1, inputs.2, rfl⟩))⟩
    · obtain ⟨z, j, j'⟩ := mem_filterMap.1 j; exact mem_append_right _ (shows_final k (mem_filter.1 j).1 (.inl j'))
    · obtain ⟨_, rfl, -⟩ | ⟨_ | _, c, d⟩ := append_eq_append_iff.1 cut
      exacts [subset_append_left .., by simp [c], absurd tk.1 (front.1 x (by simp [c, (cons.inj d).1])).1]
    · rw [hand d c, ← append_assoc] at cut
      obtain ⟨_ | _, rfl, g⟩ | ⟨_ | _, j, g⟩ := append_eq_append_iff.1 cut <;> cases (cons.inj g).1
      · cases tk.1
      · exact mem_append_right _ (.head _)
      · cases tk.1
      · have := congrArg (·.filter Step.loud |>.length) j
        simp only [filter_append, quiet, filter_cons_of_pos tk.1, length_append, length_cons, length_nil] at this
        change (filter _ (take _ s.steps.toList)).length ≤ _ at le; omega
  case front =>
    obtain ⟨a, c, k⟩ := MovesOf.start (flatMap_append ▸ mv)
    refine ⟨a, c, fun m u => ?_, early k (Subset.refl _)⟩
    obtain ⟨z, v, as⟩ := exists_right k.flip m u
    obtain ⟨x, v, v'⟩ := mem_flatMap.1 v
    have := (front.1 x v).2
    split at this; swap; · cases this
    rename_i e; cases mem_singleton.1 (e ▸ v'); cases as; rfl
  case handed =>
    intro d c
    rw [hand d c, append_cons, ← append_assoc, flatMap_append] at mv
    obtain ⟨a, c, k⟩ := mv.start
    refine ⟨a, c, mem_append_right _ (shows_final k (by simp) (.inr ⟨inputs.1, inputs.2, rfl⟩)), fun m u said => ?_⟩
    obtain ⟨x, v, as⟩ := back k m u (by cases m <;> first | rfl | cases said)
    rw [filter_append, quiet, filter_append, filter_cons_of_neg (by exact Bool.false_ne_true), filter_nil, append_nil, nil_append] at v
    have := (mem_filter.1 v).2
    cases x <;> cases this
    · cases m <;> cases as; cases said
    all_goals cases as; cases said <;> exact cons_subset.2 ⟨mem_filterMap.2 ⟨_, v, rfl⟩, nil_subset _⟩
  case defined =>
    rintro z fits id vs body (u | ⟨⟨d, c, rfl⟩, rfl⟩)
    exacts [value z fits _ _ _ (within _ u), value z fits _ _ _ (by simp [hand d c])]
  case ghosts => intro id g u plain; obtain ⟨_, v, rfl | ⟨no, -⟩⟩ := forth _ (within _ u) _ (.head _); exacts [v, absurd plain no]
  case made =>
    intro z fits r t c q u
    obtain ⟨t', c', k⟩ := moved.at (t := t.padded) (r := r) (by simp [program, show s.tosses[r]? = some t from c])
    obtain ⟨body, _, e, -, -, made⟩ := mv
    obtain ⟨a, _, _, _, b, rfl, rfl⟩ := cut_draw (made ▸ (getElem?_map.trans (congrArg (Option.map _) c')))
    rw [zero_add] at k
    exact (fits.draws a _ _ _ _ _ (e.trans (append_assoc ..))).2 _ (k.made.mem_iff.2 (mem_map_of_mem (padded_made t ▸ u)))
  case columns =>
    intro z fits id M t i r u
    replace u := (mem_filter.1 (louds ▸ u)).1
    obtain ⟨rfl, rfl⟩ := sized _ _ _ _ _ (mem_map_of_mem u)
    obtain ⟨_, v, rfl⟩ := forth _ u _ (.head _)
    obtain ⟨_, v', rfl⟩ := forth _ u _ (.tail _ (.head _))
    have c := fits.defined _ _ _ v; have d := fits.defined _ _ _ v'
    refine ⟨by rw [d]; exact clip_clip .., fun ⟨x, e⟩ _ => ?_⟩
    have hot : oneHotF (z.τ M) (t + 1) (i + 1) := fun j lt => ⟨x j % (i + 1), Nat.mod_lt _ i.succ_pos, fun k => by
      have := Nat.mod_lt (x j) i.succ_pos
      simp only [e, Made.val, Made.shape, clip]; split_ifs <;> simp_all <;> omega⟩
    erw [Public.picked_val (by simp) hot] at c
    refine d.trans (clip_congr fun l k => ?_)
    obtain ⟨_, _, _, _, rfl⟩ := In.two k
    refine .trans ?_ ((congrFun c _).trans (clip_in _ k))
    simp [sumT, Term.val, sumOver, prodF, Head.val, leaf, var, Aff.val, envAt, KL.one]
  case index =>
    intro z fits length rows body last ⟨_, a, b⟩
    have e : s.script.front = s.indexSteps.toList ++ Script.indexed s.positions length rows := by
      rw [Script.front, Array.getLast?_toList, last]; simp only [Nat.sub_add_cancel a, Nat.sub_add_cancel b]; rfl
    exact ⟨(value z fits _ _ _ (mem_append_left _ (e ▸ mem_append_right _ (.head _)))).trans (coded_eq a fun _ _ => by simp; rfl),
      (value z fits _ _ _ (mem_append_left _ (e ▸ mem_append_right _ (.tail _ (.head _))))).trans (coded_eq (n := 2) a fun _ _ => rfl)⟩
  case checks =>
    exact fun c u own => ⟨_, parts.1 ▸ mem_filter.2 ⟨checks ▸ mem_map_of_mem u, by simpa [ids_renamed] using own⟩, fun _ _ => check_renamed c⟩
  case checked =>
    intro c u
    obtain ⟨c, v, rfl⟩ := mem_map.1 (checks ▸ (mem_append.1 u).elim (fun u => (mem_filter.1 (parts.1 ▸ u)).1) fun u => (mem_filter.1 (parts.2 ▸ u)).1)
    exact ⟨c, v, fun _ _ => check_renamed c⟩
  case covers => rw [h.covers, w.covers]; rfl
end Readable
