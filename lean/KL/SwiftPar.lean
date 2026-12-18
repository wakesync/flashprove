-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SwiftPar.lean: the sides of a run, each in a task of its own. -/
import KL.SwiftOk
namespace KL
open scoped NNRat
def Move.lane : Move → Option ℕ | .assert d .. | .pay d _ | .claim d .. | .merge d .. => some d | _ => none
def Move.joins : Move → Bool | .choose .. => true | _ => false
namespace Swift
variable (cfg : Config)
def blank : Lane := ⟨[], [], [], 0, {}, {}⟩
def only (x : Swift) (d : ℕ) (t : List (ℕ × ℚ≥0)) : Swift := { x with lanes := x.lanes.mapIdx fun i s => if i = d then s else blank, tossed := t }
/-- The moves of side d, and those of no side. -/
def work (d n : ℕ) : List Move → Swift → Option Swift
  | [], x => some x
  | m :: ms, x => if m.lane.any fun i => i ≠ d ∧ i < n then work d n ms x else match x.step cfg m with | none => none | some y => work d n ms y
def sums : List (ℕ × ℚ≥0) → List (List (ℕ × ℚ≥0)) → List (ℕ × ℚ≥0)
  | [], _ => []
  | q :: l, ws => (q.1, q.2 + (ws.map fun w => (w.headD q).2 - q.2).sum) :: sums l (ws.map (·.tail))
/-- Up to the first choice side by side, and then in turn. -/
def par (ms : List Move) (x : Swift) : Except ℕ Swift := if x.lanes.length = 1 then run cfg ms 0 x else let n := x.lanes.length; let (pre, post) := ms.span (!·.joins)
  let tasks := (List.range n).map fun d => Task.spawn (fun _ => (work cfg d n pre (x.only d [])).map fun w => (w.lanes.getD d blank, w.tossed)) .dedicated
  match work cfg n n pre (x.only n []), tasks.mapM (·.get) with
  | some y, some ws => run cfg post 0 { y with lanes := ws.map (·.1), tossed := sums y.tossed (ws.map (·.2)) ++ x.tossed }
  | _, _ => .error 0
variable {cfg}
theorem run_append {a b : List Move} {x y n k z} (h : run cfg a n x = .ok y) (g : run cfg b k y = .ok z) : run cfg (a ++ b) n x = .ok z := by
  have any {b : List Move} {y k k'} (g : run cfg b k y = .ok z) : run cfg b k' y = .ok z := by
    induction b generalizing y k k' with
    | nil => exact g
    | cons m b ih => unfold run at g ⊢; revert g; split; exacts [nofun, ih]
  induction a generalizing x n with
  | nil => cases h; exact any g
  | cons m a ih => rw [List.cons_append]; unfold run at h ⊢; revert h; split; exacts [nofun, ih]
theorem only_get (x : Swift) (d t) : (x.only d t).lanes[d]? = x.lanes[d]? := by simp [only]
theorem only_set (x : Swift) (d e t s) : only { x with lanes := x.lanes.set e s } d t = if e = d then { x.only d t with lanes := (x.only d t).lanes.set e s } else x.only d t := by
  split <;> simp only [only, mk.injEq, true_and, and_true] <;> refine List.ext_getElem (by simp) fun i _ _ => ?_ <;> simp only [List.getElem_mapIdx, List.getElem_set] <;> grind
theorem only_degrees (x : Swift) (d t) : (x.only d t).degrees cfg = (x.live.map (maxDeg x.now ·.terms 0)).sum + (x.lanes[d]?.map (burden cfg x.now)).getD 0 := by
  have (l : List Lane) (k d) : ((l.mapIdx fun i s => if i + k = d + k then s else blank).map (burden cfg x.now)).sum = (l[d]?.map (burden cfg x.now)).getD 0 ∧
      ((l.mapIdx fun i s => if i + k + 1 = k then s else blank).map (burden cfg x.now)).sum = 0 := by
    refine ⟨?_, List.sum_eq_zero fun _ m => by obtain ⟨_, m', rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 m'; rw [if_neg (by omega)]; rfl⟩
    induction l generalizing k d with
    | nil => rfl
    | cons s l ih =>
      rw [List.mapIdx_cons, List.map_cons, List.sum_cons]
      cases d with
      | zero => rw [if_pos rfl, List.sum_eq_zero fun _ m => by obtain ⟨_, m', rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 m'; rw [if_neg (by omega)]; rfl]; rfl
      | succ d => rw [if_neg (by omega), List.getElem?_cons_succ, ← ih (k + 1) d]; simp only [Nat.add_right_comm _ 1 k, Nat.add_assoc]; exact Nat.zero_add _
  exact congrArg (_ + ·) (this x.lanes 0 d).1
/-- One move: if the task of its side, or every task, takes it, so does the run. -/
theorem only_step {x : Swift} {m} (join : ¬m.joins) {t : ℕ → List (ℕ × ℚ≥0)} {w : ℕ → Swift} (inside : ∀ i ∈ m.lane, i < x.lanes.length)
    (h : ∀ d ≤ x.lanes.length, if m.lane.any (· ≠ d) then w d = x.only d (t d) else (x.only d (t d)).step cfg m = some (w d)) :
    ∃ y, ∃ t' : ℕ → List (ℕ × ℚ≥0), x.step cfg m = some y ∧ y.lanes.length = x.lanes.length ∧ (∀ d ≤ x.lanes.length, w d = y.only d (t' d)) ∧
      ∀ old, x.tossed = sums (t x.lanes.length) ((List.range x.lanes.length).map t) ++ old → y.tossed = sums (t' x.lanes.length) ((List.range x.lanes.length).map t') ++ old := by
  have side {i} {f : Lane → Option Lane} (lane : m.lane = some i) (e : ∀ L t v, let u := { x with lanes := L, tossed := t }; u.step cfg m = some v ↔ (u.lanes[i]?.bind f).map (fun s => { u with lanes := u.lanes.set i s }) = some v) :
      ∃ y, x.step cfg m = some y ∧ y.lanes.length = x.lanes.length ∧ (∀ d ≤ x.lanes.length, w d = y.only d (t d)) ∧ y.tossed = x.tossed := by
    have := h i (inside i lane).le
    simp only [lane, Option.any_some, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false] at this
    replace this := (e _ _ _).1 this
    rw [show (List.mapIdx _ _)[i]? = _ from only_get x i (t i), Option.map_eq_some_iff] at this
    obtain ⟨s, a, b⟩ := this
    refine ⟨_, (e x.lanes x.tossed _).2 (Option.map_eq_some_iff.2 ⟨s, a, rfl⟩), by simp, fun d le => ?_, rfl⟩
    rw [only_set]; split
    · subst d; exact b.symm
    · simpa [lane, *] using h d le
  have plain (lane : m.lane = none) (e : ∀ L u, step cfg { x with lanes := L, tossed := u } m = (x.step cfg m).map fun y => { y with lanes := L, tossed := u }) (same : ∀ y ∈ x.step cfg m, y.lanes = x.lanes ∧ y.tossed = x.tossed) :
      ∃ y, x.step cfg m = some y ∧ y.lanes.length = x.lanes.length ∧ (∀ d ≤ x.lanes.length, w d = y.only d (t d)) ∧ y.tossed = x.tossed := by
    replace h d (le : d ≤ x.lanes.length) := Option.map_eq_some_iff.1 ((e _ _).symm.trans (by have := h d le; simp only [lane, Option.any_none, Bool.false_eq_true, if_false] at this; exact this))
    obtain ⟨y, a, -⟩ := h _ le_rfl
    exact ⟨y, a, by rw [(same y a).1], fun d le => by obtain ⟨_, b, c⟩ := h d le; cases a.symm.trans b; rw [← c, only, (same y a).1], (same y a).2⟩
  suffices (∃ y, x.step cfg m = some y ∧ y.lanes.length = x.lanes.length ∧ (∀ d ≤ x.lanes.length, w d = y.only d (t d)) ∧ y.tossed = x.tossed) ∨ _ from
    this.elim (fun ⟨y, a, b, c, d⟩ => ⟨y, t, a, b, c, fun _ e => d.trans e⟩) id
  cases m
  case draw work counts made watch =>
    right
    simp only [Move.lane, Option.any_none, Bool.false_eq_true, if_false, step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
    obtain ⟨errs, a, b, -⟩ := h _ le_rfl
    have all : x.lanes.all (·.front.all fun q => q.2 || covers x.now counts q.1) := List.all_eq_true.2 fun s m => by
      obtain ⟨d, lt, rfl⟩ := List.getElem_of_mem m
      obtain ⟨_, -, c, -⟩ := h d lt.le
      exact List.all_eq_true.1 c.2.2.2.2.2 _ (List.mem_of_getElem? ((only_get x d _).trans (List.getElem?_eq_getElem lt)))
    refine ⟨_, fun d => (work, slack * (x.only d []).degrees cfg / cfg.p + errs.sum) :: t d, ⟨errs, a, ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, all⟩, rfl⟩, by simp [know], fun d le => ?_, fun old e => ?_⟩
    · obtain ⟨_, c, -, e⟩ := h d le
      cases a.symm.trans c
      rw [← e]
      simp only [only, know, mk.injEq, true_and, and_true]
      exact ⟨List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_map, List.getElem_mapIdx]; split <;> rfl, rfl⟩
    · simp only [know, sums, List.map_map, Function.comp_def, List.headD_cons, List.tail_cons, only_degrees, List.getElem?_eq_none le_rfl, List.cons_append, ← e, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true, Option.map_none, Option.getD_none, add_zero, Nat.cast_add, mul_add, add_div, add_right_comm _ _ errs.sum, add_tsub_cancel_left]
      have (l : List Lane) : (slack * ((l.map (burden cfg x.now)).sum : ℕ) / cfg.p : ℚ≥0) = ((List.range l.length).map fun d => (slack * ((l[d]?.map (burden cfg x.now)).getD 0 : ℕ) / cfg.p : ℚ≥0)).sum := by
        induction l with
        | nil => simp
        | cons s l ih => simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, List.getElem?_cons_succ, ← ih, Nat.cast_add, mul_add, add_div]; rfl
      rw [← this, add_right_comm, ← add_div, ← mul_add, ← Nat.cast_add]; rfl
  case choose => exact absurd rfl join
  case assert i P keep => exact .inl (side (f := fun s => if x.oldAll P then _ else none) rfl fun _ _ v => by
    simp only [step, oldAll, side_eq]; split <;> [rfl; simp])
  case pay i r => exact .inl (side (f := fun s => (r.quick cfg.book x.facts).bind fun q => _) rfl fun _ _ v => by
    simp only [step, side_eq]; cases r.quick cfg.book x.facts <;> [simp; rfl])
  case claim i j y => exact .inl (side (f := fun s => if y.old x.fixed.contains then _ else none) rfl fun _ _ v => by
    simp only [step, side_eq]; split <;> [rfl; simp])
  case trust => exact .inl (plain rfl (fun _ _ => rfl) nofun)
  case merge => exact .inl (side rfl fun _ _ v => by simp only [step, side_eq]; rfl)
  case live i y stay =>
    refine .inl (plain rfl (fun L u => ?_) fun v a => ?_)
    · cases y <;> simp only [step, Option.map_bind, Function.comp_def, apply_ite (Option.map _), Option.map_some, Option.map_none] <;> rfl
    · cases y <;> simp only [step, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at a <;> casesm* _ ∧ _, ∃ _, _ <;> subst_vars <;> exact ⟨rfl, rfl⟩
  all_goals
    refine .inl (plain rfl (fun L u => ?_) fun y a => ?_)
    · simp only [step, fix, know, Option.map_bind, Function.comp_def, apply_ite (Option.map _), Option.map_map, Option.map_some, Option.map_none] <;> rfl
    · simp only [step, fix, know, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some, Option.some.injEq] at a
      try casesm* _ ∧ _, ∃ _, _
      subst_vars; exact ⟨rfl, rfl⟩
theorem work_ok {ms x t} {w : ℕ → Swift} (join : ∀ m ∈ ms, ¬m.joins) (h : ∀ d ≤ x.lanes.length, work cfg d x.lanes.length ms (x.only d (t d)) = some (w d)) (old n)
    (e : x.tossed = sums (t x.lanes.length) ((List.range x.lanes.length).map t) ++ old) : ∃ y, ∃ t' : ℕ → List (ℕ × ℚ≥0), run cfg ms n x = .ok y ∧ y.lanes.length = x.lanes.length ∧
      (∀ d ≤ x.lanes.length, w d = y.only d (t' d)) ∧ y.tossed = sums (t' x.lanes.length) ((List.range x.lanes.length).map t') ++ old := by
  induction ms generalizing x t n with
  | nil => exact ⟨x, t, rfl, rfl, fun d le => (Option.some.inj (h d le)).symm, e⟩
  | cons m ms ih =>
    have inside : ∀ i ∈ m.lane, i < x.lanes.length := fun i a => by_contra fun b => by
      have := h _ le_rfl
      rw [work, if_neg (by simp [Option.mem_def.1 a, b])] at this
      have none : (x.only x.lanes.length (t x.lanes.length)).lanes[i]? = none := by simpa [only] using b
      cases m <;> cases a <;> simp [step, side_eq, none] at this
    have each d (le : d ≤ x.lanes.length) : ∃ v, (if m.lane.any (· ≠ d) then v = x.only d (t d) else (x.only d (t d)).step cfg m = some v) ∧ work cfg d x.lanes.length ms v = some (w d) := by
      have := h d le
      rw [work, show (m.lane.any fun i => i ≠ d ∧ i < x.lanes.length) = m.lane.any (· ≠ d) by cases a : m.lane <;> simp_all] at this
      split at this
      · exact ⟨_, (if_pos ‹_›).mpr rfl, this⟩
      · revert this; split; exacts [nofun, fun y => ⟨_, (if_neg ‹_›).mpr ‹_›, y⟩]
    have : Nonempty Swift := ⟨x⟩
    choose! v a b using each
    obtain ⟨y, t', c, len, d, f⟩ := only_step (join m (.head _)) inside a
    obtain ⟨z, t'', g⟩ := ih (x := y) (t := t') (fun m a => join m (.tail _ a)) (fun k le => by rw [len] at le ⊢; exact d k le ▸ b k le) (n + 1) (len ▸ f old e)
    exact ⟨z, t'', by rw [run, c]; exact g.1, len ▸ g.2⟩
theorem mapM_forall₂ {α β : Type} {g : α → Option β} : ∀ {l us}, l.mapM g = some us → List.Forall₂ (g · = some ·) l us
  | [], _, h => by cases h; exact .nil
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, x, _, y, rfl⟩ := h; exact .cons x (mapM_forall₂ y)
/-- **The run side by side is the run.** -/
theorem par_ok {ms x y} (h : par cfg ms x = .ok y) : run cfg ms 0 x = .ok y := by
  simp only [par, List.span_eq_takeWhile_dropWhile, Task.spawn] at h
  split at h; · exact h
  split at h; swap; · cases h
  rename_i main ws a b
  have each d (le : d ≤ x.lanes.length) : ∃ v, work cfg d x.lanes.length (ms.takeWhile (!·.joins)) (x.only d []) = some v ∧ (d = x.lanes.length → v = main) ∧
      (d < x.lanes.length → ws[d]? = some (v.lanes.getD d blank, v.tossed)) := by
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨main, a, fun _ => rfl, fun k => absurd k (lt_irrefl _)⟩
    · have := (List.forall₂_iff_get.1 (mapM_forall₂ b)).2 d (by simpa) (by have := (mapM_forall₂ b).length_eq; simp at this; omega)
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, Option.map_eq_some_iff] at this
      obtain ⟨v, c, e⟩ := this
      exact ⟨v, c, fun k => absurd k lt.ne, fun _ => e ▸ List.getElem?_eq_getElem _⟩
  have : Nonempty Swift := ⟨x⟩
  choose! v c d e using each
  obtain ⟨z, t, r, len, f, g⟩ := work_ok (t := fun _ => []) (fun m a => by simpa using List.mem_takeWhile_imp (p := fun m : Move => !m.joins) a) c x.tossed 0 rfl
  rw [← List.takeWhile_append_dropWhile (p := (!·.joins)) (l := ms)]
  refine run_append r (.trans (congrArg _ ?_) h)
  have long : ws.length = x.lanes.length := by simpa using (mapM_forall₂ b).length_eq.symm
  have all : ws = (List.range x.lanes.length).map fun k => (z.lanes.getD k blank, t k) := List.ext_getElem? fun k => by
    by_cases lt : k < x.lanes.length
    · rw [e k lt.le lt, f k lt.le]; simp [lt, List.getD_eq_getElem?_getD, only_get]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using lt)]
  rw [← d _ le_rfl rfl, f _ le_rfl, all]
  simp only [only, List.map_map, Function.comp_def, ← g]
  have : (List.range x.lanes.length).map (z.lanes.getD · blank) = z.lanes := List.ext_getElem (by rw [List.length_map, List.length_range, len]) fun k _ a => by simp [a]
  rw [this]
end Swift
end KL
