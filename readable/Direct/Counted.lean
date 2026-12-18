-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The budgets of the text give the numbers that KL asks. -/
import Direct.Counts
import Protocol.ForProofs.Budgets
import Direct.ScopedFit
import Direct.Accepted
import KL.KlpTop
namespace Readable
open KL KL.Klv List
open scoped NNRat
variable {h : Hidden} {l : List Step} {ts : List Toss}
theorem moves_sums : draws l = ts.length → let ms := movesFrom h l ts; let s := (ts.map (·.strings)).sum
    spokenIn ms = tot l (·.moves) ∧ (ms.map Move.queries).sum = tot l (·.asks) + s ∧ effort ms + 512 * draws l = tot l (·.effort) + (ts.map fun t => 2 ^ (t.work + 9)).sum + s ∧
    asked ms KL.given = tot l (·.first) ∧ asked ms copy + asked ms guardWord = tot l (·.second) ∧ ms.filter (· matches .draw ..) = ts.map fun t => t.move (h.watch t) := by
  fun_induction movesFrom h l ts <;> intro d <;> simp only [draws, countP_cons, Step.isDraw, if_true, Bool.false_eq_true, if_false, length_cons, Nat.add_right_cancel_iff, add_zero] at *
  case case1 => cases length_eq_zero_iff.1 d.symm; simp [spokenIn, effort, asked, queried]
  case case2 => cases d
  all_goals
    rename_i ih; have := ih d
    simp [spokenIn, effort, asked, queried, Toss.move, Move.speaks, Move.queries, Move.effort, Step.counts, Counts.after, Toss.strings, filter_cons] at this ⊢
    grind
theorem ops_asks {cs now} : draws l = ts.length → (opsFrom cs l ts now).asks = tot l (·.asks) + (ts.map (·.strings)).sum := by
  fun_induction opsFrom cs l ts now <;> intro d <;> simp only [draws, countP_cons, Step.isDraw, if_true, Bool.false_eq_true, if_false, length_cons, Nat.add_right_cancel_iff, add_zero] at *
  case case1 => cases length_eq_zero_iff.1 d.symm; rfl
  case case2 => cases d
  all_goals rename_i ih; simp [Ops.asks, ih d, Step.counts, Counts.after, Toss.strings]; try omega
theorem draws_le : draws l ≤ tot l (·.moves) := by
  induction l with | nil => rfl | cons x l ih => cases x <;> simp [draws, Step.isDraw, Step.counts, Counts.after] at ih ⊢ <;> omega
theorem tally_le {a} : ∀ {l : List (ℕ × ℚ≥0)}, (∀ q ∈ l, units q ≤ a) → (tally l).1 ≤ a ∧ (tally l).2 = (l.map units).sum := by
  intro l; induction l using reverseRecOn <;> simp_all [tally, or_imp, forall_and]
theorem units_le (q : ℕ × ℚ≥0) : (units q : ℚ≥0) ≤ q.2 / 2 ^ q.1 * 2 ^ 256 + 1 := by
  rw [units, Nat.cast_succ]; refine add_le_add_left (Nat.cast_div_le.trans_eq ?_) _
  conv_rhs => rw [← q.2.num_div_den]
  push_cast; ring
theorem still_sums : ∀ {tail : List Move}, (∀ m ∈ tail, m.speaks = 0) → spokenIn tail = 0 ∧ (tail.map Move.queries).sum = 0 ∧ effort tail = 0 ∧ queried tail = [] ∧ tail.filter (· matches .draw ..) = []
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | m :: _, h => by
    have a := h m (.head _); have := still_sums fun x u => h x (.tail _ u)
    cases m <;> cases a <;> exact ⟨(zero_add _).trans this.1, (zero_add _).trans this.2.1, (zero_add _).trans this.2.2.1, this.2.2.2⟩
theorem drawn_only : ∀ ms : List Move, let D := ms.filter (· matches .draw ..); light ms = light D ∧ madeIn ms = madeIn D ∧ priced prime ms = priced prime D
  | [] => ⟨rfl, rfl, rfl⟩
  | m :: ms => by have := drawn_only ms; cases m <;> first | exact this | exact ⟨congrArg (_ && ·) this.1, congrArg (_ ++ ·) this.2.1, congrArg (_ :: ·) this.2.2⟩
/-- What the counts say of a schedule. -/
structure Measured (c : Counts) (ms : List Move) : Prop where
  sums : spokenIn ms ≤ c.moves ∧ (ms.map Move.queries).sum ≤ c.asks + c.strings + c.moves ∧ effort ms ≤ c.toil ∧ asked ms KL.given = c.first ∧ asked ms copy + asked ms guardWord = c.second
  light : light ms ∧ (madeIn ms).all fun m => match m.2.2.two with | .far g => g = 3 | _ => true
  risks : (tally (priced prime ms)).1 ≤ 2 ^ 128 ∧ (tally (priced prime ms)).2 ≤ 2 ^ 56 * c.spent + 2 ^ 96 * c.moves
namespace Program
variable {B : Start} {P : Program} (tidy : P.Tidy B) (k : P.Counted)
include tidy
theorem tot_lines : draws P.lines = draws P.steps ∧ ∀ f : Counts → ℕ, f {} = 0 → tot P.lines f ≤ tot P.steps f ∧
    ((∀ id M s i r, f (Step.query id indexWord M s i r).counts = 0) → tot P.lines f = tot P.steps f) := by
  have quiet {l : List Step} (a : l.all (· matches .define ..)) : draws l = 0 ∧ ∀ f : Counts → ℕ, f {} = 0 → tot l f = 0 := by
    induction l with | nil => simp [draws] | cons x l ih => cases x <;> simp_all [draws, Step.isDraw, Step.counts, Counts.after]
  cases e : P.index; · simp [lines, e]
  rename_i q; have a := quiet (tidy.index q e).2.1
  obtain ⟨x, y, n, rows, z, u, v⟩ : ∃ x y n rows, P.lines = q.2 ++ x :: y :: P.steps.flatMap (opened n rows) ∧ (x.counts = {} ∧ y.counts = {}) ∧ draws [x, y] = 0 := by
    rw [lines, e]; exact ⟨_, _, _, _, rfl, ⟨rfl, rfl⟩, rfl⟩
  refine ⟨by rw [z, draws_append, a.1, zero_add]; exact (draws_append (l := [x, y])).trans (by rw [v, zero_add]; exact (opened_same _).1), fun f o => ?_⟩
  simp only [z, tot_append, tot_cons, a.2 f o, u, o, zero_add]
  generalize P.steps = l; induction l with | nil => simp | cons x l ih => ?_
  rcases opened_cases x with ⟨-, w⟩ | ⟨_, _, _, _, _, rfl⟩
  · simpa [w] using ih
  · simp only [flatMap_cons, tot_append, tot_cons, show tot (opened n rows (.query _ indexWord ..)) f = f {} + (f {} + 0) from rfl, o]
    exact ⟨by omega, fun g => by rw [g, ih.2 g]⟩
include k
theorem asks_le : P.asks ≤ P.counts.asks + P.counts.strings + P.counts.moves := by
  have := k.said; have := k.strings; have := draws_le (l := P.steps); have := tidy.tossed.1; rw [asks, ops_asks this]; omega
theorem measured (cheap : ∀ t, ((h.watch t).map (·.price prime)).sum ≤ 1 / 2 ^ 161) {tail : List Move} (still : ∀ m ∈ tail, m.speaks = 0) : Measured P.counts (movesFrom h P.lines P.tosses ++ tail) := by
  obtain ⟨d, o⟩ := tot_lines tidy
  obtain ⟨a, b, c, e, f, g⟩ := moves_sums (h := h) (d.trans tidy.tossed.1)
  have said := k.said
  have few := tidy.tossed.1 ▸ said.1 ▸ draws_le (l := P.steps)
  have none := still_sums still
  obtain ⟨u, v, w⟩ := drawn_only (movesFrom h P.lines P.tosses ++ tail)
  rw [filter_append, none.2.2.2.2, append_nil, g] at u v w
  have each (t : Toss) : (units (t.work, t.risk + ((h.watch t).map (·.price prime)).sum) : ℚ≥0) ≤ (t.risk + 1 / 2 ^ 161) / 2 ^ t.work * 2 ^ 256 + 1 := (units_le _).trans (by gcongr; exact add_le_add_right (cheap t) _)
  replace w : priced prime (movesFrom h P.lines P.tosses ++ tail) = P.tosses.map fun t => (t.work, t.risk + ((h.watch t).map (·.price prime)).sum) := by
    rw [w, priced, filterMap_map, ← filterMap_eq_map]; simp [Toss.move, Fact.price, Toss.risk, Function.comp_def]
  have all := tally_le (a := 2 ^ 128) (l := priced prime (movesFrom h P.lines P.tosses ++ tail)) (w ▸ forall_mem_map.2 fun t m => by
    have y : (2 : ℚ≥0) ^ t.work ≤ 2 ^ 32 := pow_le_pow_right₀ one_le_two (tidy.tossed.2 t m).1
    have z := k.risks t m
    refine (Nat.cast_le (α := ℚ≥0)).1 ((each t).trans ?_)
    rw [div_mul_eq_mul_div, div_add_one (by positivity), div_le_iff₀ (by positivity)]
    generalize (2 : ℚ≥0) ^ t.work = W at *; rw [← NNRat.coe_le_coe] at *; push_cast at *; linarith)
  refine ⟨?_, ⟨?_, ?_⟩, all.1, ?_⟩
  · have := k.effort; have := k.strings; have := (o _ rfl : tot _ (·.moves) ≤ _ ∧ _).1; have := (o _ rfl : tot _ (·.asks) ≤ _ ∧ _).1; have := (o _ rfl : tot _ (·.effort) ≤ _ ∧ _).1
    have := (o (·.first) rfl).2 fun _ _ _ _ _ => rfl; have := (o (·.second) rfl).2 fun _ _ _ _ _ => rfl
    simp only [spokenIn, effort, asked, queried, map_append, sum_append, filterMap_append, Counts.toil] at *; simp only [none, append_nil]; omega
  · rw [u]; exact all_eq_true.2 (forall_mem_map.2 fun t m => decide_eq_true (tidy.tossed.2 t m).1)
  · rw [v]; refine all_eq_true.2 (forall_mem_flatMap.2 (forall_mem_map.2 fun t m q n => ?_))
    split; exacts [decide_eq_true (((tidy.tossed.2 t m).2.2 q n).2.2.1 _ ‹_›), rfl]
  rw [all.2, w, map_map]
  have : (((P.tosses.map (units ∘ fun t => (t.work, t.risk + ((h.watch t).map (·.price prime)).sum))).sum : ℕ) : ℚ≥0) ≤ (P.tosses.map fun t => t.risk / 2 ^ t.work).sum * 2 ^ 256 + 2 ^ 96 * P.tosses.length := by
    generalize P.tosses = ts; induction ts with | nil => simp | cons t ts ih => ?_
    have y : (1 / 2 ^ 161 : ℚ≥0) / 2 ^ t.work ≤ 1 / 2 ^ 161 := div_le_self zero_le (one_le_pow₀ one_le_two)
    have z := each t; rw [add_div] at z
    simp only [map_cons, sum_cons, length_cons, Nat.cast_add, Function.comp_apply]
    generalize (1 / 2 ^ 161 : ℚ≥0) / 2 ^ t.work = W, t.risk / 2 ^ t.work = R, (ts.map fun t => t.risk / 2 ^ t.work).sum = U, units _ = n, (ts.map (units ∘ _)).sum = m at y z ih ⊢
    rw [← NNRat.coe_le_coe] at *; push_cast at *; linarith
  have s := k.spent; have y := (Nat.cast_le (α := ℚ≥0)).2 few
  refine (Nat.cast_le (α := ℚ≥0)).1 (this.trans ?_)
  generalize (P.tosses.map fun t => t.risk / 2 ^ t.work).sum = U at s ⊢
  rw [← NNRat.coe_le_coe] at s y ⊢; push_cast at *; linarith
end Program

namespace Key
variable (K : Key) {N : Labels} {H : Hiding} {A : Asides}
/-- Points outside seldom fail. -/
def _root_.Readable.Committed.Rare (C : Committed) : Prop := let rows := C.rows + C.spare
  errSample rows (C.code C.symbols) ≤ 1 / 2 ^ 140 ∧ errOutside prime rows (C.code C.copySymbols) ≤ 1 / 2 ^ 162
structure Budgeted (H : Hiding) : Prop where
  small : K.small
  once : ∀ g, (K.side g).Sized ∧ (K.side g).Rare ∧ ∀ l, let P := (K.side g).program l; P.Counted ∧ ∃ B, P.Tidy B
  batch : (K.batch.Counted ∧ ∃ B, K.batch.Tidy B) ∧ ∀ t, H.batch.watch t = []
variable {K} (b : K.Budgeted H)
include b
theorem Budgeted.measured : (∀ g l, let c := ((K.side g).program l).counts; Measured c (K.onceSteps H g l) ∧ Measured c (K.onceMoves N H A g l)) ∧
    Measured K.batch.counts (K.batch.moves H.batch) ∧ Measured K.batch.counts (K.batchMoves N H A) := by
  have both {P : Program} {h : Hidden} {goal checks} (a : P.Counted ∧ ∃ B, P.Tidy B) (c : ∀ t, ((h.watch t).map (·.price prime)).sum ≤ 1 / 2 ^ 161) : Measured P.counts (P.moves h) ∧ Measured P.counts (trusting (P.moves h) goal checks) :=
    let ⟨k, _, t⟩ := a; have s : ∀ m ∈ pickMoves h.last, m.speaks = 0 := forall_mem_map.2 fun _ _ => rfl
    ⟨P.measured t k c s, by rw [trusting, Program.moves, append_assoc]; exact P.measured t k c (forall_mem_append.2 ⟨s, by simp [Move.speaks]⟩)⟩
  refine ⟨fun g l => both ((b.once g).2.2 l) fun t => ?_, both b.batch.1 (by simp [b.batch.2])⟩
  have := (b.once g).2.1.2; simp only [Committed.hidden]; split; swap; · simp
  exact (add_le_add this ((add_zero _).trans_le this)).trans (by norm_num)
theorem Budgeted.counted : let R := K.ready N H; (K.slim N).pair.counted (fun g l _ => ((if g then R.guard else R.model) l).1) (fun _ => R.batch.1) (1 / 2 ^ 128) perCheck := by
  obtain ⟨o, m, -⟩ := b.measured (N := N) (A := ⟨fun _ => {}, {}, [], [], []⟩)
  have s : (K.slim N).pair.sample ≤ 1 / 2 ^ 140 := max_le (b.once false).2.1.1 (b.once true).2.1.1
  have r g l := (o g l).1.risks
  have one {n : ℕ} (u : n ≤ 2 ^ 128) : ((max n n : ℕ) : ℚ≥0) / 2 ^ 256 ≤ 1 / 2 ^ 128 := by rw [max_self]; exact (div_le_div_of_nonneg_right (Nat.cast_le.2 u) zero_le).trans (by decide +kernel)
  refine decide_eq_true ⟨s.trans (by decide +kernel), ?_, ?_⟩
  · simp only [forall_mem_cons]; exact ⟨one (r false false).1, one (r false true).1, one (r true false).1, one (r true true).1, one m.risks.1, nofun⟩
  have z := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (r false false).2 (r false true).2) (r true false).2) (r true true).2) m.risks.2
  have y := of_decide_eq_true b.small; simp only [map_cons, map_nil, forall_mem_cons, sum_cons, sum_nil] at y
  simp only [larger, max_self]
  exact (add_le_add (mul_le_mul_right s 4) (div_le_div_of_nonneg_right (Nat.cast_le.2 (z.trans (show _ ≤ 23 * 2 ^ 132 - 2 ^ 120 by
    simp only [side, Committed.program, cond, if_true, Bool.false_eq_true, if_false]; omega))) zero_le)).trans (by decide +kernel)
theorem Budgeted.asks : (∀ g l, ((K.side g).program l).asks ≤ 2 ^ 45) ∧ K.batch.asks ≤ 2 ^ 45 := by
  have y := (of_decide_eq_true b.small).1; simp only [map_cons, map_nil, forall_mem_cons] at y
  obtain ⟨k, _, t⟩ := b.batch.1; have := Program.asks_le t k
  refine ⟨fun g l => ?_, by omega⟩
  obtain ⟨k, _, t⟩ := (b.once g).2.2 l; have := Program.asks_le t k
  cases g <;> cases l <;> simp only [side, Committed.program, cond, if_true, Bool.false_eq_true, if_false] at this ⊢ <;> omega
/-- **The numbers of Accepted, honest and honestLinks**, if views answer at few points of first table and copy. -/
theorem Budgeted.numbers (doors : (∀ g, (A.once g).door = .opened) ∧ A.batch.door = .opened) : let S := (K.papers N H A).pair
    S.calls ≤ 2 ^ 48 ∧ (∀ most ∈ [tier S, 2 ^ 51], S.batchEffort ≤ 4 * most ∧ 2 ^ 48 ≤ most ∧ S.sizes.batch ≤ most) ∧ (0 < S.slots ∧ S.slots ≤ 2 ^ 24) ∧
    (S.widest ≤ 2 ^ 24 ∧ S.sizes.start ≤ 2 ^ 48) ∧ (S.atLink.widest ≤ 2 ^ 24 ∧ S.atLink.sizes.start ≤ 2 ^ 48) ∧
    (∀ X : Scrolls, (∀ t ∈ [X.model, X.guard, X.link, X.guardLink], ∀ f ∈ [KL.given, copy], t.1.view.points [] f ≤ 16) → K.batches ≤ X.serves S ∧ 0 < X.spare S / Scrolls.reads S) ∧
    (∀ x, light (S.online x) ∧ ∀ g, light ((S.side g).offline x).moves ∧ light ((S.side g).link x).moves) ∧
    (madeIn (S.online false)).all fun m => match m.2.2.two with | .far g => g = 3 | _ => true := by
  obtain ⟨o, -, m⟩ := b.measured (N := N) (A := A)
  intro S
  have y := of_decide_eq_true b.small; simp only [map_cons, map_nil, forall_mem_cons, sum_cons, sum_nil, dropLast] at y
  have u := max_le_iff.1 (le_refl (max K.batch.counts.first K.batch.counts.second)); generalize max _ K.batch.counts.second = z at y u
  have n g : (K.side g).symbols ≤ 2 ^ 35 ∧ (K.side g).copySymbols ≤ 2 ^ 35 := (b.once g).1.imp (fun u => (of_decide_eq_true (of_decide_eq_true u).1).2.2) fun u => (of_decide_eq_true (of_decide_eq_true u.1).1).2.2
  have n0 := n false; have n1 := n true
  have a0 := (o false false).2.sums; have a1 := (o false true).2.sums; have a2 := (o true false).2.sums; have a3 := (o true true).2.sums; have a4 := m.sums
  have e x : (S.offline x).moves = K.onceMoves N H A false false ∧ (S.link x).moves = K.onceMoves N H A false true ∧ (S.guard.offline x).moves = K.onceMoves N H A true false ∧
      (S.guard.link x).moves = K.onceMoves N H A true true ∧ S.online x = K.batchMoves N H A ∧ S.guard.online x = K.batchMoves N H A := by cases x <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have c : S.code = K.weights.code K.weights.symbols ∧ S.guard.code = K.safeguard.code K.safeguard.symbols ∧ S.longer = K.weights.code K.weights.copySymbols ∧ S.guard.longer = K.safeguard.code K.safeguard.copySymbols ∧
      S.index.counts = K.strings.map (·.2) ∧ S.slots = K.slots ∧ S.begin.oracles = [KL.given, guardWord] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have d : S.once.door = .opened ∧ S.guard.once.door = .opened ∧ S.batch.door = .opened ∧ S.guard.batch.door = .opened := ⟨doors.1 false, doors.1 true, doors.2, doors.2⟩
  simp only [side, Committed.program, cond, if_true, Bool.false_eq_true, if_false] at n0 n1 a0 a1 a2 a3
  refine ⟨?_, ?_, ?_, ?_, ?_, fun X few => ?_, fun x => ⟨(e x).2.2.2.2.1 ▸ m.light.1, fun g => by cases g <;> cases x <;> exact ⟨(o _ false).2.light.1, (o _ true).2.light.1⟩⟩, m.light.2⟩
  iterate 5
    simp only [Pair.calls, Pair.asks, Programs.queries, queriesOf, tier, forall_mem_cons, Pair.batchEffort, Pair.sizes, Programs.proverSizes, Pair.widest, Programs.longest, Pair.atLink, Programs.atLink, Programs.codeAt,
      e, c, d, Door.weigh_opened, Committed.code, codeOf, if_true, Bool.false_eq_true, if_false, Option.getD_some, not_mem_nil, false_imp_iff, implies_true, and_true]
    first | omega | (split <;> omega)
  have pts (v : View) ms f : v.points (queried ms) f = v.points [] f + asked ms f := rfl
  have r : Scrolls.reads S = max (asked (S.link false).moves KL.given) (max (asked (S.guard.link false).moves KL.given) 0) := rfl
  simp only [forall_mem_cons] at few
  simp only [Scrolls.serves, Scrolls.spare, Scrolls.room, Scrolls.opens, Code.reach, pts, r, e, c, Committed.code, codeOf, KL.most, map_cons, map_nil, foldr]
  rw [if_neg (by omega), if_neg (by omega), Nat.le_div_iff_mul_le (by omega), Nat.div_pos_iff]; exact ⟨(Nat.mul_le_mul_left _ (show _ ≤ z by omega)).trans (by omega), by omega⟩
end Key
end Readable
