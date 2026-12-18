-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SwiftTop.lean: the kernel's yes and count from one swift run of each program. -/
import KL.SwiftPar
import KL.Guard
import KL.Enforce
set_option linter.unusedSectionVars false
namespace KL
open scoped NNRat

/-- What the verifier needs ahead of a proof. -/
structure Ahead where
  ops : Ops
  works : List ℕ
  checks : List Claim
  /-- The largest error and the sum, with work credited, in units of 2 ^ -256. -/
  (worst total : ℕ)
/-- What a run would show. -/
def RunsTo (cfg : Config) (ms : List Move) (z : State) (more : Props) (rules : Option (List Props)) (luck : List Fact) (seen : List ℕ) : Prop := Argues cfg ms z ∧ ∃ last ∈ run cfg ms z, last.final cfg ∧
  (∀ g ∈ last.goals, more.sub g ∧ ∀ l ∈ rules, ∃ R ∈ l, R.sub g) ∧ luck ⊆ last.lucky ∧ seen ⊆ last.shown
def Ahead.of (cfg : Config) (ms : List Move) (z : State) : Ahead := let t := tosses cfg ms z; ⟨opsOf cfg ms z, t.map (·.1), ((run cfg ms z).getD z).checks, (tally t).1, (tally t).2⟩
/-- One run. On a no, the number of the move, or the number of moves if the end fails. -/
def Swift.counted (cfg : Config) (ms : List Move) (z : State) (more : Props) (rules : Option (List Props)) (luck : List Fact) (seen : List ℕ) (door : Door) : Except ℕ (Ahead × List (ℕ × ℚ≥0)) :=
  if door.lets True then (if door.lets (RunsTo cfg ms z more rules luck seen) then .ok (.of cfg ms z, tosses cfg ms z) else .error 0) else if ¬ms.all (!·.trusts) then .error 0 else match Swift.par cfg ms (.of z) with
  | .error n => .error n
  | .ok y => if y.final cfg ∧ y.meets more rules ∧ luck ⊆ y.lucky ∧ seen.all y.shown.contains then
      let t := tally y.tossed.reverse; .ok (⟨y.ops cfg, y.tossed.reverse.map (·.1), y.checks, t.1, t.2⟩, y.tossed.reverse) else .error ms.length
def Swift.ahead (cfg : Config) (ms : List Move) (z : State) (more : Props) (rules : Option (List Props)) (luck : List Fact) (seen : List ℕ) (door : Door) : Except ℕ Ahead := (Swift.counted cfg ms z more rules luck seen door).map (·.1)
structure Ahead.Of (A : Ahead) (cfg : Config) (ms : List Move) (z last : State) (dues := tosses cfg ms z) : Prop where
  run : run cfg ms z = some last
  final : last.final cfg
  ops : A.ops = opsOf cfg ms z
  works : A.works = (tosses cfg ms z).map (·.1)
  checks : A.checks = last.checks
  worst : ∀ e ∈ dues.map fun q => (q.2 / 2 ^ q.1 : ℚ≥0), e ≤ (A.worst : ℚ≥0) / 2 ^ 256
  total : (dues.map fun q => (q.2 / 2 ^ q.1 : ℚ≥0)).sum ≤ (A.total : ℚ≥0) / 2 ^ 256
  argues : Argues cfg ms z
theorem Swift.counted_ok {cfg ms z more rules luck seen door A} (start : ∀ s ∈ z.sides, s.todo.ids ⊆ z.ids) (h : Swift.counted cfg ms z more rules luck seen door = .ok A) :
    A.2 = tosses cfg ms z ∧ ∃ last, A.1.Of cfg ms z last ∧ (∀ g ∈ last.goals, more.sub g ∧ ∀ l ∈ rules, ∃ R ∈ l, R.sub g) ∧ luck ⊆ last.lucky ∧ seen ⊆ last.shown := by
  unfold Swift.counted at h; split at h
  · split at h <;> cases h
    rename_i k; obtain ⟨a, y, b, c, d⟩ := Door.ok k
    exact ⟨rfl, y, ⟨b, c, rfl, rfl, by rw [Ahead.of, show KL.run _ _ _ = _ from b]; rfl, (tally_ok _).1, (tally_ok _).2, a⟩, d⟩
  split at h; · cases h
  have plain := not_not.1 ‹_›
  split at h; · cases h
  split at h <;> cases h
  rename_i y e g
  obtain ⟨z', a, b, c, d, f⟩ := Swift.run_ok start (Swift.par_ok e) g.1
  exact ⟨d.symm, z', ⟨a, c, f.symm, by rw [d], b.checks, d ▸ (tally_ok _).1, d ▸ (tally_ok _).2, argues_plain plain⟩, b.meets g.2.1, b.lucky ▸ g.2.2.1, fun i hi => (b.shown i).1 (List.all_eq_true.1 g.2.2.2 i hi)⟩
theorem Swift.ahead_ok {cfg ms z more rules luck seen door A} (start : ∀ s ∈ z.sides, s.todo.ids ⊆ z.ids) (h : Swift.ahead cfg ms z more rules luck seen door = .ok A) :
    ∃ last, A.Of cfg ms z last ∧ (∀ g ∈ last.goals, more.sub g ∧ ∀ l ∈ rules, ∃ R ∈ l, R.sub g) ∧ luck ⊆ last.lucky ∧ seen ⊆ last.shown := by
  unfold Swift.ahead at h; cases e : Swift.counted cfg ms z more rules luck seen door <;> rw [e] at h <;> cases h
  exact (Swift.counted_ok start e).2
def apart (l : List ℕ) : Bool := (l.mergeSort (· ≤ ·)).IsChain (· < ·)
theorem apart_ok {l} (h : apart l) : l.Nodup := (List.mergeSort_perm l _).nodup_iff.1 ((List.isChain_iff_pairwise.1 (of_decide_eq_true h)).imp ne_of_lt)
/-- Both attempts keep within round; the larger total. -/
def larger (A : Bool → Ahead) : ℕ × ℕ := (max (A false).worst (A true).worst, max (A false).total (A true).total)
theorem le_larger (A : Bool → Ahead) (b) : (A b).worst ≤ (larger A).1 ∧ (A b).total ≤ (larger A).2 := by cases b <;> simp [larger]
theorem Ahead.Of.larger {A : Bool → Ahead} {b cfg ms z last dues} (h : (A b).Of cfg ms z last dues) {round : ℚ≥0} (le : ((larger A).1 : ℚ≥0) / 2 ^ 256 ≤ round) :
    (∀ e ∈ dues.map fun q => (q.2 / 2 ^ q.1 : ℚ≥0), e ≤ round) ∧ (dues.map fun q => (q.2 / 2 ^ q.1 : ℚ≥0)).sum ≤ ((larger A).2 : ℚ≥0) / 2 ^ 256 :=
  ⟨fun e a => (h.worst e a).trans (le_trans (by gcongr; exact (le_larger A b).1) le), h.total.trans (by gcongr; exact (le_larger A b).2)⟩

namespace Programs
variable (S : Programs)
def aheadTie (linking second : Bool) : Except ℕ Ahead := let t := S.tie linking second
  Swift.ahead (S.cfg false) t.moves (S.start false) ⟨[S.past t.rows, S.answered t], []⟩ (if linking then none else some S.once.rules)
    [.pinned t.rows copy t.z S.rows (S.codeAt true), .outside copy t.z S.rows (S.codeAt true)] [t.ans, t.z] S.once.door
def aheadBatch (second : Bool) : Except ℕ Ahead := Swift.ahead (S.cfg true) (S.online second) (S.start true) ⟨[], [.good S.word 0 S.rows]⟩ (some S.batch.rules) [] [] S.batch.door
def sane : Bool := (∀ b, (S.codeAt b).johnson) ∧ S.tail < S.code.len ∧ 0 < S.rows ∧ S.once.own = [] ∧ S.sized ∧ ∀ b : Bool, apart (S.start b).ids ∧ ∀ R ∈ (S.part b).rules, R.names = []
def counted (T : Bool → Bool → Ahead) (B : Bool → Ahead) (round total : ℚ≥0) : Bool := let sample := errSample S.rows S.code
  sample ≤ round ∧ (∀ A ∈ [T false, T true, B], ((larger A).1 : ℚ≥0) / 2 ^ 256 ≤ round) ∧ 2 * sample + ((larger (T false)).2 + (larger (T true)).2 + (larger B).2 : ℕ) / 2 ^ 256 ≤ total
variable {S} {T : Bool → Bool → Ahead} {B : Bool → Ahead}
theorem aheadTie_ok {l b A} (h : S.aheadTie l b = .ok A) : S.ties (S.tie l b) (!l) ∧ A.Of (S.cfg false) (S.tie l b).moves (S.start false) (S.last false (S.tie l b).moves) := by
  obtain ⟨z, a, g, c, d⟩ := Swift.ahead_ok (S.start_ok false).sides h
  simp only [ties, ends, last, a.run, Option.getD_some, Option.any_some, decide_eq_true_eq]
  exact ⟨⟨⟨a.final, fun x hx => ⟨(g x hx).1, fun e => (g x hx).2 _ (by cases l; exacts [rfl, nomatch e])⟩, a.argues⟩, c (by simp), c (by simp), d (by simp), d (by simp)⟩, a⟩
theorem aheadBatch_ok {b A} (h : S.aheadBatch b = .ok A) :
    S.ends true (S.online b) ⟨[], [.good S.word 0 S.rows]⟩ true ∧ A.Of (S.cfg true) (S.online b) (S.start true) (S.last true (S.online b)) := by
  obtain ⟨z, a, g, -⟩ := Swift.ahead_ok (S.start_ok true).sides h
  simp only [ends, last, a.run, Option.getD_some, Option.any_some, decide_eq_true_eq]
  exact ⟨⟨a.final, fun x hx => ⟨(g x hx).1, fun _ => (g x hx).2 _ rfl⟩, a.argues⟩, a⟩
theorem accepts_of (sane : S.sane) (once : ∀ l b, S.aheadTie l b = .ok (T l b)) (batch : ∀ b, S.aheadBatch b = .ok (B b)) : S.accepts := by
  obtain ⟨a, b, c, d, e, f⟩ := of_decide_eq_true sane
  exact decide_eq_true ⟨a, b, c, d, e, fun x => ⟨apart_ok (f x).1, (f x).2, (aheadTie_ok (once false x)).1, (aheadTie_ok (once true x)).1, (aheadBatch_ok (batch x)).1⟩⟩
theorem within_of {round total} (once : ∀ l b, S.aheadTie l b = .ok (T l b)) (batch : ∀ b, S.aheadBatch b = .ok (B b)) (h : S.counted T B round total) : S.within round total := by
  simp only [counted, within, decide_eq_true_eq, List.forall_mem_cons, List.forall_mem_append, List.sum_append, Nat.cast_add, add_div] at h ⊢
  obtain ⟨s, ⟨r1, r2, r3, -⟩, sum⟩ := h
  intro a b c
  have x := (aheadTie_ok (once false a)).2.larger r1
  have y := (aheadTie_ok (once true b)).2.larger r2
  have w := (aheadBatch_ok (batch c)).2.larger r3
  exact ⟨⟨s, ⟨x.1, y.1⟩, w.1⟩, le_trans (add_le_add_right (add_le_add (add_le_add x.2 y.2) w.2) _) sum⟩
end Programs

namespace Pair
variable (S : Pair)
def tried (ms : List Move) (z : State) := Swift.counted S.config ms z ⟨[], [.good S.word 0 S.rows, .good S.other 0 S.guard.rows]⟩ (some S.batch.rules) [] [] S.batch.door
def ahead (second : Bool) : Except ℕ Ahead :=
  let paths := (List.range S.index.choices.length).map fun d => Task.spawn (prio := .dedicated) fun _ => (S.tried (S.path second d) (S.solo d)).toOption
  (S.tried (S.online second) S.begin).bind fun A => if S.index.picks = [] then .ok A.1 else
    if paths.all (·.get.any fun B => B.1.checks = A.1.checks ∧ B.1.ops = A.1.ops ∧ B.2.length = A.2.length) then
      let t := tally ((paths.map (·.get.elim [] (·.2))).foldl worse (A.2.map (·.1, 0))); .ok { A.1 with worst := t.1, total := t.2 } else .error 0
def sane : Bool := (∀ g, (S.side g).sane ∧ ((S.side g).aheadBatch false).toBool) ∧ S.slots < 2 ^ 32 ∧ apart S.begin.ids ∧ (∀ R ∈ S.batch.rules, R.names = []) ∧ S.indexed
/-- T is by side, linking and attempt. -/
def counted (T : Bool → Bool → Bool → Ahead) (B : Bool → Ahead) (round total : ℚ≥0) : Bool :=
  S.sample ≤ round ∧ (∀ A ∈ [T false false, T false true, T true false, T true true, B], ((larger A).1 : ℚ≥0) / 2 ^ 256 ≤ round) ∧
    4 * S.sample + ((larger (T false false)).2 + (larger (T false true)).2 + (larger (T true false)).2 + (larger (T true true)).2 + (larger B).2 : ℕ) / 2 ^ 256 ≤ total
variable {S} {T : Bool → Bool → Bool → Ahead} {B : Bool → Ahead}
theorem tried_ok {ms live sides A} (blank : ∀ s ∈ sides, s = ⟨{}, [{}]⟩) (h : S.tried ms { S.begin with live, sides } = .ok A) : let z := { S.begin with live, sides }
    A.2 = tosses S.config ms z ∧ ∃ y, A.1.Of S.config ms z y ∧ S.met y :=
  have ⟨e, y, a, g, _⟩ := Swift.counted_ok (fun s m => by simp [blank s m, Props.ids]) h
  ⟨e, y, a, decide_eq_true ⟨a.final, fun x hx => ⟨(g x hx).1.2, (g x hx).2 _ rfl⟩⟩⟩
theorem ahead_ok {b A} (h : S.ahead b = .ok A) : A.Of S.config (S.online b) S.begin (S.final b) (S.dues b) ∧ S.met (S.final b) ∧ S.split b := by
  unfold ahead at h; cases e : S.tried (S.online b) S.begin <;> rw [e] at h; cases h
  obtain ⟨t, y, a, g⟩ := tried_ok (live := S.begin.live) (List.forall_mem_map.2 fun _ _ => rfl) e
  obtain rfl : S.final b = y := by rw [final, show run _ _ S.begin = _ from a.run]; rfl
  simp only [Except.bind, Task.spawn, List.all_map, List.map_map, List.all_eq_true, Function.comp_def, List.mem_range, Option.any_eq_true, decide_eq_true_eq] at h
  split at h <;> rename_i k
  · cases h; exact ⟨by rw [dues, if_pos k]; exact a, g, decide_eq_true ⟨a.argues, by simp [Index.choices, k]⟩⟩
  split at h <;> cases h
  rename_i all
  replace all d (lt : d < S.index.choices.length) := (all d lt).imp fun B x => And.intro x (tried_ok (A := B) (ms := S.path b d) (live := (S.solo d).live) (List.forall_mem_singleton.2 rfl) (by
    have := x.1; change S.tried _ (S.solo d) = _; revert this; cases S.tried _ (S.solo d) <;> rintro ⟨⟩; rfl))
  rw [List.map_congr_left (g := fun d => tosses S.config (S.path b d) (S.solo d)) fun d m => by obtain ⟨B, x, y, -⟩ := all d (List.mem_range.1 m); rw [x.1]; exact y, t, dues, if_neg k]
  refine ⟨⟨a.run, a.final, a.ops, a.works, a.checks, (tally_ok _).1, (tally_ok _).2, a.argues⟩, g, decide_eq_true ⟨a.argues, fun d lt => ?_⟩⟩
  obtain ⟨B, ⟨-, x, y, z⟩, u, w, v, met⟩ := all d lt
  exact ⟨v.argues, (Option.any_eq_true ..).2 ⟨w, v.run, decide_eq_true ⟨met, v.checks.symm.trans (x.trans a.checks)⟩⟩, v.ops.symm.trans (y.trans a.ops), (congrArg _ u).symm.trans (z.trans (congrArg _ t))⟩
theorem passes_of (sane : S.sane) (once : ∀ g l b, (S.side g).aheadTie l b = .ok (T g l b)) (batch : ∀ b, S.ahead b = .ok (B b)) : S.passes := by
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true sane
  refine decide_eq_true ⟨fun g => ?_, b, apart_ok c, d, fun x => ?_⟩
  · have := (a g).2
    cases e : (S.side g).aheadBatch false with
    | error => simp [e, Except.toBool] at this
    | ok A => exact Programs.accepts_of (B := fun _ => A) (a g).1 (once g) fun _ => e
  · obtain ⟨e, f⟩ := ahead_ok (batch x)
    exact f.imp_left fun f => e.run ▸ f
theorem bounded_of {round total} (once : ∀ g l b, (S.side g).aheadTie l b = .ok (T g l b)) (batch : ∀ b, S.ahead b = .ok (B b)) (h : S.counted T B round total) : S.bounded round total := by
  simp only [counted, bounded, decide_eq_true_eq, List.forall_mem_cons, List.forall_mem_append, List.sum_append, Nat.cast_add, add_div] at h ⊢
  obtain ⟨s, ⟨r1, r2, r3, r4, r5, -⟩, sum⟩ := h
  intro a a' b b' c
  have x := (Programs.aheadTie_ok (once _ _ a)).2.larger r1
  have x' := (Programs.aheadTie_ok (once _ _ a')).2.larger r2
  have y := (Programs.aheadTie_ok (once _ _ b)).2.larger r3
  have y' := (Programs.aheadTie_ok (once _ _ b')).2.larger r4
  have w := (ahead_ok (batch c)).1.larger r5
  exact ⟨⟨s, ⟨⟨⟨x.1, x'.1⟩, y.1⟩, y'.1⟩, w.1⟩, le_trans (add_le_add_right (add_le_add (add_le_add (add_le_add (add_le_add x.2 x'.2) y.2) y'.2) w.2) _) sum⟩
end Pair
end KL
