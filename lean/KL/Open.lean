-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Open.lean: a schedule without a script: the verifier's steps, hidden leaves, and one trusted step. -/
import KL.SwiftTop
namespace KL
open scoped NNRat
def Fact.price (p : ℕ) : Fact → ℚ≥0 | .charge a b => a / b | .pinned _ _ _ rows C | .outside _ _ rows C => errOutside p rows C | _ => 0
def Move.plain : Move → Bool
  | .draw _ _ made watch => watch.all fun | .charge .. | .pinned .. => true | .outside _ x .. => (made.lookup x).any (·.2 = .points) | _ => false
  | .send .. | .commit .. | .query .. | .define .. | .ghost (.is ..) | .ghost (.shaped ..) => true
  | _ => false
variable (cfg : Config)
/-- **The schedule.** -/
def trusting (ms : List Move) (goal : Props) (checks : List Claim) : List Move := ms ++ [.assert 0 goal true, .trust 0 ⟨checks, []⟩]
def Move.shows : Move → List ℕ | .draw _ _ made _ => made.map (·.1) | .send id _ | .query id .. | .define id .. | .ghost (.is id _) => [id] | _ => []
def Move.after (now : ℕ) : Move → ℕ | .draw .. => now + 1 | _ => now
/-- The verifier's steps, last first. -/
def sighted : List Move → ℕ → Std.HashSet ℕ → List (Ops → Ops) → List (Ops → Ops)
  | [], _, _, acc => acc
  | m :: ms, now, seen, acc => match m.ops now (·.all seen.contains) with
    | none => sighted ms now seen acc
    | some o => sighted ms (m.after now) (seen.insertMany m.shows) (o :: acc)
def priced (p : ℕ) (ms : List Move) : List (ℕ × ℚ≥0) := ms.filterMap fun | .draw work _ _ watch => some (work, (watch.map (·.price p)).sum) | _ => none
/-- **What the verifier keeps**, from the steps alone. -/
def Ahead.read (ms : List Move) (shown : List ℕ) (checks : List Claim) : Ahead := let t := priced cfg.p ms
  ⟨(sighted ms 0 (.ofList shown) []).foldl (fun o f => f o) (.check (checks.filter (·.shared cfg))), t.map (·.1), checks, (tally t).1, (tally t).2⟩
/-- **The form that the steps owe**: they run, and checks, goal and results read what they may. -/
def Scoped (ms : List Move) (z : State) (checks : List Claim) (named : List ℕ) (luck : List Fact) (seen : List ℕ) : Prop := ms.all (·.plain) ∧ ∃ y ∈ run cfg ms z,
  (∀ c ∈ checks, c.pending = [] ∧ (∀ k ∈ names c.terms, k.1 < y.now) ∧ ids c.terms ⊆ y.shown ++ cfg.own ∧ ids c.terms ⊆ y.ids) ∧ named ⊆ y.ids ∧ luck ⊆ y.lucky ∧ seen ⊆ y.shown

variable {cfg}
def Quiet (z : State) : Prop := z.live = [] ∧ z.sides = [⟨{}, [{}]⟩]
theorem step_plain {z m y} (plain : m.plain) (q : Quiet z) (h : step cfg z m = some y) :
    Quiet y ∧ y.shown = (if (m.ops z.now (· ⊆ z.shown)).isSome then m.shows else []) ++ z.shown ∧ y.now = m.after z.now ∧ ∀ ms, tosses cfg (m :: ms) z = priced cfg.p [m] ++ tosses cfg ms y := by
  simp only [tosses, h]
  cases m <;> try (cases plain; done)
  case draw w c d t =>
    obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    have e f (m : f ∈ t) : watchErr cfg z c d f = some (f.price cfg.p) := by
      have x := List.all_eq_true.1 plain f m; have v := g.2.2.2.2.1 f m
      cases f <;> try (cases x; done)
      case charge => rfl
      case pinned => exact if_pos (by by_contra n; exact absurd v (by simp only [watchErr]; erw [if_neg n]; nofun))
      obtain ⟨⟨_, _⟩, x, r⟩ := (Option.any_eq_true ..).1 x; cases of_decide_eq_true r
      simp only [watchErr, x, Option.bind_some, Made.two, one_mul] at v ⊢
      exact if_pos (by by_contra n; erw [if_neg n] at v; cases v)
    refine ⟨q, rfl, rfl, fun _ => ?_⟩
    dsimp only; rw [drawErr, List.map_congr_left fun f m => show (watchErr cfg z c d f).getD 0 = f.price cfg.p by rw [e f m]; rfl]
    simp [State.degrees, q.1, q.2, most, charges, charge, priced]
  case send => obtain ⟨n, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 h; exact ⟨q, rfl, rfl, fun _ => rfl⟩
  case' ghost f => cases f <;> try (cases plain; done)
  case shaped => obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨n, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 h'; exact ⟨q, rfl, rfl, fun _ => rfl⟩
  all_goals
    obtain ⟨g, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨n, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 h'
    exact ⟨q, by first | rfl | (simp only [Move.ops, Option.isSome_map, Move.shows, Option.isSome_ite]; split <;> rfl), rfl, fun _ => rfl⟩
theorem run_plain {y} : ∀ {ms : List Move} {z}, ms.all (·.plain) → Quiet z → run cfg ms z = some y → Quiet y ∧ ∀ tail, tosses cfg (ms ++ tail) z = priced cfg.p ms ++ tosses cfg tail y ∧
      ∀ (seen : Std.HashSet ℕ) acc, (∀ i, i ∈ seen ↔ i ∈ z.shown) → (sighted ms z.now seen acc).foldl (fun o f => f o) (opsOf cfg tail y) = acc.foldl (fun o f => f o) (opsOf cfg (ms ++ tail) z)
  | [], _, _, q, h => Option.some.inj h ▸ ⟨q, fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩
  | m :: ms, z, plain, q, h => by
    obtain ⟨x, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 plain
    obtain ⟨q, shown, now, t⟩ := step_plain u q a
    obtain ⟨q, all⟩ := run_plain v q h
    refine ⟨q, fun tail => ⟨by rw [List.cons_append, t, (all tail).1, ← List.append_assoc, priced, priced, ← List.filterMap_append]; rfl, fun seen acc is => ?_⟩⟩
    rw [List.cons_append, opsOf, a, sighted, show (fun l : List ℕ => l.all seen.contains) = (· ⊆ z.shown) from funext fun l => by rw [Bool.eq_iff_iff]; simp [List.subset_def, ← is]]
    dsimp only
    cases o : m.ops z.now (· ⊆ z.shown) <;> rw [o] at shown
    · have : x.now = z.now := by cases m <;> first | exact now | cases o
      exact this ▸ (all tail).2 seen acc fun i => by simp [shown, is]
    · exact now ▸ (all tail).2 _ _ fun i => by simp [shown, is, or_comm]
/-- **Behind an open door.** -/
theorem counted_open {ms z checks named luck seen} {more rule : Props} {rules} (q : Quiet z) (start : z.now = 0)
    (form : Scoped cfg ms z checks named luck seen) (goal : (more.add rule).ids ⊆ named) (met : ∀ l ∈ rules, rule ∈ l)
    (sound : Argues cfg (trusting ms (more.add rule) checks) z) :
    Swift.counted cfg (trusting ms (more.add rule) checks) z more rules luck seen .opened = .ok (.read cfg ms z.shown checks, priced cfg.p ms) := by
  obtain ⟨plain, y, r, a, c, d, e⟩ := form
  replace r : _ = _ := r
  obtain ⟨q, all⟩ := run_plain plain q r
  let P := (more.add rule).add {}; let x : State := { y with sides := [⟨P, [P]⟩] }; let w : State := { y with sides := [⟨⟨checks, []⟩, [P]⟩] }
  have one : step cfg y (.assert 0 (more.add rule) true) = some x := by
    simp only [step, State.onSide, q.2]; exact if_pos (by simpa [Props.add] using (List.Subset.trans goal c : _ ⊆ y.ids))
  have two : step cfg x (.trust 0 ⟨checks, []⟩) = some w := if_pos fun i m => by
    simp only [Props.ids, List.flatMap_nil, List.append_nil, List.mem_flatMap] at m; obtain ⟨c, m, n⟩ := m; exact (a c m).2.2.2 n
  have cs : w.checks = checks := List.append_nil _
  have fin : w.final cfg := ⟨rfl, rfl, fun c m => let k := a c (cs ▸ m); ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have ran : run cfg (trusting ms (more.add rule) checks) z = some w := by
    unfold run at r ⊢; simp only [trusting, List.foldlM_append, r, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some, one, two]; rfl
  have t : tosses cfg (trusting ms (more.add rule) checks) z = priced cfg.p ms := by rw [trusting, (all _).1]; simp only [tosses, one, two, List.append_nil]
  have goals : ∀ g ∈ w.goals, more.sub g ∧ ∀ l ∈ rules, ∃ R ∈ l, R.sub g := by
    rintro _ (_ | ⟨_, ⟨⟩⟩); exact ⟨by simp [P, Props.sub, Props.add], fun l m => ⟨rule, met l m, by simp [P, Props.sub, Props.add]⟩⟩
  rw [Swift.counted, if_pos (Door.opened_lets.2 trivial), if_pos (Door.opened_lets.2 ⟨sound, w, ran, fin, goals, d, e⟩), Ahead.of, Ahead.read, ran, t, Option.getD_some, cs]
  · have := (all [.assert 0 (more.add rule) true, .trust 0 ⟨checks, []⟩]).2 (.ofList z.shown) [] (by simp)
    simp only [opsOf, one, two, if_pos fin, cs, Move.ops, Option.getD_none, id, start, List.foldl_nil] at this
    rw [this]; rfl
theorem apart_of {l} (h : l.Nodup) : apart l := decide_eq_true (List.isChain_iff_pairwise.2 (((List.pairwise_mergeSort (le := (· ≤ ·)) (by simp; omega) (by simp; omega) l).and ((List.mergeSort_perm l _).nodup_iff.2 h)).imp
  fun k => lt_of_le_of_ne (of_decide_eq_true k.1) k.2))
/-- The batch that no mode runs. -/
theorem alone_open {S : Programs} {R} (door : S.once.door = .opened) (one : S.once.rules = [R]) : (S.alone.aheadBatch false).toBool := by
  have : RunsTo (S.alone.cfg true) (S.alone.online false) (S.alone.start true) ⟨[], [.good S.alone.word 0 S.alone.rows]⟩ (some S.alone.batch.rules) [] [] := by
    refine ⟨argues_plain rfl, ?_⟩
    simp [run, step, Programs.alone, one, Programs.start, Programs.part, Programs.cfg, State.onSide, State.ids, Rule.apply, when, Part.book, Props.add, Props.ids, Props.names, Props.reid, Props.without, Props.sub, reidBy,
      Debt.ids, Debt.names, Debt.reid, Claim.reid, Term.reid, Word.reid, Word.ids, Programs.word, State.final, State.checks, State.goals, zero, KL.one, leaf, ids, names, Head.ids, Head.names, Head.reid, Programs.past, equal, Programs.codeAt]
  rw [Programs.aheadBatch, Swift.ahead, Swift.counted, show S.alone.batch.door = _ from door, if_pos (Door.opened_lets.2 trivial), if_pos (Door.opened_lets.2 this)]; rfl
end KL
