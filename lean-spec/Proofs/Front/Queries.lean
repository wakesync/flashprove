-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Front.Asks
import Proofs.Front.Files
import Proofs.Steps.Sound

/-! The verifier of checked files makes few queries, by the bounds that the checks test. -/

noncomputable section
open scoped Classical
open Statements
namespace Proofs.Front
open Proofs.Keys Proofs.Iop

theorem places_le {c a b} : (queriedPlaces c a b).2.length ≤ a + 1 := (List.dedup_sublist _).length_le.trans (by simp)

theorem asks_plain (R : Schedule) (matrix readers) {cfg} (moves : List KL.Move) : ∀ {z z'}, KL.run cfg moves z = some z' → ∀ y rules toss held,
    Asks (R.run (scheduleOf matrix readers moves y rules).steps toss held) (moves.map KL.Move.queries).sum := by
  induction moves with intro z z' e y rules toss held
  | nil => simp only [scheduleOf, Schedule.run]; split <;> trivial
  | cons move moves ih =>
    obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 ((List.foldlM_cons ..).symm.trans e)
    replace ih := ih b
    have parts (n) : FewParts (leafRuleOf n) := by unfold leafRuleOf; split <;> simp [FewParts]
    have rest {z rules toss held} := (ih z rules toss held).mono (Nat.le_add_left _ move.queries)
    rw [List.map_cons, List.sum_cons]
    unfold scheduleOf; dsimp only
    split
    · exact ⟨_, le_rfl, fun _ => ih _ _ _ _⟩
    · exact fun _ => rest
    · simp only [KL.step] at a
      split at a; swap; · cases a
      rename_i c
      exact ⟨⟨c.2.1, parts _⟩, _, le_rfl, ih _ _ _ _⟩
    · exact ⟨_, by have := @places_le; simp only [KL.Move.queries]; gcongr; exact this, fun _ => ih _ _ _ _⟩
    · split <;> exact rest
    · split <;> exact rest
    · exact rest

theorem asks_beside {G R L l t i j o} (B : Beside G R L l t i j o) : o.narrow → (∀ s ∈ l, Step.few s) → ∀ held, Asks (R.run l t held) o.asks := by
  induction B <;> intro narrow few held <;> simp only [Schedule.run, KL.Ops.asks, KL.Ops.narrow, List.forall_mem_cons, Bool.and_eq_true, decide_eq_true_eq] at narrow few ⊢
  case check | reject => split <;> trivial
  case draw ih => exact ⟨_, le_rfl, fun _ => ih narrow few.2 _⟩
  case send ih => exact fun _ => ih narrow few.2 _
  case commit ih => exact ⟨⟨narrow.1, few.1⟩, _, le_rfl, ih narrow.2 few.2 _⟩
  case query ih => exact ⟨_, by have := @places_le; gcongr; exact this, fun _ => ih narrow few.2 _⟩
  all_goals rename_i ih; exact ih narrow few.2 _

theorem keyed_beside {G R L l t i j o} (B : Beside G R L l t i j o) {n rows ans} : ∀ {o'}, KL.Public.keyed n rows ans o = some o' →
    ∃ u, Beside G R L ((l.drop (indexSteps l).length).map (·.opening)) t i j u ∧ u.asks = o'.asks ∧ u.narrow = o'.narrow := by
  induction B <;> intro o' e <;> simp only [KL.Public.keyed, reduceCtorEq] at e
  rename_i id ps ts b ih
  split at e
  · subst id
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨ne, u, e, rfl⟩ := e
    exact ⟨u, b.later e, rfl, rfl⟩
  · rename_i ne
    replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e
    obtain ⟨u, a, c⟩ := ih e
    exact ⟨u, by rw [indexSteps, if_neg (show ¬id = 2 ^ 24 + 3 from ne)]; exact a, c⟩

theorem asks_under {G L matrix readers moves y rules o o' n rows ans k} {R : Schedule} (e : R = scheduleOf matrix readers moves y rules) (B : Beside G R L R.steps 0 0 0 o)
    (key : o' ∈ KL.Public.keyed n rows ans o) (narrow : o'.narrow) (few : o'.asks ≤ k) (start x) : Asks (R.runUnderKey start x) k := by
  obtain ⟨u, b, c, d⟩ := keyed_beside B key
  refine (asks_beside b (d ▸ narrow) (fun s m => ?_) _).mono (c ▸ few)
  rw [List.map_drop] at m
  exact (work_opened matrix readers moves y rules).1 s (e ▸ List.mem_of_mem_drop m)

theorem side_format {T : KL.Klv.Papers} (yes : T.pair.passes) (g c) {S frames Secret} {part : FlashProve.Compiler.Committed ℕ Secret} {link}
    (B : Proofs.Iop.Side (formatOf T g c) S frames g part link) :
    Side (formatOf T g c).encoding (2 ^ 45 + KL.queriesOf ((T.pair.side g).offline · |>.moves)) (KL.queriesOf ((T.pair.side g).link · |>.moves)) := by
  have ok := (of_decide_eq_true yes).1 g
  have plain (linking second start) : Asks (((formatOf T g c).proof linking second).schedule.run ((formatOf T g c).proof linking second).schedule.steps 0 start)
      (((T.pair.side g).tie linking second).moves.map KL.Move.queries).sum := by
    have k := (of_decide_eq_true ok).2.2.2.2.2 second
    have some {t b} (h : (T.pair.side g).ties t b) : (KL.run ((T.pair.side g).cfg false) t.moves ((T.pair.side g).start false)).isSome := Option.isSome_of_any (of_decide_eq_true h).1
    obtain ⟨last, runs⟩ : ∃ last, KL.run ((T.pair.side g).cfg false) ((T.pair.side g).tie linking second).moves ((T.pair.side g).start false) = .some last :=
      Option.isSome_iff_exists.1 (by cases linking; exacts [some k.2.2.1, some k.2.2.2.1])
    have k := asks_plain ((formatOf T g c).proof linking second).schedule (matricesOf T.kinds) [] _ runs
    cases g <;> cases linking <;> cases second <;> exact k ..
  have sizes (b) : ((T.pair.side g).codeAt b).n ≤ 2 ^ 35 := by
    simp only [KL.Programs.accepts, KL.Code.johnson, KL.Code.exact, decide_eq_true_eq] at ok
    exact (ok.1 b).1.2.2
  refine ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩, fun I m => ⟨(light_side B I m).1, (light_side B I m).2.1⟩, fun s t p x y => Asks.map ?_ _, fun s t p x y => Asks.map ?_ _⟩
  · have := sizes false
    cases g <;> exact this
  · have := sizes true
    cases g <;> exact this
  · unfold CommitmentFormat.verifier; dsimp only; split
    · rename_i k
      have has : S.hasIndex g := by
        by_contra no
        have := B.index_eq; rw [if_neg no] at this
        have u := k.1; simp only [CommitmentFormat.encoding, Option.map_eq_none_iff] at this; simp [this] at u
      obtain ⟨o, e, a, b, -⟩ := (B.indexed has).formed.steps 0 s
      exact asks_under rfl ((B.indexed has).beside s) e a (b.trans (Nat.le_add_right ..)) ..
    · exact (plain false s _).mono ((KL.le_queriesOf ((T.pair.side g).offline · |>.moves) s).trans (Nat.le_add_left ..))
  · unfold CommitmentFormat.verifier; dsimp only; rw [if_neg (by simp)]
    exact (plain true s _).mono (KL.le_queriesOf ((T.pair.side g).link · |>.moves) s)

end Proofs.Front
