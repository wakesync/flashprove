-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Standard.Scripts
open Statements Statements.Script KL
namespace ScriptsEq
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[simp] theorem place_eq : place = radix := by
  funext vs; induction vs with
  | nil => rfl
  | cons v vs ih => simp [place, radix, ih, volume, tops, Function.comp_def]
theorem ids_eq : arraysIn = ids := by
  funext ts; unfold arraysIn ids; congr
theorem pull_eq {α} : ∀ {i} {l : List α} {q}, pull i l = some q → l[i]? = some q.1 ∧ l.eraseIdx i = q.2
  | _, [], _, h => by simp [pull] at h
  | 0, x :: l, q, h => by cases h; simp
  | i + 1, x :: l, q, h => by
    obtain ⟨p, a, rfl⟩ := Option.map_eq_some_iff.1 h; simpa using pull_eq a
theorem rewritten_eq {t : KL.Term} {r : Rw} {ts} (h : r.apply t = some ts) : rewritten t r = ts := by
  rw [rewritten_eq_old]
  obtain ⟨c, b, fs⟩ := t
  cases r <;> simp only [Rw.apply, Option.bind_eq_some_iff] at h
  all_goals (try obtain ⟨v, e, h⟩ := h)
  all_goals (repeat' split at h)
  all_goals first | (cases h; done) | (cases h; first | rfl | exact if_pos ‹_› | exact if_neg ‹_› | (simp_all [rewritten_old]; done) | (simp only [rewritten_old, *, place_eq, Option.getD_some, if_true, if_false]; rfl))
theorem changed_eq {now beside live} (x : KL.Step) : ∀ {c c' : Claim}, x.apply now beside live c = some c' → changed c x = c' := by
  induction x <;> intro c c' h <;> simp only [KL.Step.apply] at h
  case both a b ia ib =>
    split at h; swap; cases h
    obtain ⟨m, x, y⟩ := Option.bind_eq_some_iff.1 h; rw [changed, ia x, ib y]
  case rw j r =>
    obtain ⟨p, x, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨ts, y, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [changed, pull_eq x, rewritten_eq y]
  case collect j j' =>
    obtain ⟨p, x, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨q, y, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h; simp [changed, pull_eq x, pull_eq y]
  case round sent =>
    obtain ⟨_ | ⟨k, rest⟩, ts⟩ := c; cases h; dsimp only at h; split at h <;> cases h; rfl
  case start k how =>
    split at h <;> cases h; simp only [changed]; congr; funext t l; rcases l with _ | ⟨n, x⟩; rfl
    simp only [Option.elim_some, Term.start]; congr; funext f; unfold raise Script.agree; split <;> rename_i e
    · exact congrArg (fun l => [(Head.tie (n + 1), l), _]) (congrArg Prod.snd e).symm
    · rfl
  all_goals (split at h <;> cases h; first | rfl | (simp only [changed, place_eq]; rfl))
def all (r : Rule) := simpleConclusions r ++ sumConclusions r ++ digitConclusions r ++ indicatorConclusions r
theorem renumbered_eq (ps) : renumbered ps = Claim.reid (reidBy ps) := by
  funext c; unfold renumbered Claim.reid Term.reid; dsimp only; congr
theorem reid_nil : Claim.reid (reidBy []) = id := by
  have (h : Head) : h.reid (reidBy []) = h := by cases h <;> rfl
  have : Term.reid (reidBy []) = id := by funext t; simp [Term.reid, this]
  funext c; simp [Claim.reid, this]
theorem when_eq {c} [Decidable c] {a b q} : when c a b = some q ↔ c ∧ (a, b) = q := by simp [when]
variable {φ : Type} [Membership Fact φ] [∀ (s : φ) f, Decidable (f ∈ s)] {facts : φ}
macro "opened" h:ident : tactic => `(tactic| (repeat (first | subst $h | obtain ⟨_, $h⟩ := $h)))
macro "closed" : tactic => `(tactic| first | rfl | (split <;> rfl) | (dsimp only; split <;> rfl))
theorem cross_eq {r : Cross} {q} (h : r.apply facts = some q) : all (.cross r) = q.2.claims := by
  cases r <;> simp only [Cross.apply, when_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at h <;> opened h <;> closed
theorem shared_eq {r : Cross} {q} (m : (r matches .steps .. | .merge .. | .assume .. | .coinIs .. | .lift ..) = true) (h : r.apply ([] : List Fact) = some q) : q.2.claims = [] := by
  rw [← cross_eq h]; cases r <;> first | rfl | cases m
theorem exact_eq {r : Exact} {n q} (h : r.apply facts n = some q) : all (.exact n r) = q.2.claims := by
  cases r
  case shared r =>
    simp only [Exact.apply, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h; obtain ⟨m, p, a, rfl⟩ := h
    cases n <;> exact (shared_eq (by cases r <;> first | rfl | cases m) a).symm
  case strictly id t outer more M d p => simp only [Exact.apply, when_eq] at h; opened h; cases n <;> cases M <;> rfl
  all_goals (cases n <;> simp only [Exact.apply, livesBy, when_eq, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h <;> opened h <;> closed)
theorem third_eq {r : Third} {l q} (h : r.apply facts l = some q) : all (.third l r) = q.2.claims := by
  cases r
  case shared r =>
    simp only [Third.apply, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h; obtain ⟨m, p, a, rfl⟩ := h
    exact (shared_eq (by cases r <;> first | rfl | cases m) a).symm
  case byNet M P rows tr b i s =>
    simp only [Third.apply, when_eq] at h; obtain ⟨-, rfl⟩ := h
    show (s.flatMap fun s => if s.1 = none then [(⟨[], s.2.2⟩ : Claim)] else []) ++ [] ++ [] ++ [] = _
    simp only [List.append_nil]
    induction s with
    | nil => rfl
    | cons x s ih => rw [List.flatMap_cons, ih]; rcases x with ⟨_ | _, _⟩ <;> rfl
  case relog back _ _ _ _ _ _ _ => simp only [Third.apply, when_eq, Option.bind_eq_some_iff] at h; opened h; cases back <;> rfl
  all_goals (simp only [Third.apply, when_eq, Option.bind_eq_some_iff, Option.some.injEq] at h; opened h)
  all_goals closed
theorem rule_eq {book} {r : Rule} {q} (h : r.apply book facts = some q) : all r = q.2.claims := by
  cases r
  case cross => exact cross_eq h
  case exact => exact exact_eq h
  case third => exact third_eq h
  all_goals (simp only [Rule.apply, when_eq, Option.bind_eq_some_iff, Option.some.injEq] at h; opened h)
  case setting t M C d p hs more _ => cases M <;> rfl
  all_goals first | closed | skip
  all_goals (show simpleConclusions _ ++ [] ++ [] ++ [] = _; simp only [simpleConclusions, renumbered_eq, List.append_nil])
  all_goals first | rfl | (split; (subst_vars; simp [reid_nil]); rfl)
def of (z : KL.State) : Script.State := ⟨z.shown, z.known.claims, z.sides.map (·.todo.claims)⟩
theorem names_eq (ts : List KL.Term) : (names ts).map (·.2) = ts.flatMap fun t => t.fs.flatMap fun f => match f.1 with | .vec k | .pow k _ | .bit k _ => [k.2] | _ => [] := by
  simp only [names, List.map_flatMap]; congr; funext t; congr; funext f; rcases f with ⟨h, _⟩; cases h <;> rfl
theorem told_eq (shown : List ℕ) (a g) : (KL.Fact.is a g).told (· ⊆ shown) = if Computable shown g then some (a, g) else none := by
  unfold KL.Fact.told; refine if_congr ?_ rfl rfl
  cases g <;> simp only [Script.Computable, Ghost.plain, Ghost.ids, under, names_eq, ids_eq, decide_eq_true_eq, true_and, false_and, Bool.false_eq_true, List.cons_subset, List.nil_subset, and_true]
  all_goals first | rfl | tauto | exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
theorem side_eq {z z' : KL.State} {d f} (g : List Claim → List Claim) (h : z.onSide d f = some z') (e : ∀ s s', f s = some s' → g s.todo.claims = s'.todo.claims) :
    { of z with branches := (of z).branches.modify d g } = of z' := by
  obtain ⟨s', a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨s, a, b⟩ := Option.bind_eq_some_iff.1 a
  split at h <;> cases h; simp only [of]; congr 1
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 a
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_modify, List.getElem_map, List.getElem_set]; split
  · subst_vars; exact e _ _ b
  · rfl
theorem fix_eq {z z' : KL.State} {a s b} (h : z.fix a s b = some z') : z' = { z with fixed := (a, s) :: z.fixed, shown := if b then a :: z.shown else z.shown } := by
  unfold KL.State.fix at h; split at h <;> cases h; rfl
/-- **Each move that the implementation's kernel accepts has the page's effect.** -/
theorem after_eq {cfg z z'} {m : Move} (h : step cfg z m = some z') : (of z).after m = of z' := by
  cases m <;> simp only [step] at h
  case draw => split at h <;> cases h; simp [of, Script.State.after, Props.add]
  case send => rw [fix_eq h]; rfl
  case commit => split at h; swap; cases h; obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h; rw [fix_eq a]; rfl
  case query => split at h; swap; cases h; obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h; rw [fix_eq a]; rfl
  case define =>
    split at h; swap; cases h; obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h; rw [fix_eq a]
    simp only [of, Script.State.after, ids_eq, decide_eq_true_eq]; rfl
  case ghost f =>
    obtain ⟨p, a, h⟩ := Option.bind_eq_some_iff.1 h; split at h; swap; cases h; obtain ⟨y, b, rfl⟩ := Option.map_eq_some_iff.1 h; rw [fix_eq b]
    cases f <;> cases a <;> first | rfl | skip
    simp only [of, Script.State.after, told_eq]; split <;> rfl
  case assert | trust => exact side_eq _ h (by rintro s _ ⟨⟩; rfl)
  case pay d r =>
    obtain ⟨p, a, h⟩ := Option.bind_eq_some_iff.1 h
    refine side_eq (fun l => l.filter fun c => c ∉ all r ++ z.known.claims ∧ c.terms ≠ []) h fun s s' e => ?_
    split at e <;> cases e; rw [rule_eq a]; rfl
  case claim d i x =>
    refine side_eq _ h fun s s' e => ?_
    obtain ⟨p, a, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨c, b, rfl⟩ := Option.map_eq_some_iff.1 e; simp [pull_eq a, changed_eq x b]
  case merge d i j k =>
    refine side_eq _ h fun s s' e => ?_
    obtain ⟨p, a, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨p', a', e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨c, b, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold KL.merge at b; split at b <;> cases b; simp [pull_eq a, pull_eq a']
  case learn r =>
    obtain ⟨p, a, h⟩ := Option.bind_eq_some_iff.1 h; split at h <;> cases h
    exact congrArg (fun l => (⟨z.shown, l ++ z.known.claims, _⟩ : Script.State)) (rule_eq a)
  case forget => cases h; rfl
  case live i x stay =>
    obtain ⟨p, a, h⟩ := Option.bind_eq_some_iff.1 h; cases x; cases h; rfl
    obtain ⟨p, a, h⟩ := Option.bind_eq_some_iff.1 h; split at h <;> cases h; rfl
  case choose b common =>
    split at h
    · cases h; simp [of, Script.State.after, *]
    · rename_i ne; split at h <;> cases h
      simp only [of, Script.State.after, if_neg ne, List.zip_map_right, List.flatMap_map]; rfl
  all_goals (split at h <;> cases h; rfl)
end ScriptsEq
