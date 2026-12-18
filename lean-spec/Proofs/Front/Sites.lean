-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.SiteTheorems
import Proofs.Front.Services
import Proofs.SiteChecks.Alone
import Proofs.SiteChecks.Secrets

/-! Checked sites are sites that fit. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Front
open Statements Proofs.Sites KL.Klp.Rooms

abbrev stackOf (S : CoService) (g : Bool) : Stack := stack (S.verifierDescription.contents 0).schedules (some (S.proverDescription.contents 0)) g

theorem form_of {T T' X X' g} (e : (stack T X g).form = (stack T' X' g).form) : commitmentForm T g = commitmentForm T' g := by
  cases g
  exacts [congrArg (·.1, none) e, congrArg (fun f => (f.1, some (f.2.labels, f.2.carried, f.2.spare))) e]

abbrev numbers (n : ℕ) (i : Fin (n + 1)) (g : Bool) : Fin (n + 2) := if g then i.succ else 0

theorem numbers_eq {n i g j g'} (e : numbers n i g = numbers n j g') : g = g' ∧ (g → i = j) := by
  cases g <;> cases g' <;> simp_all [numbers, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem numbers_named (n) (k : Fin (n + 2)) : ∃ i g, numbers n i g = k := k.cases ⟨0, false, rfl⟩ fun i => ⟨i, true, rfl⟩

theorem beside_gives {n} {T : Fin (n + 1) → KL.Klv.Papers} {X : Fin (n + 1) → KL.Klv.Scrolls} {links : Fin (n + 1) → ℕ} {line : Fin (n + 1) → Line}
    (side : ∀ i g, (line i).side g = stack (T i) (some (X i)) g) (yes : beside (.ofFn fun i => (line i, links i))) :
    ∑ i, (links i + 1) ≤ 2 ^ 16 ∧ (∀ i j, commitmentForm (T i) false = commitmentForm (T j) false) ∧ ∀ i g, let s j := stack (T j) (some (X j)) g
      (s i).only ∧ (∑ j with numbers n j g = numbers n i g, ((s j).once + links j * (s j).link)) + 2 ≤ (s i).form.1.1.reach (s i).form.1.2.2.1 := by
  obtain ⟨few, each⟩ := of_decide_eq_true yes
  simp only [List.forall_mem_ofFn_iff, spent, List.map_ofFn, List.sum_ofFn, Function.comp_def, side] at few each
  refine ⟨few, fun i j => form_of ((each j).2 false |>.2.2 i (by simp [Line.shares])), fun i g => ⟨((each i).2 g).1, le_trans (Nat.add_le_add_right ?_ 2) ((each i).2 g).2.1⟩⟩
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i e
    rw [if_pos]
    cases g
    · simp [Line.shares]
    · obtain rfl := (numbers_eq e).2 rfl; simp [Line.shares]
  · exact Nat.zero_le _

attribute [local irreducible] RawVerifierDescription.summary beside in
theorem beside_lines [KL.Final.Intake] {n} (files : Fin (n + 1) → VerifierDescription) (data : Fin (n + 1) → ProverDescription) (links : Fin (n + 1) → ℕ)
    (passes : checkBeside (.ofFn fun i => (files i, data i, links i))) : ∃ line : Fin (n + 1) → Line,
    (∀ i, line i ∈ firstSummary (files i) (data i)) ∧ beside (.ofFn fun i => (line i, links i)) := by
  obtain ⟨l, e, yes⟩ := (Option.any_eq_true ..).1 passes
  rw [List.ofFn_eq_map, List.mapM_map] at e
  obtain ⟨f, m, rfl⟩ := all_some e
  choose line runs same using fun i => Option.map_eq_some_iff.1 (m i)
  exact ⟨line, runs, by rw [show (fun i => (line i, links i)) = f from funext same]; exact yes⟩

theorem first_side [s : KL.Final.Intake] {files V data line} (is : Is files V) (m : line ∈ firstSummary files data) (g) : line.side g = stack (V.contents 0).schedules (some (wide (data.programs 0))) g := by
  obtain o | rfl := s.either
  · rw [firstSummary, o, parsed_eq is] at m; cases m; cases g <;> rfl
  have read := is.2 0; rw [firstSummary, KL.Final.shut_cond] at m
  exact (room_side _ _ _ _ _ _ _ _ _ read.1.read ((Checkers.summary_eq read ..).symm.trans m) rfl).1 g

theorem stack_used (T files) (data : ProverDescription) (V g) : stack T (some (wide (data.programs 0))) g = stack T (some (used files data V 0)) g := by
  unfold used; split <;> cases g <;> rfl

theorem admitted_iff (V : ParsedVerifierDescription) (H : HonestProvers V.iop) (w p requests) :
    V.iop.Admitted p (withoutScores (H.scored w requests)) ↔ V.iop.Admitted p requests := by
  have : withoutScores (H.scored w requests) = requests.map fun r => ⟨r.prompt, r.output, 0⟩ := by simp [withoutScores, HonestProvers.scored]
  rw [this]
  refine and_congr (and_congr (by rw [List.length_map]) (forall_congr' fun i => ?_)) List.forall_mem_map
  rw [List.getElem?_map]; cases requests[i]? <;> simp

attribute [local irreducible] drawSalts in
theorem draw_quiet (J : CoServices) : J.draw.QueryBound 0 := by
  have each {n} {α : Fin n → Type} (f : ∀ i, RandomizedAlgorithm (α i)) (h : ∀ i, (f i).QueryBound 0) : (inOrder f).QueryBound 0 := by
    induction n with
    | zero => exact Keys.bound_pure ..
    | succ n ih => exact Keys.bound_after (h 0) fun _ => Keys.bound_after (ih _ fun i => h i.succ) fun _ => Keys.bound_pure ..
  exact each _ fun _ => Keys.bound_after (fun _ => trivial) fun _ => Keys.bound_after (Keys.bound_salts _) fun _ => Keys.bound_pure ..

end Proofs.Front
