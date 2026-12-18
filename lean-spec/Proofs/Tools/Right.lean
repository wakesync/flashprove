-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.CoreTools

open Statements KL KL.Eval
namespace Proofs.Tools
theorem first_some {rules : List Scored} {levels : Scored → List (Option ℕ)} {P : Scored → Option ℕ → Prop} [∀ D x, Decidable (P D x)] {a} (h : ∀ D ∈ rules, a ∈ levels D ∧ P D a) :
    ((rules.head?.elim [none] levels).find? fun x => ∀ D ∈ rules, x ∈ levels D ∧ P D x).isSome := by
  cases rules with
  | nil => simp
  | cons D l => exact List.find?_isSome.2 ⟨a, (h D (.head _)).1, decide_eq_true h⟩
theorem answer_some {s M B r score bits} (h : IsValid s M B { r with score } bits) : (referenceAnswer (eval s M) B r).isSome := by
  obtain ⟨w, c, -, z⟩ := h; generalize eval s M = R at *
  have k D (m : D ∈ B.rules) : D.Permits { r with score } ∧ D.IsMet R { r with score } := by
    obtain ⟨⟨name, c'⟩, l, e⟩ := List.mem_filterMap.1 m
    cases c' <;> cases e; exact c name _ l
  unfold referenceAnswer answer; dsimp only
  rw [if_pos ⟨w, fun D m => (k D m).1.2.2, fun e => (z fun n D m => by have : D ∈ B.rules := List.mem_filterMap.2 ⟨_, m, rfl⟩; simp [List.isEmpty_iff.1 e] at this).2⟩]
  obtain ⟨a, p⟩ := Option.isSome_iff_exists.1 (first_some (levels := (·.sum_levels)) (P := fun D x => D.sums r.reply.length (rows r.reply.length (R.gap r)) x) fun D m => ⟨(k D m).1.1, decide_eq_true (k D m).2.1⟩)
  obtain ⟨b, q⟩ := Option.isSome_iff_exists.1 (first_some (levels := (·.outlier_levels)) (P := fun D x => D.counts r.reply.length (rows r.reply.length (R.gap r)) x) fun D m => ⟨(k D m).1.2.1, decide_eq_true (k D m).2.2.1⟩)
  simp only [Option.bind_eq_bind, Option.bind_some, p, q]; rfl
theorem mapM_some {α β} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨_, x⟩ := Option.isSome_iff_exists.1 (h a (.head _)); obtain ⟨_, y⟩ := Option.isSome_iff_exists.1 (mapM_some fun x m => h x (.tail _ m))
    rw [List.mapM_cons, x, y]; rfl
theorem ready_some (E : Bf16.Ends) (L : List (List Bf16.Block)) : (Bf16.ready ⟨E, L⟩).isSome = (L.mapM fun l : List Bf16.Block => l.mapM (Bf16.Block.ready E.context (Bf16.ahead E.context (Bf16.ropes L)))).isSome :=
  Option.isSome_map (f := fun K => (⟨E, K⟩ : Network Bf16.runnable))
theorem served_some {M : Eval.LanguageModel} (h : HasNoComputedTable M) : M.served.isSome := by
  cases M with
  | hybrid | general => rfl
  | transformer N =>
    rw [Eval.LanguageModel.served, if_pos]; · rfl
    refine List.all_eq_true.2 fun R m => ?_; obtain ⟨b, i, e⟩ := List.mem_filterMap.1 (List.mem_dedup.1 m); obtain ⟨l, j, i⟩ := List.mem_flatten.1 i
    cases b; swap; · cases e
    obtain ⟨e, n⟩ := Option.filter_eq_some_iff.1 e; refine (h l j _ _ i R e ?_).elim
    obtain ⟨T, _⟩ := R; cases T <;> first | rfl | cases n
  | bf16 N =>
    refine Option.isSome_map.trans ((ready_some N.ends N.layers).trans ?_)
    refine mapM_some fun l j => mapM_some fun ⟨n, b⟩ i => ?_
    cases b <;> try rfl
    rename_i A; have := h l j _ i A rfl; obtain ⟨_, _, p, _⟩ := A; cases p <;> first | rfl | cases this
end Proofs.Tools

open Proofs.Tools in
theorem Proved.specToolsAreRight : delta% Statements.Goal.specToolsAreRight := by
  refine ⟨fun s t e => ?_, fun s => ⟨fun S N => (N.fits_iff s).trans (by simp [Network.IsMemberWith]), fun M x h => ?_, fun text B => ?_, fun m h M => ?_, fun M => ⟨fun ahead => ⟨fun R e => ?_, fun h => (Option.isSome_map ..).trans (served_some h)⟩,
    fun blocks r => ⟨fun _ e => ?_, fun score bits => answer_some⟩⟩⟩⟩
  · obtain ⟨h, e⟩ := Option.ite_none_right_eq_some.1 e; cases e; exact resolved_eq h
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨X, e, a⟩ := (Option.any_eq_true ..).mp a
    exact Eval.LanguageModel.served_member e (of_decide_eq_true a) (Dsl.ok_of (of_decide_eq_true b))
  · rw [testBlock, decide_eq_true_eq, ConstraintSet.fits_iff]; rfl
  · unfold testText at h; cases e : fitsTight m s <;> rw [e] at h; · cases h
    exact fun u => IsMember.of_fitsTight e (by cases M <;> exact u)
  · obtain ⟨X, x, rfl⟩ := Option.map_eq_some_iff.1 e; exact Eval.LanguageModel.served_on x _
  · simp only [referenceAnswer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.mem_def] at e
    obtain ⟨x, e, a, p, b, q, ⟨⟩⟩ := e; exact ⟨_, rfl, answer_holds e p q⟩
