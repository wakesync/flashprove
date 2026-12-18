-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RecastBegun.lean: to write files anew service by service, or over all services at once, gives the same views. No protocol is named. -/
import KL.RecastAll
import KL.FinalBegun
noncomputable section
open scoped Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Function
open Kits (together)
def Service.Same {I : Interface} (s s' : Service I) : Prop := ∀ h scheduler adversary n, (s.world.experiment scheduler adversary n).run h = (s'.world.experiment scheduler adversary n).run h
theorem Service.Same.holds {I : Interface} {s s' : Service I} (e : s.Same s') {limits Q} (k : HoldsInEveryRun s' limits Q) : HoldsInEveryRun s limits Q := fun run h v m => k run h v (e .. ▸ m)
theorem Service.Same.hides {I : Interface} {s s' : Service I} (e : s.Same s') {A B} {sim : ServiceSimulator I A B} {leak limits ε} (k : ZeroKnowledgeBy sim s' leak limits ε) : ZeroKnowledgeBy sim s leak limits ε := fun run => by
  have := k run; unfold VerifiableInference.Prob at this ⊢; simp only [e _ _ _ _]; exact this
namespace Recast
variable {n : ℕ} {I : Interface} {T M : Fin n → Type} {P F N : Type} (R : ∀ i, Recast (I.moded (T i)) (M i) P F) {part : F → I.Part → I.Part}
/-- A service's start, then the first program. -/
def outset {i} {σ : Type} (a : RandomizedOracleAlgorithm (Commitment × I.Published × σ)) : RandomizedOracleAlgorithm (Commitment × P × (R i).Known × List F × σ) :=
  a.bind fun x => ((R i).start x.1 x.2.1).asExperimentStep.bind fun k => .done (x.1, (R i).shows x.2.1 k, k, [], x.2.2)
def own (i : Fin n) (who : List (Fin n)) (files : List F) : List F := (who.zip files).filterMap fun x => if x.1 = i then some x.2 else none
theorem own_at {i : Fin n} : ∀ {who} {files : List F} {t}, who[t]? = some i → (own i who files)[(who.take t).count i]? = files[t]?
  | _ :: _, [], _, _ => by simp [own]
  | _ :: _, _ :: _, 0, e => by cases e; simp [own]
  | j :: _, _ :: files, t + 1, e => by
    have := own_at (t := t) (files := files) e
    by_cases c : j = i
    · subst c; simpa [own] using this
    · simpa [own, c, List.count_cons_of_ne c] using this
theorem own_more {who} {files : List F} (e : who.length = files.length) (i j : Fin n) (f) : own j (who ++ [i]) (files ++ [f]) = own j who files ++ if i = j then [f] else [] := by
  unfold own; rw [List.zip_append e, List.filterMap_append]; split <;> simp [*]
variable {R}
theorem together_same (same : ∀ i, (R i).part = part) (s : ∀ i, Service (I.moded (T i))) (draw : RandomizedOracleAlgorithm N) (a : ∀ i, N → RandomizedOracleAlgorithm (Commitment × I.Published × (s i).State))
    (route) (change : (Σ i, M i) → ClientRequest → ClientRequest) :
    (KL.routed (I := (I.as Unit P F).all M) route (together (I := I.as Unit P F) draw (fun i => ((s i).recast (R i)).onRequests fun m => change ⟨i, m⟩) fun i ν => outset R (a i ν))).Same
      (KL.routed (I := (I.as Unit P F).all M) route (((together draw s a).recast (all R part)).onRequests change)) := fun h scheduler adversary k => by
  rw [World.experiment_at, World.experiment_at]
  have alike : Drawn.Alike ((KL.routed (I := (I.as Unit P F).all M) route (together (I := I.as Unit P F) draw (fun i => ((s i).recast (R i)).onRequests fun m => change ⟨i, m⟩) fun i ν => outset R (a i ν))).world.at h)
      ((KL.routed (I := (I.as Unit P F).all M) route (((together draw s a).recast (all R part)).onRequests change)).world.at h)
      (fun x y => x = (fun i => (y.1 i, own i y.2.2.2 y.2.1, y.2.2.1 i), y.2.2.2) ∧ y.2.2.2.length = y.2.1.length) fun _ => True := by
    refine ⟨fun U G next => ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · have e ν := Star.each_map (h := h) (h' := h) (f := (a · ν)) (g := fun i => outset R (a i ν)) (fun i x => let k := ((R i).start x.1 x.2.1).evaluate h; (x.1, (R i).shows x.2.1 k, k, [], x.2.2)) fun i => by
        simp only [outset, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run]; rfl
      simp only [World.at, Service.world, KL.routed, Kits.together, Service.onRequests, Service.recast, all, bind, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, e, PMF.bind_map, DeterministicOracleAlgorithm.evaluate_each]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => (PMF.pure_bind ..).trans (next _ _ _ _ (by exact ⟨rfl, rfl⟩))))
    · rintro _ y x U G ⟨rfl, e⟩ next; exact (PMF.pure_bind ..).trans ((next _ _ _ ⟨rfl, e⟩).trans (PMF.pure_bind ..).symm)
    · rintro _ ⟨k, files, σ, who⟩ b U G - ⟨rfl, e⟩ next
      simp only [World.at, Service.world, KL.routed, Kits.together, Service.all, Service.onRequests, Service.recast, all, bind, pure, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
      refine congrArg _ (funext fun z => next _ _ _ ?_)
      refine ⟨Prod.ext (funext fun j => ?_) rfl, by simpa using e⟩
      dsimp only; rw [own_more e]
      by_cases c : j = (route b.mode (b.members.map (·.1))).1
      · subst c; simp
      · simp [c, Ne.symm c]
    · rintro _ ⟨k, files, σ, who⟩ t ask U G ⟨rfl, e⟩ next
      simp only [World.at, Service.world, KL.routed, Kits.together, Service.all, Service.onRequests, Service.recast, all, bind]
      cases u : who[t]? with
      | none =>
        simp only [Option.elim_none, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, Option.map_none, Option.bind_fun_none]
        exact next _ _ _ (by exact ⟨rfl, e⟩)
      | some i =>
        simp only [Option.elim_some, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, own_at u, same]
        refine congrArg _ (funext fun z => next _ _ _ ?_)
        refine ⟨Prod.ext (funext fun j => ?_) rfl, e⟩
        by_cases c : j = i
        · subst c; simp
        · simp [c]
  exact alike.start _ _ fun c p x y r => alike.steps (fun _ _ _ => trivial) _ _ _ x y r
end Recast
end VerifiableInference
