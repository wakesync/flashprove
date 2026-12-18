-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceBegun.lean: services that each make their first step when they begin give the views of one first step for all. No protocol is named. -/
import KL.RecastBegun
import KL.RecastBehind
noncomputable section
open scoped Classical
namespace VerifiableInference.Recast
open FlashProve FlashProve.Compiler Ride Function
open Kits (together)
variable {n : ℕ} {I : Interface} {T M : Fin n → Type} {P F N Z : Type} (make : Fin n → DeterministicOracleAlgorithm Z) (s : ∀ i, Z → Service (I.moded (T i))) (R : ∀ i, Z → Recast (I.moded (T i)) (M i) P F)
  (back : ∀ i, T i → M i) (part : F → I.Part → I.Part) (same : ∀ i z, (R i z).back = back i) (a : ∀ i z, N → RandomizedOracleAlgorithm (Commitment × I.Published × (s i z).State))
abbrev eachAfter (i) : Service ((I.also Z).moded (T i)) := Service.after (make i).asExperimentStep (s i)
abbrev eachBehind (i) : Recast ((I.also Z).moded (T i)) (M i) P F := behind (R i) (back i) part (same i) fun _ => id
/-- The first step of one service, and its start. -/
def firstThen (i) (ν : N) : RandomizedOracleAlgorithm (Commitment × (I.Published × Z) × (eachAfter make s i).State) := (make i).asExperimentStep.bind fun z => (a i z ν).bind fun y => .done (y.1, (y.2.1, z), ⟨z, y.2.2⟩)
theorem behind_same (draw : RandomizedOracleAlgorithm N) (route) (change : (Σ i, M i) → ClientRequest → ClientRequest) {back' same'} :
    (KL.routed (I := (I.as Unit P F).all M) route (((together (I := I.also Z) draw (eachAfter make s) (firstThen make s a)).recast (all (I := I.also Z) (eachBehind R back part same) part)).onRequests change)).Same
      (KL.routed (I := (I.as Unit P F).all M) route (((Service.after (DeterministicOracleAlgorithm.each make).asExperimentStep fun y => together draw (fun i => s i (y i)) fun i => a i (y i)).recast
        (behind (fun y : Fin n → Z => all (fun i => R i (y i)) part) back' part same' fun _ => id)).onRequests change)) := fun h scheduler adversary k => by
  rw [World.experiment_at, World.experiment_at]
  have alike : Drawn.Alike ((KL.routed (I := (I.as Unit P F).all M) route (((together (I := I.also Z) draw (eachAfter make s) (firstThen make s a)).recast (all (I := I.also Z) (eachBehind R back part same) part)).onRequests change)).world.at h)
      ((KL.routed (I := (I.as Unit P F).all M) route (((Service.after (DeterministicOracleAlgorithm.each make).asExperimentStep fun y => together draw (fun i => s i (y i)) fun i => a i (y i)).recast
        (behind (fun y : Fin n → Z => all (fun i => R i (y i)) part) back' part same' fun _ => id)).onRequests change)).world.at h)
      (fun x z => ∃ (y : Fin n → Z) (k : ∀ i, (R i (y i)).Known) (files : List F) (σ : ∀ i, (s i (y i)).State) (who : List (Fin n)), x = (fun i => ⟨y i, k i⟩, files, fun i => ⟨y i, σ i⟩, who) ∧ z = (⟨y, k⟩, files, ⟨y, σ, who⟩)) fun _ => True := by
    have moved (y : Fin n → Z) (σ : ∀ i, (s i (y i)).State) (j v) : update (fun i => (⟨y i, σ i⟩ : (eachAfter make s i).State)) j ⟨y j, v⟩ = fun i => ⟨y i, update σ j v i⟩ := funext fun i => by
      by_cases c : i = j
      · subst c; simp
      · simp [c]
    refine ⟨fun U G next => ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · have e ν := Star.each_map (h := h) (h' := h) (f := fun i => a i ((make i).evaluate h) ν) (g := fun i => firstThen make s a i ν) (fun i y => (y.1, (y.2.1, (make i).evaluate h), ⟨(make i).evaluate h, y.2.2⟩)) fun i => by
        simp only [firstThen, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run]; rfl
      simp only [World.at, Service.world, KL.routed, Kits.together, Service.onRequests, Service.recast, Service.after, all, behind, bind, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, e, PMF.bind_map, DeterministicOracleAlgorithm.evaluate_each]
      refine congrArg _ (funext fun ν => (congrArg (PMF.bind · _) (e ν)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun x => ?_))))
      let y i := (make i).evaluate h; let k i := ((R i (y i)).start (x i).1 (x i).2.1).evaluate h
      refine (congrArg (fun w : ∀ i, Σ z, (R i z).Known => U (default, fun i => ((x i).1, (R i (w i).1).shows (x i).2.1 (w i).2), w, [], fun i => ⟨y i, (x i).2.2⟩, [])) (funext fun i => (through_evaluate_bind .. : _ = ⟨y i, k i⟩))).trans ?_
      have b : DeterministicOracleAlgorithm.evaluate h ((DeterministicOracleAlgorithm.each fun i => (R i (y i)).start (x i).1 (x i).2.1).bind fun u => pure (⟨y, u⟩ : Σ y : Fin n → Z, ∀ i, (R i (y i)).Known)) = ⟨y, k⟩ := by
        rw [through_evaluate_bind, DeterministicOracleAlgorithm.evaluate_each]; rfl
      refine (next _ _ _ _ ⟨y, k, [], _, [], rfl, rfl⟩).trans (.symm ?_)
      exact congrArg (fun w : Σ y : Fin n → Z, ∀ i, (R i (y i)).Known => G (default, fun i => ((x i).1, (R i (w.1 i)).shows (x i).2.1 (w.2 i)), w, [], ⟨y, fun i => (x i).2.2, []⟩))
        (b : _ = ⟨y, k⟩)
    · rintro _ _ x U G ⟨y, k, files, σ, who, rfl, rfl⟩ next; exact (PMF.pure_bind ..).trans ((next _ _ _ ⟨y, k, files, σ, who, rfl, rfl⟩).trans (PMF.pure_bind ..).symm)
    · rintro _ _ b U G - ⟨y, k, files, σ, who, rfl, rfl⟩ next
      simp only [World.at, Service.world, KL.routed, Kits.together, Service.all, Service.onRequests, Service.recast, Service.after, all, behind, bind, pure, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
      exact congrArg _ (funext fun z => next _ _ _ ⟨y, k, _, _, _, by erw [moved]; rfl, rfl⟩)
    · rintro _ _ t ask U G ⟨y, k, files, σ, who, rfl, rfl⟩ next
      simp only [World.at, Service.world, KL.routed, Kits.together, Service.all, Service.onRequests, Service.recast, Service.after, all, behind, bind]
      cases u : who[t]? with
      | none =>
        simp only [Option.elim_none, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
        exact next _ _ _ ⟨y, k, files, σ, who, rfl, rfl⟩
      | some i =>
        simp only [Option.elim_some, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
        exact congrArg _ (funext fun z => next _ _ _ ⟨y, k, _, _, _, by erw [moved]; rfl, rfl⟩)
  exact alike.start _ _ fun c p x y r => alike.steps (fun _ _ _ => trivial) _ _ _ x y r
variable {make s R back part same a} in
theorem behind_few {b c d e} (m : ∀ i, (make i).asExperimentStep.QueryBound b) (k : ∀ i z, (∀ ν, (a i z ν).QueryBound c) ∧ ∀ σ, (∀ m l, ((s i z).batch σ m l).QueryBound c) ∧ ∀ t y, ((s i z).part σ t y).QueryBound 0)
    (adds : ∀ i z, (R i z).Asks d e) (le : e ≤ d) (i) (change : M i → ClientRequest → ClientRequest) : let u := ((eachAfter make s i).recast (eachBehind R back part same i)).onRequests change
    (∀ ν, (outset (I := I.also Z) (eachBehind R back part same) (i := i) (firstThen make s a i ν)).QueryBound (b + c + d)) ∧ ∀ σ, (∀ m l, (u.batch σ m l).QueryBound (b + c + d)) ∧ ∀ t y, (u.part σ t y).QueryBound 0 :=
  ⟨fun ν => ManyProofsKit.qb_bind (ManyProofsKit.qb_bind (m i) fun z => qb_done ((k i z).1 ν) _) fun _ => qb_done ((Asks.behind (adds i)).1 ..) _,
    fun _ => ⟨fun _ _ => ManyProofsKit.qb_mono (show c + e ≤ _ by omega) (ManyProofsKit.qb_bind (qb_done (((k i _).2 _).1 ..) _) fun _ => qb_done ((adds i _).2 ..) _), fun _ _ => qb_done (qb_done (((k i _).2 _).2 ..) _) _⟩⟩
end VerifiableInference.Recast
