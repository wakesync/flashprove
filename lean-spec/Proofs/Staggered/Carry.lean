-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Staggered.Lifted

/-! Starting each service when it is first named gives the same views as starting all at once.
So completeness and zero knowledge carry over to the staggered service. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Staggered
open Statements Proofs.Wrapper

/-- One coordinate can be drawn first. -/
theorem inOrder_first (h : Hash) {γ : Type} : ∀ {n} {β : Fin n → Type} (f : ∀ i, RandomizedAlgorithm (β i)) (i) (k : (∀ i, β i) → PMF γ),
    ((inOrder f).run h).bind k = ((f i).run h).bind fun y => ((inOrder f).run h).bind fun g => k (Function.update g i y)
  | 0, _, _, i, _ => i.elim0
  | n + 1, β, f, i, k => by
    simp only [inOrder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
    cases i using Fin.cases with
    | zero => simp only [Fin.update_cons_zero, PMF.bind_const]
    | succ i =>
      refine Eq.trans (congrArg _ (funext fun a => ?_)) (PMF.bind_comm ..)
      simp only [← Fin.cons_update]
      exact inOrder_first h (fun i => f i.succ) i _

section
variable {n : ℕ} {β : Fin n → Type} (f : ∀ i, RandomizedAlgorithm (β i)) (h : Hash) (begun : ∀ i, Option (β i)) {γ : Type} (k : (∀ i, β i) → PMF γ)

/-- The coordinates that are still missing are drawn. -/
def fill : PMF (∀ i, β i) := ((inOrder f).run h).map fun g i => (begun i).getD (g i)

theorem fill_update (i y) : (fill f h (Function.update begun i (some y))).bind k = (fill f h begun).bind fun g => k (Function.update g i y) := by
  simp only [fill, PMF.bind_map]
  refine congrArg _ (funext fun g => congrArg k (funext fun j => ?_))
  obtain rfl | e := eq_or_ne j i <;> simp [*]

theorem fill_first (i) : (fill f h begun).bind k =
    (((begun i).elim (f i) pure).run h).bind fun y => (fill f h begun).bind fun g => k (Function.update g i y) := by
  simp only [fill, PMF.bind_map]
  cases e : begun i
  · rw [inOrder_first h f i]
    refine congrArg _ (funext fun y => congrArg _ (funext fun g => congrArg k (funext fun j => ?_)))
    obtain rfl | ne := eq_or_ne j i <;> simp [*]
  · rw [Option.elim, RandomizedAlgorithm.run_pure, PMF.pure_bind]
    refine congrArg _ (funext fun g => congrArg k (funext fun j => ?_))
    obtain rfl | ne := eq_or_ne j i <;> simp [*]
end

variable {n : ℕ} {P : Fin n → HolographicProtocol} {α : Type} (Z : ∀ i, Service (P i).interface.withRenewals) (draw : RandomizedAlgorithm α)
  (start : α → ∀ i, RandomizedAlgorithm (Commitment × ProofStrings × (Z i).State))
local notation "I" => jointInterface P
local notation "K" => staggeredInterface P

abbrev eager : Service I := Service.together Z (draw >>= fun a => inOrder (start a))

def stateOf (g : ∀ i, Commitment × ProofStrings × (Z i).State) (turns : List (Option (Fin n))) :
    (I).Published × List Bool × (∀ i, (Z i).State) × List (Fin n) :=
  (fun i => ((g i).1, (g i).2.1), turns.map (·.isSome), fun i => (g i).2.2, turns.filterMap id)

theorem stateOf_update (g i) (y : Commitment × ProofStrings × (Z i).State) (s turns) : stateOf Z (Function.update g i (y.1, y.2.1, s)) turns =
    (fun j => ((Function.update g i y j).1, (Function.update g i y j).2.1), turns.map (·.isSome),
      Function.update (fun j => (Function.update g i y j).2.2) i s, turns.filterMap id) := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)) <;>
    obtain rfl | e := eq_or_ne j i <;> simp [stateOf, *]

theorem lazy_steps (h : Hash) (a : α) (sched : ServiceView K → Option (Batch (K).Mode)) (empty : ∀ u i l, sched u = some ⟨.inr i, l⟩ → l = [])
    (adv : Adversary K) : ∀ m u (begun : ∀ i, Option (Commitment × ProofStrings × (Z i).State)) turns, (∀ i, some i ∈ turns → (begun i).isSome) →
    (atHash (Service.staggered Z draw start) h).steps sched adv m u (a, begun, turns) =
      (fill (start a) h begun).bind fun g => (lifted (atHash (eager Z draw start) h)).steps sched adv m u (stateOf Z g turns) := by
  have keeps {begun : ∀ i, Option (Commitment × ProofStrings × (Z i).State)} {turns turns' : List (Option (Fin n))} {i y}
      (inv : ∀ i, some i ∈ turns → (begun i).isSome) (k : ∀ j ≠ i, some j ∈ turns' → some j ∈ turns) (j) (m : some j ∈ turns') :
      (Function.update begun i (some y) j).isSome := by
    obtain rfl | e := eq_or_ne j i
    · simp
    · rw [Function.update_of_ne e]; exact inv j (k j e m)
  induction adv with
  | stop => intros; simp only [World.steps, PMF.bind_const]
  | query i next ih =>
    intro m u begun turns inv
    simp only [World.steps, bind_is, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ _ _ _ inv
  | sample b next ih =>
    intro m u begun turns inv
    simp only [World.steps, bind_is]
    exact Eq.trans (congrArg _ (funext fun x => ih _ _ _ _ _ inv)) (PMF.bind_comm ..)
  | nextBatch next ih =>
    rintro (_ | m) u begun turns inv <;> simp only [World.steps, PMF.bind_const]
    rcases e : sched u with _ | ⟨⟨i, mode⟩ | i, members⟩
    · simp only [PMF.bind_const]
    · rw [fill_first _ _ _ _ i]
      simp only [bind_is, Sum.elim_inl, PMF.bind_map]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine congrArg _ (funext fun y => ?_)
      have inner (g : ∀ i, Commitment × ProofStrings × (Z i).State) (l) :
          ((eager Z draw start).batch (stateOf Z (Function.update g i y) turns).2.2 ⟨i, mode⟩ l).run h = (((Z i).batch y.2.2 mode l).run h).map fun z =>
            (z.1, z.2.1, Function.update (fun j => (Function.update g i y j).2.2) i z.2.2, turns.filterMap id ++ [i]) := by
        refine (RandomizedAlgorithm.run_bind ..).trans ?_
        simp only [Function.update_self]; rfl
      simp only [inner, PMF.bind_map]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine Eq.trans (congrArg _ (funext fun z => ?_)) (PMF.bind_comm ..)
      refine (PMF.pure_bind ..).trans ((ih _ _ _ _ _ (keeps inv fun j ne m => by simpa [ne] using m)).trans ?_)
      rw [fill_update]
      refine congrArg _ (funext fun g => ?_)
      rw [stateOf_update Z g i y, List.map_append, List.filterMap_append]; rfl
    · obtain rfl := empty _ _ _ e
      rw [fill_first _ _ _ _ i]
      simp only [bind_is, Sum.elim_inr, PMF.bind_map, PMF.pure_bind]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine congrArg _ (funext fun y => ?_)
      refine (PMF.pure_bind ..).trans ((ih _ _ _ _ _ (keeps inv fun j ne m => by simpa using m)).trans ?_)
      rw [fill_update]
      refine congrArg _ (funext fun g => ?_)
      simp [stateOf, asked]
  | ask k what next ih =>
    intro m u begun turns inv
    simp only [World.steps, bind_is]
    obtain ⟨e, p⟩ | ⟨i, j, e, p, at', before⟩ := placed_cases turns k
    · have real : ((Service.staggered Z draw start).ask (a, begun, turns) k what).run h = PMF.pure (none, a, begun, turns) := by
        obtain e | e := e <;> simp only [Service.staggered, e] <;> rfl
      simp only [real, stateOf, p, Option.elim, PMF.pure_bind]
      exact ih _ _ _ _ _ inv
    obtain ⟨y, made⟩ := Option.isSome_iff_exists.1 (inv i (List.mem_of_getElem? e))
    have count : ((turns.take k).filterMap id).count i = (turns.take k).count (some i) := by
      induction turns.take k with
      | nil => rfl
      | cons x l ih => cases x <;> simp_all [List.count_cons]
    have real : ((Service.staggered Z draw start).ask (a, begun, turns) k what).run h = (((Z i).ask y.2.2 ((turns.take k).count (some i)) what).run h).map
        fun z => (z.1, a, Function.update begun i (some (y.1, y.2.1, z.2)), turns) := by
      simp only [Service.staggered, e, made]
      exact RandomizedAlgorithm.run_bind ..
    have inner (g : ∀ i, Commitment × ProofStrings × (Z i).State) :
        ((eager Z draw start).ask (stateOf Z (Function.update g i y) turns).2.2 j what).run h = (((Z i).ask y.2.2 ((turns.take k).count (some i)) what).run h).map
          fun z => (z.1, Function.update (fun j => (Function.update g i y j).2.2) i z.2, turns.filterMap id) := by
      simp only [eager, Service.together, stateOf, at', before, count, Function.update_self]
      exact RandomizedAlgorithm.run_bind ..
    have p' g : placed (stateOf Z g turns).2.1 k = some j := p
    rw [fill_first _ _ _ _ i]
    simp only [real, made, p', Option.elim, RandomizedAlgorithm.run_pure, PMF.pure_bind, inner, PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun z => ?_)) (PMF.bind_comm ..)
    refine (ih _ _ _ _ _ (keeps inv fun _ _ => id)).trans ?_
    rw [fill_update]
    refine congrArg _ (funext fun g => ?_)
    rw [stateOf_update Z g i y]; rfl

variable {limits : Limits (jointInterface P).Mode}

theorem real_eq (run : Run K (limitsOf limits)) (h : Hash) :
    ((Service.staggered Z draw start).world.experiment run.scheduler run.adversary run.batchCount).run h =
      (lifted (atHash (eager Z draw start) h)).experiment run.scheduler run.adversary run.batchCount := by
  have lazy : (Service.staggered Z draw start).start.run h = (draw.run h).map fun a => (fun _ => false, (), a, fun _ => none, []) :=
    RandomizedAlgorithm.run_bind ..
  have now : (eager Z draw start).start.run h = ((draw >>= fun a => inOrder (start a)).run h).map fun g =>
      (fun _ => false, fun i => ((g i).1, (g i).2.1), fun i => (g i).2.2, []) := RandomizedAlgorithm.run_bind ..
  rw [run_experiment]
  simp only [World.experiment, bind_is, lazy, now, PMF.bind_map, RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine congrArg _ (funext fun a => ?_)
  exact (lazy_steps Z draw start h a run.scheduler (fun u i l e => List.map_eq_nil_iff.1 (run.fits u _ e)) _ _ _ (fun _ => none) [] fun _ m => (List.not_mem_nil m).elim).trans (PMF.bind_map ..)

variable {Z draw start}

theorem holds {property} (k : HoldsInEveryRun (eager Z draw start) limits property) :
    HoldsInEveryRun (Service.staggered Z draw start) (limitsOf limits) fun h u => ∃ pub, Shows pub u ∧ property h (ahead pub u) := by
  intro run h u m
  obtain ⟨run', F, count, c⟩ := reduces run
  rw [real_eq] at m
  obtain ⟨v, mv, -, pub, rfl, shows⟩ := (c _).left m
  exact ⟨pub, shows, k run' h _ (by rwa [run_experiment, count])⟩

variable {A B : Type}

@[reducible] def simulator (S : ServiceSimulator I A B) : ServiceSimulator K A B where
  State := (I).Published × List Bool × S.State
  start count := (S.start count).map fun x => (x.1, (), x.2.1, [], x.2.2)
  query s i := (S.query s.2.2 i).map fun x => (x.1, s.1, s.2.1, x.2)
  batch s mode l told := mode.elim (fun m => (S.batch s.2.2 m l told).map fun x => (.inl x.1, x.2.1, s.1, s.2.1 ++ [true], x.2.2))
    fun i => PMF.pure (.inr (s.1 i), fun _ => none, s.1, s.2.1 ++ [false], s.2.2)
  ask s k a told := (placed s.2.1 k).elim (PMF.pure (none, s)) fun j => (S.ask s.2.2 j a told).map fun x => (x.1, s.1, s.2.1, x.2)

def leakOf (leak : Batch (I).Mode → PMF (A × B)) (nothing : A × B) (turn : Batch (K).Mode) : PMF (A × B) :=
  turn.mode.elim (leak ⟨·, turn.members⟩) fun _ => PMF.pure nothing

theorem ideal_eq (S : ServiceSimulator I A B) (leak nothing N) (run : Run K (limitsOf limits)) :
    ((simulator S).world (leakOf leak nothing) N).experiment run.scheduler run.adversary run.batchCount =
      (lifted (S.world leak N)).experiment run.scheduler run.adversary run.batchCount := by
  refine Worlds.experiment (V := (simulator S).world (leakOf leak nothing) N) (V' := lifted (S.world leak N)) (R := fun _ s t => ∃ pub σ, ∃ L : List (Option B), s = ((pub, L.map (·.isSome), σ), L.map (·.getD nothing.2)) ∧
    t = (pub, L.map (·.isSome), σ, L.filterMap id)) ⟨?_, rfl, ?_, ?_, ?_⟩ run
  · simp only [ServiceSimulator.world, PMF.map_comp]
    exact Lift.maps fun x => ⟨rfl, trivial, _, _, [], rfl, rfl⟩
  · rintro - _ _ i ⟨pub, σ, L, rfl, rfl⟩
    simp only [ServiceSimulator.world, PMF.map_comp]
    exact Lift.maps fun x => ⟨rfl, _, _, L, rfl, rfl⟩
  · rintro _ _ _ ⟨m | i, members⟩ ⟨pub, σ, L, rfl, rfl⟩ - admits
    · simp only [ServiceSimulator.world, leakOf, Sum.elim_inl, bind_is, pure_is, PMF.bind_map, PMF.map_bind, PMF.pure_map]
      exact Lift.same fun told => Lift.same fun x => Lift.pure ⟨rfl, pub, x.2.2, L ++ [some told.2], by simp, by simp⟩
    · obtain rfl : members = [] := List.map_eq_nil_iff.1 admits
      simp only [ServiceSimulator.world, leakOf, Sum.elim_inr, bind_is, pure_is, PMF.pure_bind]
      exact Lift.pure ⟨rfl, pub, σ, L ++ [none], by simp, by simp⟩
  · rintro _ _ _ k a ⟨pub, σ, L, rfl, rfl⟩ -
    obtain ⟨e | e, p⟩ | ⟨b, j, e, p, at', -⟩ := placed_cases L k
    iterate 2
      simp only [ServiceSimulator.world, List.getElem?_map, e, p, Option.map, Option.elim, PMF.pure_map]
      exact Lift.pure ⟨rfl, _, _, L, rfl, rfl⟩
    simp only [ServiceSimulator.world, List.getElem?_map, e, p, at', Option.map, Option.elim, PMF.map_comp]
    exact Lift.maps fun x => ⟨rfl, _, _, L, rfl, rfl⟩

theorem hides {S : ServiceSimulator I A B} {leak ε} (nothing) (k : ZeroKnowledgeBy S (eager Z draw start) leak limits ε) :
    ZeroKnowledgeBy (simulator S) (Service.staggered Z draw start) (leakOf leak nothing) (limitsOf limits) ε := by
  intro run
  obtain ⟨run', F, count, c⟩ := reduces run
  have image (V) : (lifted V).experiment run.scheduler run.adversary run.batchCount = (V.experiment run'.scheduler run'.adversary run.batchCount).map F :=
    (PMF.map_id _).symm.trans ((c V).map_eq fun _ _ k => k.1)
  obtain ⟨near, consistent⟩ := k run'
  rw [count] at near consistent
  dsimp only
  rw [ideal_eq]
  constructor
  · refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ (F ⁻¹' E)).trans near)
    simp only [Prob, real_eq Z draw start run]
    simp only [image, run_experiment, PMF.toOuterMeasure_map_apply]
  · rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left] at consistent ⊢
    intro u m
    obtain ⟨v, mv, -, pub, rfl, -⟩ := (c _).left m
    exact consistent mv

end Proofs.Staggered
