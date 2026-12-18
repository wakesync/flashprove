-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Algorithms
import Proofs.Prover.Coupled
import Proofs.Standard.Service

/-! At a fixed hash function a service is a world of distributions. Two such worlds whose steps
are coupled give the same views. -/

noncomputable section
open scoped ENNReal
namespace Proofs.Wrapper
open Statements
variable {α β : Type} {I : Interface}

/-- No continuation that respects `R` tells `μ` from `ν`. -/
def Lift (R : α → β → Prop) (μ : PMF α) (ν : PMF β) : Prop :=
  ∀ (γ : Type) (f : α → PMF γ) (g : β → PMF γ), (∀ a b, R a b → f a = g b) → μ.bind f = ν.bind g

theorem bind_congr_support {μ : PMF α} {f g : α → PMF β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  refine tsum_congr fun a => ?_
  by_cases z : μ a = 0
  · simp [z]
  · rw [h a z]

theorem Lift.of_coupling {R : α → β → Prop} {μ ν} (h : Proofs.Prover.Coupled R μ ν) : Lift R μ ν := by
  obtain ⟨γ, rfl, rfl, h⟩ := h
  intro _ f g e
  rw [PMF.bind_map, PMF.bind_map]
  exact bind_congr_support fun z m => e _ _ (h z m)

theorem Lift.pure {R : α → β → Prop} {a b} (h : R a b) : Lift R (PMF.pure a) (PMF.pure b) := fun _ f g e => by
  rw [PMF.pure_bind, PMF.pure_bind, e a b h]

theorem Lift.bind {α' β' : Type} {R : α → β → Prop} {S : α' → β' → Prop} {μ ν f g} (h : Lift R μ ν)
    (k : ∀ a b, R a b → Lift S (f a) (g b)) : Lift S (μ.bind f) (ν.bind g) := fun _ f' g' e => by
  rw [PMF.bind_bind, PMF.bind_bind]
  exact h _ _ _ fun a b r => k a b r _ _ _ e

theorem Lift.same {γ : Type} {R : α → β → Prop} {μ : PMF γ} {f g} (k : ∀ x, Lift R (f x) (g x)) :
    Lift R (μ.bind f) (μ.bind g) := fun _ f' g' e => by
  rw [PMF.bind_bind, PMF.bind_bind]
  exact congrArg _ (funext fun x => k x _ _ _ e)

theorem Lift.maps {γ : Type} {R : α → β → Prop} {μ : PMF γ} {f g} (k : ∀ x, R (f x) (g x)) :
    Lift R (μ.map f) (μ.map g) := Lift.same fun x => Lift.pure (k x)

theorem bind_is (μ : PMF α) (f : α → PMF β) : μ >>= f = μ.bind f := rfl
theorem pure_is (a : α) : (Pure.pure a : PMF α) = PMF.pure a := rfl

/-- A service at one hash function. -/
@[reducible] def atHash (S : Service I) (h : Hash) : World PMF I where
  State := S.State
  start := S.start.run h
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query s input := PMF.pure (h input, s)
  batch s b := ((S.batch s b.mode (b.members.map (·.1))).run h).map fun x =>
    ((b.mode, x.1, (b.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, x.2.1 m.2)), x.2.2)
  ask s k a := (S.ask s k a).run h

theorem run_steps (S : Service I) (h : Hash) (sched) (a : Adversary I) : ∀ n u (s : S.State),
    (S.world.steps sched a n u s).run h = (atHash S h).steps sched a n u s := by
  induction a with
  | stop => intros; rfl
  | query i next ih =>
    intro n u s
    exact (ih _ _ _ _).trans (by simp only [World.steps, bind_is, PMF.pure_bind])
  | sample b next ih =>
    intro n u s
    exact congrArg (PMF.bind _) (funext fun x => ih x _ _ _)
  | nextBatch next ih =>
    rintro (_ | n) u s
    · rfl
    simp only [World.steps]
    cases sched u with
    | none => rfl
    | some b =>
      refine (RandomizedAlgorithm.run_bind _ _ _).trans ?_
      exact congr (congrArg PMF.bind (RandomizedAlgorithm.run_bind _ _ _)) (funext fun x => ih _ _ _ _)
  | ask k what next ih =>
    intro n u s
    exact (RandomizedAlgorithm.run_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun x => ih _ _ _ _))

theorem run_experiment (S : Service I) (h : Hash) (sched adv n) :
    (S.world.experiment sched adv n).run h = (atHash S h).experiment sched adv n :=
  (RandomizedAlgorithm.run_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => run_steps S h _ _ _ _ _))

/-- `R n` relates the states of two worlds after `n` batches. -/
structure Worlds (V V' : World PMF I) (limits : Limits I.Mode) (R : ℕ → V.State → V'.State → Prop) : Prop where
  start : Lift (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ R 0 x.2.2 y.2.2) V.start V'.start
  draw : V.draw = V'.draw
  query : ∀ n s s' i, R n s s' → Lift (fun x y => x.1 = y.1 ∧ R n x.2 y.2) (V.query s i) (V'.query s' i)
  batch : ∀ n s s' b, R n s s' → n < limits.batches → limits.admits b.mode (b.members.map (·.1)) →
    Lift (fun x y => x.1 = y.1 ∧ R (n + 1) x.2 y.2) (V.batch s b) (V'.batch s' b)
  bitCheck : ∀ n s s' k a, R n s s' → k < n → Lift (fun x y => x.1 = y.1 ∧ R n x.2 y.2) (V.ask s k a) (V'.ask s' k a)

theorem Worlds.experiment {V V' : World PMF I} {limits R} (c : Worlds V V' limits R) (run : Run I limits) :
    V.experiment run.scheduler run.adversary run.batchCount = V'.experiment run.scheduler run.adversary run.batchCount := by
  have steps (a : Adversary I) : ∀ q r seen n u s s', a.Bounded q r seen → seen + n ≤ limits.batches → R seen s s' →
      V.steps run.scheduler a n u s = V'.steps run.scheduler a n u s' := by
    induction a with
    | stop => intros; rfl
    | query i next ih =>
      intro q r seen n u s s' B le h
      refine c.query _ _ _ i h _ _ _ ?_
      rintro ⟨x, t⟩ ⟨_, t'⟩ ⟨⟨⟩, h⟩
      exact ih _ _ _ _ _ _ _ _ (B.2 _) le h
    | sample b next ih =>
      intro q r seen n u s s' B le h
      simp only [World.steps, c.draw]
      exact congrArg _ (funext fun x => ih _ _ _ _ _ _ _ _ (B x) le h)
    | nextBatch next ih =>
      rintro q r seen (_ | n) u s s' B le h
      · rfl
      simp only [World.steps]
      cases e : run.scheduler u with
      | none => rfl
      | some b =>
        refine c.batch _ _ _ b h (by omega) (run.fits u b e) _ _ _ ?_
        rintro ⟨x, t⟩ ⟨_, t'⟩ ⟨⟨⟩, h⟩
        exact ih _ _ _ _ _ _ _ _ (B _) (by omega) h
    | ask k what next ih =>
      intro q r seen n u s s' B le h
      refine c.bitCheck _ _ _ k what h B.2.1 _ _ _ ?_
      rintro ⟨x, t⟩ ⟨_, t'⟩ ⟨⟨⟩, h⟩
      exact ih _ _ _ _ _ _ _ _ (B.2.2 _) le h
  refine c.start _ _ _ ?_
  rintro ⟨x, p, t⟩ ⟨_, _, t'⟩ ⟨⟨⟩, ⟨⟩, h⟩
  exact steps _ _ _ _ _ _ _ _ (run.bounded _ _) (by simpa using run.few) h

/-- Two services give the same views in every run, at every hash function. -/
def SameViews (S S' : Service I) (limits : Limits I.Mode) : Prop := ∀ (run : Run I limits) (h : Hash),
  (S.world.experiment run.scheduler run.adversary run.batchCount).run h =
    (S'.world.experiment run.scheduler run.adversary run.batchCount).run h

/-- At the hash function `h`, `R n` relates the states of two services after `n` batches. -/
structure Couples (S S' : Service I) (limits : Limits I.Mode) (h : Hash) (R : ℕ → S.State → S'.State → Prop) : Prop where
  start : Proofs.Prover.Coupled (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ R 0 x.2.2 y.2.2) (S.start.run h) (S'.start.run h)
  batch : ∀ n s s' mode requests, R n s s' → n < limits.batches → limits.admits mode requests →
    Proofs.Prover.Coupled (fun x y => x.1 = y.1 ∧ (∀ i < requests.length, x.2.1 i = y.2.1 i) ∧ R (n + 1) x.2.2 y.2.2)
      ((S.batch s mode requests).run h) ((S'.batch s' mode requests).run h)
  bitCheck : ∀ n s s' k a, R n s s' → k < n →
    Proofs.Prover.Coupled (fun x y => x.1 = y.1 ∧ R n x.2 y.2) ((S.ask s k a).run h) ((S'.ask s' k a).run h)

variable {S S' S'' : Service I} {limits limits' : Limits I.Mode}

theorem SameViews.of_couples (c : ∀ h, ∃ R, Couples S S' limits h R) : SameViews S S' limits := fun run h => by
  obtain ⟨R, c⟩ := c h
  rw [run_experiment, run_experiment]
  refine Worlds.experiment (V := atHash S h) (V' := atHash S' h) (R := R) ⟨.of_coupling c.start, rfl, fun _ _ _ _ r => .pure ⟨rfl, r⟩, fun n s s' b r lt ad => ?_,
    fun n s s' k a r lt => .of_coupling (c.bitCheck n s s' k a r lt)⟩ run
  refine (Lift.of_coupling (c.batch n s s' _ _ r lt ad)).bind fun x y e => .pure ⟨?_, e.2.2⟩
  refine congrArg (Prod.mk _) (Prod.ext e.1 (List.map_congr_left fun m mem => congrArg _ (e.2.1 _ ?_)))
  simpa using List.snd_lt_of_mem_zipIdx (List.mem_filter.1 mem).1

/-- The first limits allow no more than the second. -/
structure Within (limits limits' : Limits I.Mode) : Prop where
  admits : ∀ mode requests, limits.admits mode requests → limits'.admits mode requests
  batches : limits.batches ≤ limits'.batches
  queries : limits.queries ≤ limits'.queries
  bitChecks : limits.asks ≤ limits'.asks

theorem Within.noBitChecks (limits : Limits I.Mode) : Within (I := I) { limits with asks := 0 } limits :=
  ⟨fun _ _ h => h, le_rfl, le_rfl, Nat.zero_le _⟩

theorem bounded_mono (a : Adversary I) : ∀ {q q' r r' seen}, q ≤ q' → r ≤ r' → a.Bounded q r seen → a.Bounded q' r' seen := by
  induction a with
  | stop => intros; trivial
  | query i next ih => exact fun hq hr B => ⟨B.1.trans_le hq, fun x => ih x (by omega) hr (B.2 x)⟩
  | sample b next ih => exact fun hq hr B x => ih x hq hr (B x)
  | nextBatch next ih => exact fun hq hr B x => ih x hq hr (B x)
  | ask k what next ih => exact fun hq hr B => ⟨B.1.trans_le hr, B.2.1, fun x => ih x hq (by omega) (B.2.2 x)⟩

def Within.run (w : Within limits limits') (run : Run I limits) : Run I limits' :=
  ⟨run.scheduler, run.adversary, run.batchCount, fun u b e => w.admits _ _ (run.fits u b e),
    fun c p => bounded_mono _ w.queries w.bitChecks (run.bounded c p), run.few.trans w.batches⟩

theorem Within.holdsInEveryRun (w : Within limits limits') {property} (h : HoldsInEveryRun S limits' property) :
    HoldsInEveryRun S limits property := fun run => h (w.run run)

theorem Within.zeroKnowledgeBy (w : Within limits limits') {A B : Type} {sim : ServiceSimulator I A B} {leak ε ε'}
    (h : ZeroKnowledgeBy sim S leak limits' ε') (le : ε' ≤ ε) : ZeroKnowledgeBy sim S leak limits ε :=
  fun run => ⟨(h (w.run run)).1.trans le, (h (w.run run)).2⟩

namespace SameViews
theorem symm (e : SameViews S S' limits) : SameViews S' S limits := fun run h => (e run h).symm
theorem trans (e : SameViews S S' limits) (e' : SameViews S' S'' limits) : SameViews S S'' limits :=
  fun run h => (e run h).trans (e' run h)
theorem mono (e : SameViews S S' limits') (w : Within limits limits') : SameViews S S' limits := fun run => e (w.run run)

theorem prob (e : SameViews S S' limits) (run : Run I limits) :
    Prob (S.world.experiment run.scheduler run.adversary run.batchCount) =
      Prob (S'.world.experiment run.scheduler run.adversary run.batchCount) := by
  funext s; simp only [Prob, e run]

theorem holdsInEveryRun (e : SameViews S S' limits) (property) :
    HoldsInEveryRun S limits property ↔ HoldsInEveryRun S' limits property :=
  forall₂_congr fun run h => by rw [e run h]

theorem zeroKnowledgeBy (e : SameViews S S' limits) {A B : Type} (sim : ServiceSimulator I A B) (leak ε) :
    ZeroKnowledgeBy sim S leak limits ε ↔ ZeroKnowledgeBy sim S' leak limits ε :=
  forall_congr' fun run => by rw [e.prob run]
end SameViews

theorem distance_via (a b c : Set α → ℝ≥0∞) :
    statisticalDistance a b ≤ statisticalDistance a c + statisticalDistance b c := by
  refine iSup_le fun s => ?_
  have l (x : Set α → ℝ≥0∞) : max (x s - c s) (c s - x s) ≤ statisticalDistance x c :=
    le_iSup (fun s => max (x s - c s) (c s - x s)) s
  refine max_le (tsub_le_tsub_add_tsub.trans (add_le_add (le_of_max_le_left (l a)) (le_of_max_le_right (l b)))) ?_
  rw [add_comm]
  exact tsub_le_tsub_add_tsub.trans (add_le_add (le_of_max_le_left (l b)) (le_of_max_le_right (l a)))

variable {A B : Type} {sim : ServiceSimulator I A B} {leak leak' : Batch I.Mode → PMF (A × B)} {ε ε' : ℝ≥0∞}

theorem lookAlike (z : ZeroKnowledgeBy sim S leak limits ε) (z' : ZeroKnowledgeBy sim S' leak' limits ε') :
    LookAlike S S' leak leak' limits (ε + ε') := LookAlike_eq_old ▸ show LookAlike_old _ _ _ _ _ _ from fun run run' adv count same => by
  have steps (k) (a : Adversary I) : ∀ n u s,
      (sim.world leak k).steps run.scheduler a n u s = (sim.world leak' k).steps run'.scheduler a n u s := by
    induction a with
    | stop => intros; rfl
    | query i next ih => exact fun n u s => congrArg (PMF.bind _) (funext fun x => ih _ _ _ _)
    | sample b next ih => exact fun n u s => congrArg (PMF.bind _) (funext fun x => ih _ _ _ _)
    | ask k what next ih => exact fun n u s => congrArg (PMF.bind _) (funext fun x => ih _ _ _ _)
    | nextBatch next ih =>
      rintro (_ | n) u s
      · rfl
      have e := same u
      simp only [World.steps]
      generalize run.scheduler u = x at e ⊢
      generalize run'.scheduler u = y at e ⊢
      rcases x with _ | b <;> rcases y with _ | b' <;> simp only [Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at e
      · rfl
      have : (sim.world leak k).batch s b = (sim.world leak' k).batch s b' := by
        simp only [ServiceSimulator.world, e.1, e.2.1, e.2.2]
      dsimp only
      rw [this]
      exact congrArg (PMF.bind _) (funext fun x => ih _ _ _ _)
  have ideal : (sim.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      (sim.world leak' run'.batchCount).experiment run'.scheduler run'.adversary run'.batchCount := by
    rw [adv, count]
    exact congrArg (PMF.bind _) (funext fun x => steps _ _ _ _ _)
  exact (distance_via _ _ _).trans (add_le_add (z run).1 (ideal ▸ (z' run').1))

end Proofs.Wrapper
