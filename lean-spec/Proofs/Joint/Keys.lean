-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Servers
import Proofs.Late.Sites
import Proofs.MasterRuns.Asks

/-! How many queries an installation makes, and the step from one choice of tables to the drawn and keyed services. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal
namespace Proofs.Joint
open Statements Proofs.Sites
open Proofs.Keys (Asks bound_bind bound_before bound_after bound_mono bound_pure bound_salts price price_le drawnSimulator keys_hides)
attribute [local irreducible] drawSalts withWorkFallback

theorem bound_searches {S : Statements.Searches} (few : S.count ≤ 16) (M) : (S.prove M).QueryBound (2 ^ 54) :=
  bound_mono (bound_inOrder (q := 0) fun j => (j.cast S.none).elim0) (by omega)

theorem bound_ties {n files plans} (X : @Ties n files plans) (few : X.count ≤ 32) {own} (M : X.Matrices own) (kept) : (X.prove M kept).QueryBound (2 ^ 60) := by
  have masters : X.masters ≤ X.count := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective X.makes)
  unfold Ties.prove
  exact bound_mono (bound_bind (bound_inOrder fun _ => MasterRuns.bound_release _ _) fun _ =>
    bound_before (bound_inOrder fun _ => MasterRuns.bound_under _ _ _ _ _ _ _) fun _ => bound_pure _ _) (by omega)

variable {n : ℕ} {V : Installation n}

variable (V) in
/-- What the count of queries needs of Installation.Fit. -/
def Small : Prop := V.coServices.count ≤ 16 ∧ V.judges ≤ 16 ∧ V.ties.count ≤ 32

theorem Small.of {s} (fit : V.Fit s) (sites : ∀ i, .inl i ∈ s) (judges : V.judges ≤ 16) : Small V :=
  ⟨le_trans (by simpa using Finset.card_le_card_of_injOn (s := .univ) Sum.inl (fun i _ => sites i) Sum.inl_injective.injOn) fit.1, judges, fit.2.2.1.1⟩

theorem Small.ofAll (fit : V.Fit .univ) : Small V :=
  .of fit (fun _ => Finset.mem_univ _) (by have : V.coServices.count + V.judges ≤ 16 := (by simpa using fit.1); omega)

theorem service_asksBy (small : Small V) (S y c) {draw searches run} (ties : ∀ kept, (V.ties.prove y.masters kept run).QueryBound (2 ^ 60)) (drawn : RandomizedAlgorithm.QueryBound draw 0) (found : RandomizedAlgorithm.QueryBound searches (2 ^ 54)) :
    Asks (V.service S y c draw searches run) (2 ^ 61) (5 * 2 ^ 53) := by
  choose links linked cheap using server_cheap c y
  have each i := (cheap i).renewing (linked i) (V.server i).bound (y.own i)
  refine ⟨?_, fun ⟨_, _⟩ ⟨i, m⟩ r => ?_, fun ⟨_, _⟩ _ _ => ?_⟩ <;> dsimp only [Installation.service, Service.publishing, Service.together]
  · exact bound_mono (bound_bind (bound_before (bound_after drawn fun _ => bound_bind (bound_inOrder fun i => bound_startWith (cheap (.inl i)) _ _) fun _ =>
        bound_before (bound_inOrder fun j => bound_startWith (cheap (.inr j)) _ _) fun _ => bound_pure _ _) fun _ => bound_pure _ _) fun _ =>
      bound_before (bound_bind (ties _) fun _ => bound_before found fun _ => bound_pure _ _) fun _ => bound_pure _ _)
      (by have := small.1; have := small.2.1; omega)
  · exact bound_before ((each i).batch _ _ _) fun _ => bound_pure _ _
  · split
    exacts [bound_pure _ _, bound_before ((each _).bitCheck _ _ _) fun _ => bound_pure _ _]

theorem service_asks (small : Small V) (S y c) {draw searches} (drawn : RandomizedAlgorithm.QueryBound draw 0) (found : RandomizedAlgorithm.QueryBound searches (2 ^ 54)) :
    Asks (V.service S y c draw searches) (2 ^ 61) (5 * 2 ^ 53) := service_asksBy small S y c (bound_ties _ small.2.2 _) drawn found

section
variable (small : Small V) {S : Statements.Searches} (few : S.count ≤ 16) {t : StepCount} {ε : ℝ≥0∞} {sim : Fin (V.coServices.last + 1) → ServiceSimulator (V.interface S) _ _}
  (each : ∀ c y M, ZeroKnowledgeBy (sim c) (fixedInner V c S y M) (V.leak y) (V.limits y t) ε)
include small few each

theorem fixed_keys (y M) : ∀ keys, ZeroKnowledgeBy (drawnSimulator sim) (Service.drawn keys fun c => fixedInner V c S y M) (V.leak y) (V.limits y t)
    (ε + if keys.isSome then (t.1 : ENNReal) / 2 ^ 162 else 0) :=
  keys_hides (each · y M) (fun c => service_asks small S y c (bound_inOrder (q := 0) fun _ => bound_drawShared _) (bound_searches few M)) (price_sites t (a := 2 ^ 61) (b := 5 * 2 ^ 53) (r := 32 * (t + 64)) :) rfl rfl

omit small few each in
theorem judge_slots {J : Judge} (plans : JudgeProverSetup J) : J.parameters.slots ≤ 2 ^ 32 := by
  have few {J : KL.Says.Judging} {T L a b proofs X most} (ok : J.planned T L a b proofs X most) : T.slots ≤ 2 ^ 24 :=
    (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).2).2.2.2.2.1
  have ok := plans.accepted
  dsimp only at ok
  exact (few ok).trans (by norm_num)

omit small few each in
theorem leak_splits (y) : Late.Splits (V.leak y) (V.limits y 0).admits (fun _ => id) id :=
  Late.Splits.sigma (leak := fun i => (V.provers y 0 i).renewingLeak (y.own i)) fun i => Late.renewing_splits (V.provers y 0 i) (y.own i) (admits := admitsAt y i) <| by
    obtain i | j := i
    exacts [fun _ _ => Late.few_fitting, fun _ _ a => le_trans a (judge_slots ((V.judge j).proverSetup 0))]

end

theorem picked_keys {S : Statements.Searches} {R : InstallationRule S} (small : ∀ x, Small (R.pick x)) (few : S.count ≤ 16) {t : StepCount} {ε} {A B} {sim : Fin (R.last + 1) → ServiceSimulator R.interface A B}
    {y leak admits} (each : ∀ c, ZeroKnowledgeBy (sim c) (pickedInner R y c) leak ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ ε) (keys) :
    ZeroKnowledgeBy (drawnSimulator sim) (R.service y keys) leak ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ (ε + if keys.isSome then (t.1 : ENNReal) / 2 ^ 162 else 0) := by
  rw [picked_eq]
  refine keys_hides each (fun c => ?_) (price_sites t (a := 2 ^ 70) (b := 5 * 2 ^ 53) (r := 32 * (t + 64)) :) rfl rfl keys
  have one x shared found := service_asks (small x) S (y.each x) (c.cast (R.choices x)) (bound_pure shared _) (bound_pure found _)
  refine ⟨?_, fun ⟨_, _, _, _, _⟩ ⟨_, _⟩ r => ?_, fun ⟨_, _, _, _, _⟩ _ _ => ?_⟩ <;> dsimp only [pickedInner]
  · exact bound_mono (bound_after (bound_inOrder (q := 0) fun _ => bound_drawShared _) fun _ => bound_bind (bound_searches few _) fun _ =>
      bound_bind (one _ _ _).start fun _ => bound_bind (bound_searches few _) fun _ => bound_before (one _ _ _).start fun _ => bound_pure _ _) (by norm_num)
  · split
    exacts [bound_before ((one _ _ _).batch _ _ _) fun _ => bound_pure _ _, bound_pure _ _]
  · split
    exacts [bound_before ((one _ _ _).bitCheck _ _ _) fun _ => bound_pure _ _, bound_pure _ _]

end Proofs.Joint
