-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Complete
import Proofs.Core.Queries
import Proofs.Extra.EqualExist
import Proofs.MasterRuns.Asks

open scoped Proofs.Conditions

/-! Provers and checks of equality proofs make few queries, under any labels. -/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
noncomputable section
open scoped Classical
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Keys Proofs.Core.Honest Proofs.MasterSound

theorem labels_few (d x e y) : DB (checkSameWeightsSeparators d x e y) (2 ^ 13) Any := by
  unfold checkSameWeightsSeparators; dsimp only
  cases chosen _; · trivial
  rename_i b
  refine (db_of ((RandomizedAlgorithm.queryBound_toSrc ..).1 ?_)).mono (show 193 ≤ _ by norm_num) fun _ => id
  rw [DeterministicAlgorithm.toSrc_toRandomized, Option.elim_some, Picked.run_toSrc]
  exact FlashProve.Compiler.FewAlg.queryBound (FlashProve.Compiler.Counted.step (KL.Final.Proof.tie_few _) (fun _ _ => FlashProve.Compiler.Counted.step
    (KL.Bridge.Tie.onceTest_few (KL.Final.Once.Brought.briefOf b.plan false :)) (fun _ _ => FlashProve.Compiler.Counted.done trivial) le_rfl) (by omega) : FlashProve.Compiler.Counted.Few b.tieOnce 193 FlashProve.Compiler.Any)

variable {V : ParsedVerifierDescription} (E : SameWeightsVerifierDescription V)

theorem first_side : Proofs.Iop.Side (formatOf (papers E) false fun _ => True) ((papers E).guarded (meaning E)) (fun _ => (papers E).model.indexFrame) false (modes E (meaning E)).model (modes E (meaning E)).modelLink :=
  Proofs.Iop.side_model (passes E) rfl (formed E (meaning E)) (weights_eq E (meaning E))

theorem summed (T : KL.Klv.Papers) (all : T.pair.queries + T.pair.guard.queries + 2 * T.index.counts.sum ≤ 2 ^ 48) :
    3 * (2 ^ 45 + KL.queriesOf ((T.pair.side false).offline · |>.moves) + KL.queriesOf ((T.pair.side false).link · |>.moves) + (2 ^ 45 + KL.queriesOf ((T.pair.side true).offline · |>.moves)) +
      KL.queriesOf ((T.pair.side true).link · |>.moves) + KL.queriesOf T.pair.online + T.index.counts.sum) + 2 ^ 42 ≤ 2 ^ 50 := by
  have a : 2 * (KL.queriesOf ((T.pair.side false).offline · |>.moves) + KL.queriesOf ((T.pair.side false).link · |>.moves) + KL.queriesOf T.pair.online) + 328 ≤ T.pair.queries := le_max_left _ _
  have b : 2 * (KL.queriesOf ((T.pair.side true).offline · |>.moves) + KL.queriesOf ((T.pair.side true).link · |>.moves) + KL.queriesOf T.pair.guard.online) + 328 ≤ T.pair.guard.queries := le_max_left _ _
  omega

theorem online_few (s t a b c) : Asks (E.iop.onlineBatch () s t a b c) (KL.queriesOf (papers E).pair.online) := by
  refine Asks.mono (asks_plain _ _ _ _ (Proofs.Iop.online_runs (S := (papers E).guarded (meaning E)) (passes E) s) ..) ?_
  cases s; exacts [le_max_left .., le_max_right ..]

theorem batch_few (x : DomainSeparators) (key files C) : CB ((E.iop.under x).checkBatch () key C files) (2 ^ 49 - 2 ^ 40) := by
  obtain ⟨-, calls, -⟩ := KL.Bond.Root.vouched (KL.Final.Proof.owed (V.rooms.setup 0)) E.accepted
  have string : (E.iop.under x).randomString.length = (papers E).index.counts.sum := string_length E.joint ⟨V.model, ⊤, ⊤⟩
  have second := Proofs.Iop.side_safe (frames := fun _ => (papers E).guard.indexFrame) (passes E) rfl (formed E (meaning E)) (safeguard_eq E (meaning E))
  have one := side_format (passes E) false _ (first_side E)
  have two := side_format (passes E) true _ second
  have le := summed (papers E) calls
  rw [← string] at le
  have none : (E.iop.under x).index () = none := rfl
  exact cb_batch (P := E.iop.under x) (p := ()) (side_with one) (side_with two) (fun I m => nomatch none.symm.trans m) (online_few E) le

theorem checks_few (pp : Params) : pp.allSeparatorsPass.toRandomized.QueryBound (2 ^ 13) ∧
    ∀ C M r proof opening, (pp.translatedComparison.iop.checkAll C M r proof opening).run.toRandomized.QueryBound (2 ^ 49) := by
  refine ⟨(labels_few ..).bound, ?_⟩
  obtain ⟨V, E, k, -⟩ := reads pp
  rw [k.comparison]
  rintro C M r ⟨p, key, files⟩ opening
  have slots : (E.iop.under (joined pp.separators pp.referenceSeparators)).maxBatchSize () ≤ 2 ^ 35 := k.slots.trans_le Nat.one_le_two_pow
  have : CB ((E.iop.under (joined pp.separators pp.referenceSeparators)).checkAll C M r ((), key, files) opening) (2 ^ 49) :=
    CB.bind .guard (by omega) fun _ _ => CB.bind (batch_few E ..) (by omega) fun ⟨_, _, _, _⟩ _ => (cb_slot slots).mono (by omega) fun _ => id
  exact DB.bound this

attribute [local irreducible] drawSalts withWorkFallback in
theorem provers_few {d e} {X} (own passes T weights σ σ') (x : DomainSeparators) (c : Compared) (test join secrets) :
    (((interp d e V E).under x).oldProvider c test ((SameWeightsProverDescription.provers (data := X) ⟨E, own, (.replicate 11 0, [0]), passes⟩ T weights σ σ').under x) join secrets
      (IsModel := ⊤) (AreConstraints := ⊤) (IsValid := sameWeightsRelation.IsValid)).QueryBound (2 ^ 55) := by
  let F : SameWeightsProverDescription V X := ⟨E, own, (.replicate 11 0, [0]), passes⟩
  have modest := MasterRuns.modest_joint F
  have start := modest.start false nofun
  have string : (E.iop.under x).randomString.length = E.joint.schedules.index.counts.sum := string_length E.joint ⟨V.model, ⊤, ⊤⟩
  have yes := MasterSound.passes E
  change halfWork E.joint.schedules.model false + halfWork E.joint.schedules.guard false + E.joint.schedules.index.counts.sum ≤ _ at start
  refine ⟨fun _ w => ?_, fun _ ⟨w, first, _, made⟩ g => ?_, fun ⟨p, index⟩ ⟨secrets, ρ, salts, made⟩ r => ?_⟩
  · refine bound_after (fun _ _ => trivial) fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string (E.iop.under x)) (by omega) fun s _ r e => ?_
    exact (costs_release (n := halfWork E.joint.schedules.model false) (Framing.releases_reframed (releases_format (T := E.joint.schedules) yes false (fun _ => True) (light_side (first_side E)) false ..)) (by omega)).mono (by omega)
  · refine bound_after (fun _ _ => trivial) fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string (E.iop.under x)) (by omega) fun s _ r e => ?_
    exact (costs_release (n := halfWork E.joint.schedules.guard false) (Framing.releases_reframed (releases_format (T := E.joint.schedules) yes true (fun _ => True)
      (fun I m => nomatch (safeguard_both E (meaning E)).1.noIndex.symm.trans m) false ..)) (by omega)).mono (by omega)
  · refine bound_after (fun _ => trivial) fun τ => bound_after (bound_salts _) fun s => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (costs_batch (P := E.iop.under x) (n := 2 ^ 53) (fun second => KL.effort (E.joint.schedules.moves.at second))
      (fun _ _ _ _ _ => effort_schedule _ _ _ _ _ _ _ _) (fun _ _ _ _ _ => even_follow _ _ _ _ _ _) ?_ (by norm_num)).bound (by norm_num)
    rw [string]
    exact modest.batch

theorem any_few (pp : ProverParams) (secrets) : ∀ y ∈ (flashProveSameWeightsTranslator.translate pp.description pp.sameWeights).provers pp.proverDescription secrets, ∀ x,
    (((flashProveSameWeightsTranslator.translate pp.description pp.sameWeights).under x).oldProvider pp.compared (pure true) (y.1.under x) y.2 secrets (IsModel := ⊤) (AreConstraints := ⊤) (IsValid := sameWeightsRelation.IsValid)).QueryBound (2 ^ 55) := by
  obtain ⟨V, E, k, -⟩ := reads pp.toSameWeightsParameters
  suffices ∀ I, I = interp pp.description pp.sameWeights V E → ∀ secrets, ∀ y ∈ I.provers pp.proverDescription secrets, ∀ x,
      ((I.under x).oldProvider pp.compared (pure true) (y.1.under x) y.2 secrets (IsModel := ⊤) (AreConstraints := ⊤) (IsValid := sameWeightsRelation.IsValid)).QueryBound (2 ^ 55) from this _ k.interpret secrets
  rintro _ rfl secrets _ ⟨held, setup, passes, weights, σ, σ', -, -, rfl⟩ x
  exact provers_few E ..

theorem providers_few (pp : ProverParams) (secrets) : ∀ provider ∈ pp.oldProviders secrets, provider.QueryBound (2 ^ 55) := by
  obtain ⟨V, E, k, -⟩ := reads pp.toSameWeightsParameters
  rintro _ ⟨x, mx, rfl⟩
  suffices ∀ I, I = (interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators) → ∀ secrets, ∀ x ∈ I.provers pp.proverDescription secrets,
      (I.oldProvider pp.compared pp.allSeparatorsPass x.1 x.2 secrets (IsModel := ⊤) (AreConstraints := ⊤) (IsValid := sameWeightsRelation.IsValid)).QueryBound (2 ^ 55) from
    this _ k.comparison secrets x mx
  rintro _ rfl secrets _ ⟨_, ⟨held, setup, passes, weights, σ, σ', -, -, rfl⟩, rfl⟩
  exact provers_few E ..

end Proofs.Extra.Equal
