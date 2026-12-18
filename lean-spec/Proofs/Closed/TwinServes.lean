-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Twin
import Proofs.Family.Maps

/-! Same-weights proofs of closed twins are complete and hide. -/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Twins
open Statements Proofs.Prover Proofs.Masters Proofs.Alone Proofs.Core.At Proofs.Under Proofs.Front Proofs.Core Proofs.Extra Proofs.Extra.Equal Proofs.Steps
variable [KL.Final.Intake]

abbrev checker : SameWeightsChecker flashProveChecker where
  Description := Σ V, ClosedTwin V
  ProverDescription := KL.Klv.Scrolls
  check d e := if Chosen d e.1 then some (e.2.protocol d).compared else none
  checkProver d data e own := (e.2.protocol d).proofs (data, own)
  publishedSeparators e := ownThree e.2.contents
abbrev translator : SameWeightsTranslator checker := ⟨fun d e => (e.2.protocol d).toKeyed, fun d x e => (e.2.protocol d).checkSeparators x⟩
abbrev Params := SameWeightsParameters flashProveTranslator translator
abbrev ProverParams := SameWeightsProverParameters flashProveTranslator translator
abbrev old {z : Twinning} (pp : z.family.Separated) : Params :=
  ⟨⟨z.member pp.name, pp.separators⟩, ⟨_, z.twin pp.sameWeights⟩, pp.compared, if_pos (z.chosen _), pp.referenceSeparators⟩
abbrev oldProver {z : Twinning} (pp : z.family.SeparatedWithProver) : ProverParams := ⟨old pp.toSeparated, pp.prover, pp.hasBound, pp.proofs, pp.hasProofs⟩

theorem reads (pp : Params) : Chosen pp.description pp.sameWeights.1 ∧ pp.compared = comparedBy _ (some pp.sameWeights.2.E) :=
  (Option.ite_none_right_eq_some.1 pp.sameWeightsPasses).imp_right fun e => (Option.some.inj e).symm
theorem plans (pp : ProverParams) : let t := pp.sameWeights.2; t.Plans pp.description pp.proverDescription ∧
    (KL.Bond.scrolls false (used pp.description pp.proverDescription.1 pp.sameWeights.1 0) pp.proverDescription.2).serves t.E.joint.schedules.pair = pp.proofs :=
  (Option.ite_none_right_eq_some.1 pp.proverPasses).imp_right Option.some.inj

theorem exist (pp : ProverParams) : 1 ≤ pp.proofs ∧ ∃ secrets, (pp.providers secrets).Nonempty ∧
    ∀ w, ∃ y ∈ secrets, pp.translatedComparison.weights y.1 = pp.translated.weights w := by
  obtain ⟨passes, count⟩ := plans pp
  obtain ⟨_, m⟩ := Option.isSome_iff_exists.1 pp.modelPasses
  obtain ⟨accepted, unfixed, -⟩ := Front.plans_give (reads pp.toSameWeightsParameters).1.is m
  let V := pp.sameWeights.1; let E := pp.sameWeights.2.E
  obtain ⟨-, ⟨g⟩, some, setup⟩ := Proved.witnessesExist V _ accepted
  obtain ⟨w₀⟩ := some unfixed
  obtain ⟨setup, described⟩ := setup ⟨w₀⟩
  obtain ⟨masters, -, one, -⟩ := Proved.masterMatricesExist (⟨E, _, _, passes⟩ : SameWeightsProverDescription V _)
  rw [Counts.serves_eq] at one
  refine ⟨count ▸ one, ?_⟩
  rw [show pp.translated = _ from (reads pp.toSameWeightsParameters).1.interpret pp.separators]
  let weights (a : E.iop.Weights) : V.iop.Weights := if h : ∃ w : V.iop.Weights, arrayOf w.1 = arrayOf a.1 then h.choose else w₀
  refine ⟨{y : E.iop.Secrets | arrayOf (weights y.1).1 = arrayOf y.1.1 ∧ E.Matches (weights y.1) (arrayOf y.2.1)},
    ⟨_, _, ⟨.univ, setup, by rw [described]; exact passes, weights, 0, 0, congrFun described, fun y m => ⟨⟨g, trivial⟩, m⟩, rfl⟩, rfl⟩, fun w => ?_⟩
  let a : E.iop.Weights := ⟨w.1, trivial⟩
  have found : ∃ v : V.iop.Weights, arrayOf v.1 = arrayOf a.1 := ⟨w, rfl⟩
  obtain ⟨matrix, tied⟩ := masters (weights a)
  exact ⟨(a, ⟨matrix, trivial⟩), ⟨by simp only [weights, dif_pos found]; exact found.choose_spec, tied⟩, rfl⟩

theorem held_valid (pp : ProverParams) (secrets) : ∀ provider ∈ pp.providers secrets, ∀ w m, provider.Holds w m →
    sameWeightsRelation.IsValid pp.compared (provider.model w) (provider.constraints m) emptyRequest := by
  rintro _ ⟨_, ⟨held, setup, passes, weights, σ, σ', -, all, -⟩, rfl⟩ w m mem layer name listed
  obtain ⟨-, same, tied⟩ := all (w, m) mem
  have agrees := (Proved.masterMatricesExist (⟨pp.sameWeights.2.E, _, _, passes⟩ : SameWeightsProverDescription _ _)).2.1 _ m.1 tied
  rw [MasterComparison.Agrees, if_neg (by simp), same] at agrees
  refine agrees layer name ?_
  rw [(reads _).2, comparedBy] at listed
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨t, mem, e⟩ := List.mem_map.1 (listed _ (if_neg no))
  exact ⟨t, mem, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

theorem opens_there (pp : ProverParams) (secrets) : ∀ provider ∈ pp.oldProviders secrets, ∀ w m, provider.Holds w m → ∀ hash, ∀ z ∈ ((provider.commitModel {} w).run hash).support, ∃ o,
    let J := pp.translated; (((J.iop.weights.scheme false J.iop.drawString).onTensors J.weights).opens {} z.1.1 (provider.model w) o).evaluate hash = true := by
  rintro _ ⟨x, mx, rfl⟩ w m held h z mz
  obtain ⟨ρ, -, mz⟩ := Serves.mem_bind.1 mz
  obtain ⟨salts, -, mz⟩ := Serves.mem_bind.1 mz
  obtain ⟨made, mm, mz⟩ := Serves.mem_bind.1 mz
  obtain rfl := Serves.mem_pure.1 mz
  rw [Prover.run_ruled, PMF.mem_support_pure_iff, DeterministicAlgorithm.evaluate_bind] at mm
  rw [show pp.translated = _ from (reads pp.toSameWeightsParameters).1.interpret pp.separators]
  obtain ⟨_, ⟨_, setup, passes, weights, σ, σ', -, all, -⟩, -⟩ := mx
  obtain ⟨-, same, -⟩ := all _ held
  subst mm
  refine ⟨(weights w, fun _ => (x.1.modelCommitter w ρ none).randomness (pp.translatedComparison.iop.drawString.evaluate (ruledHash h)), salts), opens_iff.2 ⟨congrArg (tensorsOf _) same, ?_⟩⟩
  exact (commit_same (d := pp.description) (e := pp.sameWeights.2.files) pp.separators pp.referenceSeparators (weights w) w (Proofs.Setup.arrayOf_injective same) _ _ salts _ _ _ rfl).symm.trans (Serves.release_commitment ..).symm

open Proofs.Keys Proofs.Core.Honest in
theorem index_few (pp : Params) : (sameWeightsArgument pp).index.toRandomized.QueryBound (2 ^ 54) ∧ (sameWeightsArgument pp).index = (oldSameWeightsArgument pp).index >>= fun o =>
    pure (o.map (Pair.upAt (M := ⊤) (C := ⊤) (V := sameWeightsRelation.IsValid) (translator.translate pp.description pp.sameWeights) pp.compared pp.jointSeparators (pure none) fun _ r => r = emptyRequest)) := by
  have new := Pair.index_at («I» := translator.translate pp.description pp.sameWeights) (M := ⊤) (C := ⊤) (V := sameWeightsRelation.IsValid) (spec := pp.compared) (x := pp.jointSeparators) (test := pp.allSeparatorsPass) (S := fun _ r => r = emptyRequest) rfl
  refine ⟨?_, new⟩
  rw [show (sameWeightsArgument pp).index = _ from new, Pair.lift_map]
  refine (Games.queryBound_map ..).2 ?_
  let V := pp.sameWeights.1; let E := pp.sameWeights.2.E
  show (arg pp.translatedComparison ⊤ ⊤ sameWeightsRelation.IsValid pp.compared pp.allSeparatorsPass emptyRequest).index.toRandomized.QueryBound _
  let S := kernel (V.rooms.setup 0) E.contents false
  have yes := (kernel_ok (setup := V.rooms.setup 0) E.accepted).1
  have formed : S.FormedOnce := MasterSound.formed E _
  obtain ⟨-, calls, -⟩ := KL.Bond.Root.vouched (KL.Final.Proof.owed (V.rooms.setup 0)) E.accepted
  refine arg_few trivial rfl ?_ ⟨fun _ m => ?_, fun _ m => ?_⟩
  · have : S.asks + 2 * S.index.counts.sum ≤ _ := calls
    show S.index.pieces.length ≤ _
    rw [KL.Index.length_pieces]; omega
  all_goals obtain ⟨J, u, rfl⟩ := Option.map_eq_some_iff.1 m
  exacts [(light_side (Iop.side_model (frames := frames (V.rooms.setup 0) E.contents false) yes rfl formed (MasterSound.weights_eq E _)) J u :),
    (light_side (Iop.side_safe (frames := frames (V.rooms.setup 0) E.contents false) yes rfl formed (MasterSound.safeguard_eq E _)) J u :)]

theorem providers_hide : let A (pp : ProverParams) := sameWeightsArgument pp.toSameWeightsParameters
    ∃ simulator : ∀ pp, StatefulSimulator (A pp).Keys (A pp).Published ((A pp).KeyName × ProofRequest) (A pp).Proof,
      ∀ (ι : Type) (pp : ι → ProverParams) (provider : ∀ i, (A (pp i)).Provider), (∀ i, ∃ secrets, provider i ∈ (pp i).providers secrets) →
      StatefulProver.ZeroKnowledge (fun i => (A (pp i)).index) (provider · |>.stateful) (simulator <| pp ·) (fun i => min (pp i).proofs (2 ^ 15))
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1 := by
  have each (pp : ProverParams) : ∃ S, ∀ secrets, ∀ y ∈ pp.translatedComparison.provers pp.proverDescription secrets, ∀ N ≤ pp.proofs,
      HidesAfter (prov pp.translatedComparison ⊤ ⊤ sameWeightsRelation.IsValid pp.compared pp.allSeparatorsPass emptyRequest y.1 y.2 secrets).stateful S 1
        (arg pp.translatedComparison ⊤ ⊤ sameWeightsRelation.IsValid pp.compared pp.allSeparatorsPass emptyRequest).index N fun n m k => bound (n + m) (min k N) := by
    rw [← (plans pp).2]
    exact interp_hides (d := pp.description) (e := pp.sameWeights.2.files) (E := pp.sameWeights.2.E) ..
  choose S each using each
  refine ⟨fun pp => Pair.named id (fun _ => id) id (fun _ => S pp) (Pair.downAt _ pp.compared _ fun _ r => r = emptyRequest), fun ι pp provider specified => picked 1 (ε := fun n m k => bound (n + m) (min k (2 ^ 15))) (fun i => (index_few _).1) (fun i => ?_) fun n m k => ?_⟩
  · obtain ⟨own, y, m, e⟩ := specified i
    rw [e]
    exact fun n u k session keys Q a b => (Pair.hides_at (S := fun _ r => r = emptyRequest) rfl (each (pp i) own _ ⟨y, m, rfl⟩ _ (min_le_left ..)) n u k session keys Q a b).mono (add_le_add (bound_mono (min_le_min le_rfl (min_le_right ..))) le_rfl)
  · split; swap; · exact .inl le_rfl
    exact .inr (bound_le (min_le_right ..) (by omega))

attribute [local irreducible] drawSalts withWorkFallback in
theorem serves (pp : ProverParams) (secrets) : ∀ provider ∈ pp.providers secrets, provider.QueryBound (2 ^ 55) ∧ provider.Complete ∧
    ∀ w m, provider.Holds w m → sameWeightsRelation.IsValid pp.compared (provider.model w) (provider.constraints m) emptyRequest ∧
      ∀ hash key key' named, some ((key, key'), named) = (sameWeightsArgument pp.toSameWeightsParameters).index.evaluate hash →
        ∀ C π state, ((C, π), state) ∈ ((provider.commitModel key w).run hash).support → ∃ o,
          (pp.toSeparatedParameters.argument.model.opens key C (provider.model w) o).evaluate hash = true := by
  rintro _ ⟨y, m, rfl⟩
  refine ⟨Pair.few_at (S := fun _ r => r = emptyRequest) (test := pure true) fun x => ?_,
    Pair.complete_at (S := fun _ r => r = emptyRequest) rfl (interp_complete (d := pp.description) (e := pp.sameWeights.2.files) pp.jointSeparators pp.compared pp.allSeparatorsPass _ pp.sameWeights.2.bits secrets _ ⟨y, m, rfl⟩),
    fun w x held => ⟨held_valid pp secrets _ ⟨y, m, rfl⟩ w x held, fun h key key' named made C π state mz => ?_⟩⟩
  · obtain ⟨held, setup, passes, weights, σ, σ', -, -, rfl⟩ := m
    exact provers_few (d := pp.description) (e := pp.sameWeights.2.files) pp.sameWeights.2.E _ passes setup.tables weights σ σ' x pp.compared (pure true) _ secrets
  rw [(index_few _).2, DeterministicAlgorithm.evaluate_bind] at made
  obtain ⟨k, -, e⟩ := Option.map_eq_some_iff.1 made.symm
  obtain rfl : (pp.separators.commitKeys k.1).1 = key := congrArg (·.1.1) e
  obtain ⟨o, yes⟩ := opens_there pp secrets _ ⟨_, ⟨y, m, rfl⟩, rfl⟩ w x held h ((C, π), state) mz
  exact ⟨o, yes⟩

set_option smartUnfolding false in
theorem _root_.Proofs.Twinning.completeAndHide (z : Twinning) :
    let Parameters := z.family.SeparatedWithProver
    let A (pp : Parameters) := pp.toSeparated.argument
    (∀ pp : Parameters, 1 ≤ pp.proofs ∧
      (∃ secrets, (pp.providers secrets).Nonempty ∧ ∀ w, ∃ y ∈ secrets, pp.keyedComparison.weights y.weights = pp.keyed.weights w) ∧
      ∀ secrets, ∀ provider ∈ pp.providers secrets, provider.QueryBound (2 ^ 55) ∧ provider.Complete ∧
        ∀ w m, provider.Holds w m → sameWeightsRelation.IsValid pp.compared (provider.model w) (provider.constraints m) emptyRequest ∧
          ∀ hash key key' named, some ((key, key'), named) = (A pp).index.evaluate hash →
            ∀ C π state, ((C, π), state) ∈ ((provider.commitModel key w).run hash).support → ∃ o,
            (pp.toServed.argument.model.opens key C (provider.model w) o).evaluate hash = true) ∧
    ∃ simulator : ∀ pp, StatefulSimulator (A pp).Keys (A pp).Published ((A pp).KeyName × ProofRequest) (A pp).Proof,
      ∀ (ι : Type) (pp : ι → Parameters) (provider : ∀ i, (A (pp i)).Provider), (∀ i, ∃ secrets, provider i ∈ (pp i).providers secrets) →
      StatefulProver.ZeroKnowledge (fun i => (A (pp i)).index) (provider · |>.stateful) (simulator <| pp ·) (fun i => min (pp i).proofs (2 ^ 15))
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1 :=
  let ⟨S, all⟩ := providers_hide
  ⟨fun pp => ⟨(exist (oldProver pp)).1, (exist (oldProver pp)).2, serves (oldProver pp)⟩, fun pp => S (oldProver pp), fun ι pp => all ι (oldProver <| pp ·)⟩
end Proofs.Twins
