-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualBridge
import Proofs.MasterRuns.Matrices

/-! Specified providers of equality proofs exist, and hold weights that agree with their masters. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core Proofs.MasterSound KL.Bond KL.Klv KL.Main

abbrev ProverParams := SameWeightsProverParameters flashProveTranslator flashProveSameWeightsTranslator

/-- What the check of an equality prover description gives. -/
theorem Reads.plans {d e V E} (k : Reads d e V E) {data own n} (yes : checkSameWeightsProver d data e own = some n) :
    ∃ passes : E.Passes (used d data V 0) own (.replicate 11 0, [0]),
      n = batchesPerCopy E.joint.schedules (SameWeightsProverDescription.joint ⟨E, own, _, passes⟩) := by
  unfold checkSameWeightsProver at yes
  rw [parsed_eq k.chose.is, k.parsed] at yes
  dsimp only at yes
  rw [Option.bind_some, Option.bind_some] at yes
  obtain ⟨ok, count⟩ := Option.ite_none_right_eq_some.1 yes
  have same : scrolls false (used d data V 0) { own with model := (data.programs 0).model, link := (data.programs 0).link } =
      scrolls false { own with model := (data.programs 0).model, link := (data.programs 0).link } { own with model := (data.programs 0).model, link := (data.programs 0).link } := by
    unfold used; split <;> rfl
  obtain ⟨B, b, -, planned, beside⟩ := plans_give false _ _ _ _ _ _ _ (V.rooms.setup 0) k.read.1 ok same
  cases k.papers.symm.trans b
  have root : rootOf E.contents.papers (laidOf e.raw.texts).1 e.raw.certificates = E.contents := by
    have := k.parsed; unfold SameWeightsDescription.parsed at this; rw [k.papers] at this; exact Option.some.inj this
  rw [root] at planned beside
  refine ⟨⟨planned, beside⟩, ?_⟩
  rw [Counts.serves_eq, ← Option.some.inj count]
  exact congrArg (Scrolls.serves · _) same.symm

/-- What the parameters of a prover give. -/
theorem prover_reads (pp : ProverParams) : ∃ V E, Reads pp.description pp.sameWeights V E ∧ Says pp.onTensors pp.shapes V ∧ pp.compared = comparedBy V (some E) ∧
    ((used pp.description pp.proverDescription.1 V).Passes ∧ V.FixNothing) ∧
    ∃ passes : E.Passes (used pp.description pp.proverDescription.1 V 0) pp.proverDescription.2 (.replicate 11 0, [0]),
      pp.proofs = batchesPerCopy E.joint.schedules (SameWeightsProverDescription.joint ⟨E, pp.proverDescription.2, _, passes⟩) :=
  let ⟨V, E, k, s, c⟩ := reads pp.toSameWeightsParameters
  let ⟨_, m⟩ := Option.isSome_iff_exists.1 pp.modelPasses
  let p := Front.plans_give k.chose.is m
  ⟨V, E, k, s, c, ⟨p.1, p.2.1⟩, k.plans pp.proverPasses⟩

theorem exist (pp : ProverParams) : 1 ≤ pp.proofs ∧ ∃ secrets, (pp.oldProviders secrets).Nonempty ∧
    ∀ w, ∃ y ∈ secrets, pp.translatedComparison.weights y.1 = pp.translated.weights w := by
  obtain ⟨V, E, k, -, -, ⟨accepted, unfixed⟩, passes, count⟩ := prover_reads pp
  obtain ⟨-, ⟨g⟩, some, setup⟩ := Proved.witnessesExist V _ accepted
  obtain ⟨w₀⟩ := some unfixed
  obtain ⟨setup, described⟩ := setup ⟨w₀⟩
  obtain ⟨masters, -, one, -⟩ := Proved.masterMatricesExist (⟨E, _, _, passes⟩ : SameWeightsProverDescription V _)
  refine ⟨count ▸ one, ?_⟩
  suffices ∀ I J, I = (interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators) → J = Core.interp pp.description V pp.separators →
      ∃ secrets, (I.provers pp.proverDescription secrets).Nonempty ∧ ∀ w, ∃ y ∈ secrets, I.weights y.1 = J.weights w by
    obtain ⟨secrets, ⟨x, m⟩, all⟩ := this _ _ k.comparison (k.chose.interpret pp.separators)
    exact ⟨secrets, ⟨_, x, m, rfl⟩, all⟩
  rintro _ _ rfl rfl
  let weights (a : E.iop.Weights) : V.iop.Weights := if h : ∃ w : V.iop.Weights, arrayOf w.1 = arrayOf a.1 then h.choose else w₀
  refine ⟨{y : E.iop.Secrets | arrayOf (weights y.1).1 = arrayOf y.1.1 ∧ E.Matches (weights y.1) (arrayOf y.2.1)},
    ⟨_, _, ⟨.univ, setup, by rw [described]; exact passes, weights, 0, 0, congrFun described, fun y m => ⟨⟨g, trivial⟩, m⟩, rfl⟩, rfl⟩, fun w => ?_⟩
  let a : E.iop.Weights := ⟨w.1, trivial⟩
  have found : ∃ v : V.iop.Weights, arrayOf v.1 = arrayOf a.1 := ⟨w, rfl⟩
  obtain ⟨matrix, tied⟩ := masters (weights a)
  exact ⟨(a, ⟨matrix, trivial⟩), ⟨by simp only [weights, dif_pos found]; exact found.choose_spec, tied⟩, rfl⟩

theorem held_valid (pp : ProverParams) (secrets) : ∀ provider ∈ pp.oldProviders secrets, ∀ w m, provider.Holds w m →
    sameWeightsRelation.IsValid pp.compared (provider.model w) (provider.constraints m) emptyRequest := by
  obtain ⟨V, E, k, -, compared, -⟩ := prover_reads pp
  rintro _ ⟨x, mx, rfl⟩
  suffices ∀ I, I = (interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators) → ∀ secrets, ∀ x ∈ I.provers pp.proverDescription secrets,
      ∀ y ∈ secrets, sameWeightsRelation.IsValid pp.compared (I.weights y.1) (I.safeguard y.2) emptyRequest from
    fun w m held => this _ k.comparison secrets x mx (w, m) held
  rintro _ rfl secrets _ ⟨_, ⟨held, setup, passes, weights, σ, σ', -, all, -⟩, -⟩ y m layer name listed
  obtain ⟨-, same, tied⟩ := all y m
  have agrees := (Proved.masterMatricesExist (⟨E, _, _, passes⟩ : SameWeightsProverDescription V _)).2.1 _ y.2.1 tied
  rw [MasterComparison.Agrees, if_neg (by simp), same] at agrees
  refine agrees layer name ?_
  rw [compared, comparedBy] at listed
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨t, mem, e⟩ := List.mem_map.1 (listed _ (if_neg no))
  exact ⟨t, mem, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

end Proofs.Extra.Equal
