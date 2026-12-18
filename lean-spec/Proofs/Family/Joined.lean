-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.SlotsBoxes
import Statements.Code.TwinsBoxes
import Top.Joined
import Proofs.Family.Expand

/-! Descriptions that conform to the rooms decide as the published verifiers. -/
namespace Statements
open Readable
variable (files given : AuxiliaryFiles)
/-- **The Lean verifier on a valid description that conforms** decides as the published verifier, under some keys. -/
theorem conformingDescriptionsDecideAlike (n : Published) (j) (pp : SeparatedParameters flashProveChecker flashProveTranslator) (i)
    (same : (n.rooms.2 j).Agree given.circuits files.circuits)
    (yes : (n.rooms.2 j).conforms given (pp.description.raw i).texts) : ∃ key x y, ∀ log bytes C π requests bySlot,
      let d := explicitSlotVerifier files n log j bytes key C { π with weights.key := x, safeguard.key := y } requests bySlot
      pp.published.translated.answerWithSlots i bytes C π requests bySlot = d ∧
        ∀ build log, runVerifierWithSlots pp.description build log i bytes C π requests bySlot = d := by
  unfold explicitSlotVerifier; revert j; rw [n.rooms_eq]
  intro j same yes
  obtain ⟨K, passes, key, x, y, a, b⟩ := verifierDecidesAsTheRoom pp i yes
  refine ⟨key, x, y, fun log bytes C π requests bySlot => ?_⟩
  have := (Roster.decides j (n.family.built n.expands.keys) passes same log bytes key x y C π requests bySlot).symm
  exact ⟨(congrArg (· bytes C π requests bySlot) a).trans this, fun _ _ => (congrArg (· bytes C π requests bySlot) (b ..)).trans this⟩
/-- **The same for same-weights proofs.** -/
theorem conformingTwinsDecideAlike (n : PublishedSameWeights)
    (pp : SameWeightsParameters (L := flashProveSameWeightsChecker) flashProveTranslator flashProveSameWeightsTranslator)
    (same : (n.claim.served.rooms.2 0).Agree given.circuits files.circuits)
    (yes : (n.claim.served.rooms.2 0).twinConforms given (pp.description.raw 0).texts pp.sameWeights.raw.texts) :
    ∃ x, ∀ log log' C r π opening, let M := π.safeguardCommitment
      runSameWeightsVerifier pp.description pp.sameWeights log' M C π r opening =
        if sameWeightsVerifier files n log C M { r with bits := 0 } { π with weights.key := x, safeguard.key := {} } opening
        then if pp.compared = none then 0 else 2 else 1 := by
  unfold sameWeightsVerifier; rw [Published.first_eq] at same yes ⊢
  obtain ⟨_, m, K, J, ⟨passes, pair, lists⟩, x, e⟩ := verifierComparesAsTheRoom pp yes
  have root := n.claim.served.hasRoot; cases root.named.1.symm.trans m
  refine ⟨x, fun log _ _ _ _ _ => (e ..).trans ?_⟩
  rw [← Roster.compares (n.claim.served.family.built n.claim.served.expands.keys) root passes same pair lists log]
end Statements
