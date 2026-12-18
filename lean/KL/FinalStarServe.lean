-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStarServe.lean: setups under common roots serve as before, and each bond or twin passes on its root's files. -/
import KL.FinalStar
import KL.StarServe
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
namespace Proof
variable {setup setup' : Setup} {provider : Provider setup} {provider' : Provider setup'} {guard : Bool} (t : Tied provider guard)
theorem oneOfAll [Lifetime] {budget} (renews : provider.Renews budget) (x : setup.Weights × setup.Safeguard) :
    let A := setup.kernel.node provider.planned provider.tables (provider.plans.links setup.schedules.pair) provider.somePlaces budget; let S := (A.service x).grading (setup.kernel.scores provider.firstClass x.1)
    HoldsInEveryRun S provider.limitsWithLinks fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → provider.ServedWithLinks budget x.2 x.1 hash view := by
  have c := (checked setup.accepted).1; have h := planned provider; have one := Spun.settled c
  obtain ⟨⟨a, -, d, -⟩, -⟩ := honest_plain (S := setup.kernel) h rfl rfl rfl
  obtain ⟨⟨some, links, -, light, -⟩, -⟩ := links_plain (S := setup.kernel) h renews.1 rfl rfl rfl renews.2.2.2 0 0
  have k := Spun.scores_serve (H := provider.planned) Lifetime.turns (2 ^ 64) (2 ^ 64) some provider.firstClass x.1
      (Spun.servesInRuns provider.somePlaces provider.trees c.passes a links one provider.meets ⟨fun s => (c.forces s).2.2, c.blind⟩ d light x budget Lifetime.turns (2 ^ 64) (2 ^ 64))
  rw [limits_eq] at k
  exact fun run h view seen finds hash e => servedLinked provider budget x.2 x.1 (e ▸ k run h view seen finds)
end Proof
end KL.Final
