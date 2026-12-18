-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueSealed.lean: KL/SealedSpun and SealedArgument‡ with a service at one rule's tables and the simulator at another's. -/
import KL.GlueRuns
import KL.FinalSealedArgument
noncomputable section
open scoped ENNReal NNRat Classical
open VerifiableInference
namespace KL.Spun
open FlashProve FlashProve.Compiler Sealed
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W W₀ : S.Witnesses} {L : PairLinks} {y : S.Secrets}
theorem MeetsAt.named {a} (k : S.MeetsAt H a W y) (x) : (S.named x).MeetsAt H a (W.named x) y := k
variable (W W₀ y) in
/-- One pair of tables and secrets, and the blank secrets of another rule. -/
abbrev two : S.Band (S.Witnesses × S.Secrets) := S.band (fun _ => W) (W₀, W₀.model.blank, W₀.blank) (· = (W, y))
variable (first first₀ : S.Mode) {round all certs tails} (c : S.Vouched round all) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits W y) (n batches queries bitChecks : ℕ)
include h own in
theorem two_meets : (two W W₀ y).Meets H W₀.admits := ⟨by rintro _ rfl; exact own, (h.meets.at _).less nofun, _, h.meets.totals⟩
include c h own
theorem hidesFromLinkedBy {tails' ε} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) :
    let trees := max S.forest S.atLink.forest
    FromTables n (fun T => ((S.dressed H W₀ first₀ trees).linkingSimulator (S.later H W₀ L first₀ trees) T).within budget) (((S.dressed H W first trees).linkingService (S.later H W L first trees) y).within budget) (leakWithLinks (S.tells W y))
      (Limits.withLinks ⟨W₀.admits, batches, queries, bitChecks⟩) (S.linkError H ε budget batches (queries + n)) := by
  intro trees
  obtain ⟨⟨u, e, ⟨k⟩⟩, form, form'⟩ := Band.linked first₀ trees c.passes h.sizes.1 h.plans links (fun s => ⟨c.settled s, ⟨Guarded.fed c.passes c.granted s⟩⟩) (two_meets h own) h.hopes hopes h.overflow rare (below_left _ S.atLink.toPair.sizes) (below_right S.toPair.sizes _) (le_max_left _ _) (le_max_right _ _) budget.links
  have := Sealed.coreLinked (honest := (two W W₀ y).dressed H first₀ trees) (later := (two W W₀ y).later H L first₀ trees) (budget := budget) (x := (W, y)) (limits := ⟨W₀.admits, batches, queries, bitChecks⟩) u e form rfl rfl n k form' room
  exact this
end KL.Spun
