-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLinkSystem.lean: the definitions under KL/FinalKeysLinked: the holder of one copy renews all copies. -/
import KL.KeysSystem
import KL.KeysLinkLend
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- A turn is a batch or a renewal of all copies. -/
abbrev linkedAsRun : Interface := (interfaceAsRun sets).withLinks (Posts (last := last))
variable {sets}
namespace Keeper
variable (keeper : Keeper sets) (budget : LinkBudget)
/-- The link of the weights is that of kit 0. -/
abbrev links : keeper.band.Links := Band.linksOf fun kit => (keeper.staff kit).links
/-- The most places at which a link reads an anchor. -/
def reads : ℕ := Finset.univ.sup fun kit => (keeper.staff kit).links.opens
/-- Every copy has room for the batches of all kits between two links, and every anchor for all links. -/
def Renews : Prop := last < 16 ∧ ∀ kit, let H := (keeper.staff kit).planned 0; keeper.opens * budget.batches ≤ H.opens * H.serves ∧ budget.links * keeper.reads ≤ H.spare
def limitsLinked (turns : ℕ) : Limits (Option (Places sets)) := (keeper.limits turns).withLinks
omit keeper in
abbrev carrierLinked : Carrier (Option (Places sets)) (Option ℕ) := { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl }
variable (safeguards : Safeguards sets) (weights : Weights sets) (hash : Hash)
def routeLinked (asked : Option (Places sets)) (requests : List ClientRequest) : Option (Places sets) := asked.map (keeper.route safeguards weights · requests)
def scoresLinked : Labels (Option (Places sets)) (Option ℕ) := { carrierLinked with label move request := move.bind fun places => (keeper.staff places.1).score (weights.1 places.1) places.2.1 request }
/-- **The leak**: that of Keeper.leak. A renewal tells nothing but that it happens. -/
def leakLinked (batch : VerifiableInference.Batch (Option (Places sets))) : PMF ((Option (Places sets) × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) := match batch.mode with
  | some asked => (keeper.leak safeguards weights ⟨asked, batch.members⟩).map fun told => ((some told.1.1, told.1.2.1, some told.1.2.2), some told.2)
  | none => PMF.pure ((none, batch.corrupted.map fun _ => none, none), none)
end Keeper
end KL.Final.Sets
