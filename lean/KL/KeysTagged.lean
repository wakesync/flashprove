-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysTagged.lean: the holder of one copy, under keys. -/
import KL.KeysLinkSystem
import KL.FinalKeysKeyed
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- A turn is a batch or a renewal of all copies. A batch's file has the tag and the seal of its index. -/
abbrev keyedTurnsAsRun : Interface := (keyedAsRun sets).withLinks (Posts (last := last))
abbrev keyedLinked : Interface := naming (keyedTurnsAsRun sets)
variable {sets}
namespace Keeper
variable (keeper : Keeper sets) (budget : LinkBudget)
abbrev taggedLinks : keeper.tagged.Links := Band.linksOf fun kit => (keeper.staff kit).links
variable (safeguards : Safeguards sets) (weights : Weights sets) (hash : Hash)
/-- As Keeper.ServedLinked‡, by the checks under keys. -/
def KeyedServedLinked (asked : ServiceView (keyedLinked sets)) : Prop := let view := asRun asked; let told kit := (view.commitment, (view.published.2 kit).1)
  (∀ shown ∈ asked.batches, shown.2.1.1.map keeper.standsFor = shown.1) ∧ (∀ kit, Final.Provider.Opens (setup := (sets kit).setup 0) (safeguards kit) (weights.1 kit) hash (told kit)) ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → Keys.On ((view.linkBefore turn).getD view.published) places.1 file.2.1) ∧
  ∀ index kit places file packages, view.withoutLinks.batches[index]? = some (⟨kit, places⟩, file, packages) → let proof := (sets kit).sealing.proofOf (firstOf view.published kit) places file.1; let shared := file.2.1
    ∃ evidence reports, (∀ part, (index, (), part) ∈ view.withoutLinks.parts → part = some (shared, evidence, reports)) ∧
    (∀ slot < ((sets kit).files places.1).schedules.slots, (Rooms.Provider.keyedReadings hash (told kit) (proof shared) evidence slot).isSome) ∧
    ∀ member slot own, (member, slot, own) ∈ packages → if ((sets kit).setup ((keeper.provider kit).standsFor places).1).WellFormed (0 :: member.prompt) member.output then
      ∃ client ∈ own, (keeper.provider kit).KeyedProved (safeguards kit) (weights.1 kit) hash (told kit) member (proof { shared with client }) (proof shared) evidence
    else own = none
instance : Inhabited ((taggedFace sets).withLinks (Posts (last := last))).Package := ⟨none⟩
end Keeper
end KL.Final.Sets
