-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOneCountSizes.lean: batches for kits with one count that show their sizes alone, as KL/ArchBatchSizes and ArchBatchMet for the other forms. Built, not claimed.
Limits. Those at the heads of KL/ArchBatchOneCountTop and KL/ArchBatchSizes. Hiding from clients with wrong requests isn't stated for this form. -/
import KL.ArchBatchOneCountTop
import KL.ArchBatchMet
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve.Architecture (TellsTheSpec WithBatches)
open Keyed.SeveralKits (PublicParameters Planner)
open Arch.Kits (Room room)
variable [Lifetime] {copies : ℕ}
abbrev Kits.Placings.BySizes (placings : Kits.Placings copies) : Prop := ∀ pp passes, (placings pp passes).Follows fun ρ => sizes ((pp.kit ρ.1).room ρ.2)
def Kits.bySizes (runs : Kits.Runs copies) (placings planner) := (Kits.scheme runs placings planner).declaring fun (pp : PublicParameters) (ρ : Room pp) _ => sizes ((pp.kit ρ.1).room ρ.2)
/-- **Kits with one count.** The sizes are declared as shown. -/
theorem bySizes_forKits (planner : Planner) (runs : Kits.Runs copies) (placings : Kits.Placings copies) (law : placings.BySizes) : let Admits spec par := Keyed.Once.Kits.Passes copies (planner.derive spec par); let ε a b := indexedError (a + b)
    (Kits.bySizes runs placings planner).IsSecure Admits 0 ε ε (fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1) ∧
    TellsTheSpec (C := (Kits.onBatches placings).claims) planner.derive Admits (fun pp room => stated ((pp.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kit room.1).par.text told) ∧
      ∀ spec par, Admits spec par → Arch.Kits.HoldsAsTheSpec (planner.derive spec par) := by
  refine ⟨(isSecure_forKits ..).declaring ?_, tells_forKits planner⟩
  rintro pp ρ _ _ l l' ⟨passes, -⟩ - e; obtain ⟨a, b⟩ := law pp passes ρ l l' e
  simp only [Kits.onBatches, dif_pos passes, a, b]
/-- **One client**: nothing is declared as shown, under every law. -/
theorem oneClient_withOneCount_declaringNothing {α β ε ζ} (runs : Kits.Runs copies) (placings planner Admits) : let X := Kits.scheme runs placings planner
    X.IsSecure Admits α β ε ζ → ∃ spare, (X.aloneDeclaring (fun _ _ _ _ => ()) spare).IsSecure Admits α β ε ζ :=
  fun k => (oneClient_withOneCount _ _ _ _ k).imp fun _ k => WithBatches.aloneDeclaring_isSecure k fun _ _ _ _ _ _ _ => rfl
/-- **One rule meets all premises**, as lawsExist. -/
theorem lawsExist_forKits : ∃ placings : Kits.Placings copies, (placings.BySizes ∧ ∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ (pp : PublicParameters) (_ : pp.Passes copies) (ρ : Room pp),
    TakesAll ((pp.kit ρ.1).room ρ.2) (¬(pp.kit ρ.1).first ρ.2) ((Arch.Kits.relation pp).takes ρ) ((Kits.onBatches placings).room pp ρ) := by
  choose placings a k using fun (pp : PublicParameters) (passes : pp.Passes copies) => Proof.placedBy (room := room (pp := pp)) (fun ρ => ⟨⟨ρ.1, Arch.Rooms.home (passes.each ρ.1) ρ.2⟩, rfl⟩) (fun ρ => (pp.kit ρ.1).room ρ.2) (fun place => (pp.kit place.1).Admitted place.2)
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ l l' ⟨⟩ b c d e; exact ⟨e.1, Proof.swap b c d.2 e.2⟩)
  refine ⟨placings, ⟨fun pp passes => (a pp passes).2, fun pp passes => (a pp passes).1⟩, fun pp passes ρ => Proof.takesAll ((passes.each ρ.1).rooms.setup ρ.2) (fun t places l p y => ⟨passes, k pp passes ⟨ρ.1, ρ.2, places⟩ l p ⟨t, y⟩⟩) ?_⟩
  rintro x ⟨-, ⟨_, _, places⟩, rfl, y⟩; exact ⟨y.1, places, y.2⟩
end KL.Arch.InBatches
