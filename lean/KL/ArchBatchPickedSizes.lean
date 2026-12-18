-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedSizes.lean: the tops of KL/ArchBatchPickedTop with what KL/ArchBatchSizes declares: the sizes of a batch, and for kits one bit. The errors stay, and the limits of both files hold. -/
import KL.ArchBatchPickedTop
import KL.ArchBatchPickedTold
import KL.ArchBatchSizes
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches.Picked
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open KL.Picked (pickedError)
open Keyed.InOrder.OwnCounts (Order)
open Arch.Shared (Room room)
variable [Lifetime] {copies most asks : ℕ} {order : Order}
/-- **One setup**, by one rule with fresh draws, and with all draws from keys. -/
theorem bySizes (planner : Keyed.OneSetup.Planner) (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.OneSetup.Sealer asks) (placings : InBatches.OneSetup.Placings) (law : placings.BySizes) : let ε a b := pickedError (asks + 144) (a + b)
    (∀ rules, ((OneSetup.scheme planner sealer rules placings).declaring fun (pp : Keyed.OneSetup.PublicParameters) _ _ => sizes pp.files).IsSecure (fun spec par => KL.Picked.OneSetup.Admitted sealer ⟨planner spec par, spec, par⟩) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ runs, ((OneSetup.WithKeys.scheme planner sealer runs placings).declaring fun (pp : Keyed.OneSetup.PublicParameters) _ _ => sizes pp.files).IsSecure (fun spec par => KL.Picked.OneSetup.Admitted sealer ⟨planner spec par, spec, par⟩) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  ⟨fun rules => (OneSetup.isSecure planner few sealer rules placings).declaring (showsOnlySizes.1 _ law), fun runs => (OneSetup.WithKeys.isSecure planner few sealer runs placings).declaring (showsOnlySizes.1 _ law)⟩
/-- **Rooms.** -/
theorem bySizes_forRooms (planner : Keyed.Rooms.Planner) (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Rooms.Sealer asks) (placings : InBatches.Rooms.Placings) (law : placings.BySizes) : let ε a b := pickedError (asks + 4484) (a + b)
    (∀ rule, ((Rooms.scheme planner sealer rule placings).declaring fun (pp : Keyed.Rooms.PublicParameters) ρ _ => sizes (pp.room ρ)).IsSecure (fun spec par => KL.Picked.Rooms.Admitted sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ runs, ((Rooms.WithKeys.scheme planner sealer runs placings).declaring fun (pp : Keyed.Rooms.PublicParameters) ρ _ => sizes (pp.room ρ)).IsSecure (fun spec par => KL.Picked.Rooms.Admitted sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  ⟨fun rule => (Rooms.isSecure planner few sealer rule placings).declaring (showsOnlySizes.2.1 _ law), fun runs => (Rooms.WithKeys.isSecure planner few sealer runs placings).declaring (showsOnlySizes.2.1 _ law)⟩
/-- **Any keys** whose numbers lie below a bound. -/
theorem bySizes_forAnyKeys (planner : Keyed.Any.Planner) (few : asks + 138 * most ≤ 2 ^ 40) (sealer : KL.Picked.Any.Sealer asks) (placings : InBatches.Any.Placings) (law : placings.BySizes) : let ε a b := pickedError (asks + 138 * most + 4) (a + b)
    (∀ rule, ((Any.scheme most planner sealer rule placings).declaring fun (pp : Keyed.Any.PublicParameters) (ρ : pp.Name) _ => sizes (pp.publicFiles ρ)).IsSecure (fun spec par => KL.Picked.Any.Admitted most sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ runs, ((Any.WithKeys.scheme most planner sealer runs placings).declaring fun (pp : Keyed.Any.PublicParameters) (ρ : pp.Name) _ => sizes (pp.publicFiles ρ)).IsSecure (fun spec par => KL.Picked.Any.Admitted most sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  ⟨fun rule => (Any.isSecure planner few sealer rule placings).declaring (showsOnlySizes.2.2 _ law), fun runs => (Any.WithKeys.isSecure planner few sealer runs placings).declaring (showsOnlySizes.2.2 _ law)⟩
/-- **Kits that share a commitment**, with all draws from keys: the sizes and one bit. -/
theorem bySizes_forSharedCommitments {kept} (tries : Shared.Tries copies order kept) (placings : InBatches.Shared.Placings copies) (law : placings.BySizes) (planner : Keyed.OwnCounts.Planner) (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Shared.Sealer asks) :
    let ε a b := KL.Picked.Kits.kitsError (asks + 4608) (a + b)
    ((Shared.scheme tries placings planner sealer).declaring fun (pp : Keyed.OwnCounts.PublicParameters) (ρ : Room pp) data l => (sizes ((pp.kit ρ.1).room ρ.2) l, InBatches.Shared.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l)).IsSecure
      (fun spec par => KL.Picked.Shared.Admitted copies order sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 :=
  (Shared.isSecure tries placings planner few sealer).declaring (InBatches.Proof.sharedFixed (fun pp passes w s place => InBatches.Proof.keptFirst fun batch a b c => (tries.fits pp passes place w s batch a b c).1) law)
/-- **The same under a pinned root**, with fresh draws and with draws from keys. -/
theorem bySizes_underAPinnedRoot {kept} (papers) (provider : Rooted.Provider copies order kept) (placings : InBatches.Rooted.Placings copies) (law : placings.BySizes) (planner : Keyed.OwnRoot.Planner) (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Root.Sealer copies asks) :
    let X := (Rooted.scheme papers provider placings planner sealer).declaring fun (pp : Keyed.OwnRoot.PublicParameters) (ρ : Room pp.kits) data l => (sizes ((pp.kits.kit ρ.1).room ρ.2) l, InBatches.Rooted.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l)
    let Admits spec par := KL.Picked.Root.Admitted order papers sealer (planner.derive spec par); let ε a b := KL.Picked.Root.rootedError (asks + 10784) (a + b); let ζ : ℝ≥0∞ := (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182
    ((∀ pp passes, provider.keys pp passes = none) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ else 1) ∧
    ((∀ pp passes, (provider.keys pp passes).isSome) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1) := by
  have fixed : (InBatches.Rooted.onBatches kept placings).FixedBy fun (pp : Keyed.OwnRoot.PublicParameters) (ρ : Room pp.kits) data l => (sizes ((pp.kits.kit ρ.1).room ρ.2) l, InBatches.Rooted.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l) := by
    rintro pp ρ data data' l l' ⟨passes, a⟩ ⟨_, b⟩ e
    obtain ⟨u, v⟩ := Prod.mk.inj e
    have k w s {l} (t) := (InBatches.Proof.evenInKits (order := order) (ρ := ρ) (l := l) passes.each (placings pp passes) (kept := fun place => kept pp place w s) (fun place => InBatches.Proof.keptFirst fun batch a b c => (provider.fits pp passes place _ _ batch a b c).1) t).1
    simp only [InBatches.Rooted.bit, exists_prop_of_true passes, Bool.decide_eq_true] at v
    simp only [InBatches.Rooted.onBatches, dif_pos passes]
    exact InBatches.Proof.table (bit := fun place => kept pp place _ _ _) (bit' := fun place => kept pp place _ _ _) (law pp passes) u (k _ _ a) (k _ _ b) v
  have k := Rooted.isSecure papers provider placings planner few sealer
  exact ⟨fun y => (k.1 y).declaring fixed, fun y => (k.2 y).declaring fixed⟩
end KL.Arch.InBatches.Picked
