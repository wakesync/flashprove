-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedSetMore.lean: KL/PickedSetMoved and ArchPickedSetTop for any keys and for kits that share a commitment. Errors and limits are those of KL/PickedSetKeys, PickedSetShared and ArchPickedMore. -/
import KL.ArchPickedSetTop
import KL.ArchPickedMore
import KL.PickedSetKeys
import KL.PickedSetShared
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.Picked
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Given CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
open CommitAndProve.Architecture.FromKeyed (Sets SetsByKey hashed_sets hashedByKey_sets)
open KL.Arch.Proof
open Lifetime (turns)
variable [Lifetime]
namespace Any
open Keyed.Any (Planner PublicParameters)
variable {most : ℕ} (planner : Planner) {asks : ℕ} (few : asks + 138 * most ≤ 2 ^ 40) (sealer : KL.Picked.Any.Sealer asks) (rule : Keyed.Any.Rule) (placings : Arch.Any.Placings Arch.Any.alone)
variable (most) in
def setter (pp : PublicParameters) (d : KL.Picked.Any.Digests pp) : (named most rule placings pp d).linking.Setter Unit := NamedAfter.setterIf fun takes : KL.Picked.Any.Takes most pp d => let bytes := d.1 takes.toAreKeys; let own := rule pp takes.toPasses
  ((placings pp takes.toPasses).moves fun ρ => (pp.publicFiles ρ).allows).linkingSetter (roomKeys bytes own) (KL.Picked.Any.setter takes.toPasses bytes own)
include few
/-- **Zero knowledge for any keys, by a simulator that reads no query.** -/
theorem hidesBySetting : (scheme most planner sealer rule placings).HidesBySetting (setter most rule placings) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 :=
  have C pp (passes : PublicParameters.Passes pp) := carriesAlike (allows := fun ρ => (pp.publicFiles ρ).allows) (R := pp.relation) (R' := Arch.Any.relation Arch.Any.alone pp) (placings pp passes) (fun _ _ _ _ => holds_iff) fun _ _ => And.right
  have faithful {pp} {passes : PublicParameters.Passes pp} bytes (rule : passes.Rule) : (roomKeys bytes rule).Faithful := late
  NamedAfter.hidesBySetting (C := Arch.Any.claims _) (KL.Picked.Any.Proof.few few sealer) Keyed.Once.setError_le fun _ _ _ takes =>
    ⟨⟨(KL.Picked.Any.Proof.hides takes.toChecked _ _).1.map _, (le_min_iff.1 takes.requests.2).2⟩, fun _ le => Moves.hidesBy (faithful _ _) (C _ _) (KL.Picked.Any.Proof.sets takes.toChecked _ _ le)⟩
/-- The same in the seven steps. -/
theorem setsInSteps : Sets (scheme most planner sealer rule placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp d => (named most rule placings pp d).extractor) (fun pp d => (named most rule placings pp d).simulator) (setter most rule placings)
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 := hashed_sets (fun _ _ => ⟨rfl, rfl, rfl⟩) (hidesBySetting planner few sealer rule placings)
end Any
namespace Shared
open Keyed.OwnCounts (Planner PublicParameters)
open KL.Picked.Shared (Sealer Digests Tries)
open Arch.Shared (Room room Placings Bit claims)
variable {copies : ℕ} {seatings order kept} (tries : Tries copies order seatings kept) {pp : PublicParameters}
attribute [local irreducible] KL.Picked.Shared.own in
def keyedSetter (passes : pp.Passes copies) (bytes : passes.beside.Seal) (placing : Placing room (Arch.Shared.among pp)) : (keyed tries passes bytes placing).linking.Setter Bool :=
  (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows).byKeySetter ((roomKeys tries passes bytes).tried (tries.attempt pp passes bytes) order.key) (KL.Picked.Shared.setter tries passes bytes)
def setter (placings : Placings copies) (pp : PublicParameters) (d : Digests pp) : (named tries placings pp d).linking.Setter Bool :=
  ByKeyAfter.setterIf fun takes : KL.Picked.Shared.Takes copies order pp d => keyedSetter tries takes.once (d.1 takes.once.toAreKits) (placings pp takes.once)
variable (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (placings : Placings copies) (bit : Bit) (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Shared.relation pp).showing (bit pp)) (kept pp))
include even
attribute [local irreducible] KL.Picked.Shared.own HidesBy KL.Picked.Shared.setter in
theorem setsAt {d} (takes : KL.Picked.Shared.Takes copies order pp d) {l : QueryLog} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) : let X := keyed tries takes.once (d.1 takes.once.toAreKits) (placings pp takes.once)
    HidesBy l ((Arch.Shared.relation pp).showing (bit pp)).withLinks (X.linking.argument (·.1)) (byGroup (·.1) pp.par.turns fun kit => renewing (pp.kit kit).par.links (pp.kit kit).par.requests pp.par.turns)
      (fun f => ((keyedSetter tries takes.once (d.1 takes.once.toAreKits) (placings pp takes.once)).at f).linked (·.1)) fun t => if t ≤ 2 ^ 64 then Keyed.Beside.plainError takes.once.beside + Lifetime.square / 2 ^ 195 + 5 * stuckAt l else 1 := by
  have k := Moves.hidesByKey (group := fun ρ : Room pp => ρ.1) (tried (faithful tries _ _) _ _) (carried placings bit even takes.once) (KL.Picked.Shared.Proof.setsAt tries takes le)
  exact k
include few
attribute [local irreducible] HidesBy keyedSetter keyed in
/-- **Zero knowledge for kits that share a commitment, by a simulator that reads no query**, up to one bit a request. -/
theorem hidesBySetting : (scheme tries planner sealer placings bit).HidesBySetting (setter tries placings)
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 := by
  refine HashedByKey.hidesBySetting (n := 2 ^ 56) (c := 5) (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Beside.plainError_le le_rfl))
    (fun pp => (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((KL.Picked.Shared.Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound) fun spec par d => ⟨(both tries sealer placings bit even d).2.1, fun l le => ?_⟩
  refine ByKeyAfter.setter_cases _ (fun X S => HidesBy l _ (X.linking.argument _) _ (fun f => (S.at f).linked _) _) (fun p => HidesBy.within (setsAt tries placings bit even p le) ?_) fun X e => HidesBy.refused (by simp only [LinkingByKey.argument, e]; rfl) fun _ => PMF.pure_map ..
  have fewer : p.once.beside.copies ≤ copies := p.once.few.2
  unfold Keyed.Beside.plainError; gcongr
/-- The same in the seven steps. -/
theorem setsInSteps : SetsByKey (scheme tries planner sealer placings bit) (·.par.turns) (fun pp d => (named tries placings pp d).extractor) (fun pp d => (named tries placings pp d).simulator) (setter tries placings)
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 := hashedByKey_sets (fun _ _ => rfl) (hidesBySetting tries planner few sealer placings bit even)
end Shared
end KL.Arch.Picked
