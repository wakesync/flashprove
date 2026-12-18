-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedSetRooted.lean: KL/ArchPickedSetMore under a pinned root. Error and limits are those of KL/PickedSetRooted and ArchPickedMore. -/
import KL.ArchPickedSetMore
import KL.PickedSetRooted
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.Picked.Rooted
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Given CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
open CommitAndProve.Architecture.FromKeyed (SetsByKey hashedByKey_sets)
open KL.Arch.Proof
open Keyed.OwnRoot (Planner PublicParameters)
open KL.Picked.Root (Sealer Digests Tries)
open Arch.Shared (Room room)
open Arch.Rooted (Placings Bit claims)
variable [Lifetime] {copies : ℕ} {seatings order kept} (papers : KL.Picked.Root.Papers) (tries : Tries copies order seatings kept) {pp : PublicParameters}
attribute [local irreducible] KL.Picked.Root.own in
def keyedSetter (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) (placing : Placing room (Arch.Shared.among pp.kits)) : (keyed tries passes bytes placing).linking.Setter Bool :=
  (placing.moves fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows).byKeySetter ((roomKeys tries passes bytes).tried (tries.attempt pp passes bytes) order.key) (KL.Picked.Root.setter tries passes bytes)
def setter (placings : Placings copies) (pp : PublicParameters) (d : Digests copies pp) : (named papers tries placings pp d).linking.Setter Bool :=
  ByKeyAfter.setterIf fun takes : KL.Picked.Root.Takes order papers pp d => keyedSetter tries takes.once (d.1 takes.once).1 (placings pp takes.once)
variable (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer copies asks) (placings : Placings copies) (bit : Bit) (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Rooted.relation pp).showing (bit pp)) (kept pp))
include even
attribute [local irreducible] KL.Picked.Root.own HidesBy KL.Picked.Root.setter in
theorem setsAt {d} (takes : KL.Picked.Root.Takes order papers pp d) {l : QueryLog} (le : l.length ≤ 2 ^ 66) : let X := keyed tries takes.once (d.1 takes.once).1 (placings pp takes.once)
    HidesBy l ((Arch.Rooted.relation pp).showing (bit pp)).withLinks (X.linking.argument (·.1)) (byGroup (·.1) pp.par.turns fun kit => renewing (pp.kits.kit kit).par.links (pp.kits.kit kit).par.requests pp.par.turns)
      (fun f => ((keyedSetter tries takes.once (d.1 takes.once).1 (placings pp takes.once)).at f).linked (·.1)) fun t => if t ≤ 2 ^ 64 then Keyed.Ring.plainError takes.once.tree.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 := by
  have k := Moves.hidesByKey (group := fun ρ : Room pp.kits => ρ.1) (tried (faithful tries _ _) _ _) (carried placings bit even takes.once) (KL.Picked.Root.Proof.setsAt tries takes le)
  exact k
include few
attribute [local irreducible] HidesBy keyedSetter keyed in
/-- **Zero knowledge under a pinned root, by a simulator that reads no query**, up to one bit a request. -/
theorem hidesBySetting : (scheme papers tries planner sealer placings bit).HidesBySetting (setter papers tries placings)
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := by
  refine HashedByKey.hidesBySetting (n := 2 ^ 56) (c := 7) (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Ring.plainError_le le_rfl))
    (fun pp => (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((KL.Picked.Root.Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound) fun spec par d => ⟨(both papers tries sealer placings bit even d).2.1, fun l le => ?_⟩
  refine ByKeyAfter.setter_cases _ (fun X S => HidesBy l _ (X.linking.argument _) _ (fun f => (S.at f).linked _) _) (fun p => HidesBy.within (setsAt papers tries placings bit even p (l := l) (by omega)) ?_) fun X e => HidesBy.refused (by simp only [LinkingByKey.argument, e]; rfl) fun _ => PMF.pure_map ..
  have fewer : p.once.tree.ring.copies ≤ copies := p.once.few.2
  unfold Keyed.Ring.plainError; gcongr
/-- The same in the seven steps. -/
theorem setsInSteps : SetsByKey (scheme papers tries planner sealer placings bit) (·.par.turns) (fun pp d => (named papers tries placings pp d).extractor) (fun pp d => (named papers tries placings pp d).simulator) (setter papers tries placings)
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := hashedByKey_sets (fun _ _ => rfl) (hidesBySetting papers tries planner few sealer placings bit even)
end KL.Arch.Picked.Rooted
