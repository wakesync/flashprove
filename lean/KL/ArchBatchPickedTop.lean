-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedTop.lean: what the tops for batches with picks after queries share: batches of one are secure in KL/ArchPicked, and the premises can be met.
The tops are isSecure in Picked.OneSetup, Rooms, Any (each also WithKeys), Shared and Rooted, with sameVerifier or sameCheck beside them; their heads give the limits. -/
import KL.ArchBatchPickedKeys
import KL.ArchBatchPickedShared
import KL.ArchBatchPickedRootTop
import KL.ArchBatchPickedOne
import KL.PickedRootedMet
import KL.PickedMet
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches.Picked
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open Keyed.InOrder.OwnCounts (Order)
variable [Lifetime] {copies most asks : ℕ} {order : Order}
omit [Lifetime] in
theorem Proof.alone {C : Architecture.Claims} {D : C.OnBatches} {X : Architecture.HashedBatches 256 D} (parts : ∀ pp d, (∀ π, ∃ shared own, (X.batching pp d).proof shared own = π) ∧ Nonempty ((X.batching pp d).Shared → (X.batching pp d).Own)) :
    ∃ spare, ∀ Admits α β ε ζ, X.IsSecure Admits α β ε ζ → (X.alone spare).IsSecure Admits α β ε ζ := ⟨fun pp d => (parts pp d).2.some, fun _ _ _ _ _ k => k.alone _ fun pp d => (parts pp d).1⟩
omit [Lifetime] in
theorem Proof.ifPasses {Key M G Rq Told Group : Type} {Passes : Prop} {keyed : Passes → BatchedAfter 256 Key M G Rq Told Group} (k : ∀ passes, (keyed passes).batching.HasParts) : (BatchedAfter.ifPasses Passes keyed).batching.HasParts :=
  BatchedAfter.ifPasses_cases (·.batching.HasParts) k ⟨nofun, ⟨nofun⟩⟩
omit [Lifetime] in
theorem Proof.moved {Key M G Rq Told Group Room Asked : Type} [Inhabited Told] {X : BatchedAfter 256 Key M G Rq Told Group} {Q : Seats Key Rq Room Asked} {P} (k : X.batching.HasParts) : (X.moved Q P).batching.HasParts :=
  ⟨fun π => let ⟨shared, own, e⟩ := k.1 π.2; ⟨(π.1, shared), own, congrArg (π.1, ·) e⟩, k.2.map fun spare shared => spare shared.2⟩
/-- **One client.** With each request in a batch of one these schemes are secure in KL/ArchPicked at the same errors, with what batches declare as shown. -/
theorem oneClient :
    (∀ planner (sealer : KL.Picked.OneSetup.Sealer asks) rules placings, let X := OneSetup.scheme planner sealer rules placings; ∃ spare, ∀ Admits α β ε ζ, X.IsSecure Admits α β ε ζ → (X.alone spare).IsSecure Admits α β ε ζ) ∧
    (∀ planner (sealer : KL.Picked.Rooms.Sealer asks) rule placings, let X := Rooms.scheme planner sealer rule placings; ∃ spare, ∀ Admits α β ε ζ, X.IsSecure Admits α β ε ζ → (X.alone spare).IsSecure Admits α β ε ζ) ∧
    (∀ planner (sealer : KL.Picked.Any.Sealer asks) rule placings, let X := Any.scheme most planner sealer rule placings; ∃ spare, ∀ Admits α β ε ζ, X.IsSecure Admits α β ε ζ → (X.alone spare).IsSecure Admits α β ε ζ) ∧
    (∀ {kept} (tries : Shared.Tries copies order kept) placings planner (sealer : KL.Picked.Shared.Sealer asks), let X := Shared.scheme tries placings planner sealer; ∃ spare, ∀ Admits α β ε ζ, X.IsSecure Admits α β ε ζ → (X.alone spare).IsSecure Admits α β ε ζ) ∧
    ∀ {kept} papers (provider : Rooted.Provider copies order kept) placings planner (sealer : KL.Picked.Root.Sealer copies asks), let X := Rooted.scheme papers provider placings planner sealer
      ∃ spare, ∀ Admits α β ε ζ, X.IsSecure Admits α β ε ζ → (X.alone spare).IsSecure Admits α β ε ζ := by
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun tries _ _ _ => ?_, fun _ provider _ _ _ => ?_⟩ <;> refine Proof.alone fun pp d => Proof.ifPasses fun p => Proof.moved ?_
  iterate 2 exact ⟨fun π => ⟨⟨π.names, π.safeguardNames, π.batch⟩, (π.client, π.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩
  · exact ⟨fun π => ⟨(π.1, ⟨π.2.names, π.2.safeguardNames, π.2.batch⟩), (π.2.client, π.2.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩
  all_goals exact ⟨fun π => ⟨(π.1, π.2.1, ⟨π.2.2.names, π.2.2.safeguardNames, π.2.2.batch⟩), (π.2.2.client, π.2.2.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩
/-- **Not empty.** Sealers that the indexer takes, laws of the places that take batches, and providers exist; behind the programs' yeses see Arch.Top.notEmpty and KL/PickedMet. -/
theorem notEmpty {papers} :
    (type_of% @KL.Picked.OneSetup.someSealer ∧ type_of% @KL.Picked.Rooms.someSealer ∧ type_of% (KL.Picked.Any.someSealer most) ∧ type_of% (KL.Picked.Shared.someSealer (copies := copies) (order := order)) ∧
      type_of% (KL.Picked.Root.someSealer (copies := copies) (order := order) (papers := papers))) ∧
    (type_of% (@InBatches.notEmpty _) ∧ type_of% (@InBatches.notEmpty_forAnyKeys _) ∧ type_of% (InBatches.notEmpty_forKits (copies := copies) (order := order))) ∧
    type_of% (Shared.notEmpty (copies := copies) (order := order)) ∧ type_of% (Rooted.notEmpty (copies := copies) (order := order)) :=
  ⟨⟨@KL.Picked.OneSetup.someSealer, @KL.Picked.Rooms.someSealer, KL.Picked.Any.someSealer most, KL.Picked.Shared.someSealer, KL.Picked.Root.someSealer⟩, ⟨@InBatches.notEmpty _, @InBatches.notEmpty_forAnyKeys _, InBatches.notEmpty_forKits⟩, Shared.notEmpty, Rooted.notEmpty⟩
end KL.Arch.InBatches.Picked
