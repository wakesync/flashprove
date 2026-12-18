-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchShared.lean: batches for kits that share a commitment, under one key for each room, in the definition of KL/ArchBatch. Definitions, and the last step for any prover. -/
import KL.ArchBatchTop
import KL.ArchBatchKitsTried
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches.Shared
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open KL.Keyed.InBatches (Asked)
open Keyed.OwnCounts (PublicParameters Planner)
open Keyed.InOrder.OwnCounts (Order)
open Keyed.InBatches.Joined (Bit hasRoom)
open Arch.Shared (Room room)
variable [Lifetime] {copies : ℕ}
abbrev Placings (copies : ℕ) : Type := ∀ pp : PublicParameters, pp.Passes copies → Placing (room (pp := pp))
/-- Steps under keys that name places, and what the keys of a room hold. -/
structure Steps (pp : PublicParameters) where
  below : BatchedByKey 256 pp.Place pp.Model pp.Safeguards Asked Bool pp.Kit
  keys : RoomKeys below.argument room
variable (order : Order) (steps : ∀ pp : PublicParameters, pp.Passes copies → Steps pp) (placings : Placings copies) (kept : Bit)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : BatchedByKey 256 (Room pp) pp.Model pp.Safeguards Request (List (pp.Place × Bool)) pp.Kit :=
  (steps pp passes).below.moved ((placings pp passes).seats fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (steps pp passes).keys
def named (pp : PublicParameters) : BatchedByKey 256 (Room pp) pp.Model pp.Safeguards Request (List (pp.Place × Bool)) pp.Kit :=
  .ifPasses (Keyed.InOrder.OwnCounts.Passes copies order pp) fun passes => keyed steps placings passes.once
def claims : Claims := { Keyed.OwnCounts.claims with Key := Room, Request _ := Request, relation := Arch.Shared.relation }
/-- **What is declared of batches**: the law's whole table of places for this batch, each with the bit of its try. The bits of a batch are equal (oneBit in KL/ArchBatchSizes), and follow secrets and all requests. -/
def onBatches : (CommitAndProve.Architecture.FromKeyed.claims claims).OnBatches where
  Told pp := List (pp.Place × Bool)
  Content _ := _
  room pp ρ l := ∃ passes, (placings pp passes).takes (fun place => (pp.kit place.1).Admitted place.2) ρ l
  shown pp ρ data l := if passes : pp.Passes copies then (List.range ((placings pp passes).draws ρ l + 1)).map fun r => let place := (placings pp passes).place ρ l r; (place, kept pp place (data none) (data (some (0 : Fin 1))) (l.map asked)) else []
  content _ := content
def scheme (planner : Planner) : CommitAndProve.Architecture.WithBatches 256 (onBatches placings kept) :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches _ planner.derive (fun _ ρ => ρ.1) (named order steps placings) (fun pp kit => (pp.kit kit).par.requests) (fun pp kit => (pp.kit kit).par.links) (·.par.turns)
variable {order steps placings kept}
theorem secure {β ε ζ} (planner : Planner) (k : ∀ pp (passes : Keyed.InOrder.OwnCounts.Passes copies order pp), let X := (steps pp passes.once).below
      X.named.Secure ((Keyed.InBatches.Joined.relation pp).inBatches (hasRoom pp) (kept pp)) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0 β ε ζ ∧ X.simulator.toSimulator.ReadsOnly BatchOf.marked ∧
      (X.batching.SameAtEachPlace X.extractor Asked.Same β ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same β) ∧ (steps pp passes.once).keys.Faithful ∧ X.argument.GivesKeys) :
    (scheme order steps placings kept planner).IsSecure (fun spec par => Keyed.InOrder.OwnCounts.Passes copies order (planner.derive spec par)) 0 β ε ζ := by
  have each pp (passes : Keyed.InOrder.OwnCounts.Passes copies order pp) := let ⟨a, b, c, d, _⟩ := k pp passes
    moved (R := Keyed.InBatches.Joined.relation pp) (R' := Arch.Shared.relation pp) (placing := placings pp passes.once) (allows := fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (group := fun ρ => ρ.1) (Admits := fun place => (pp.kit place.1).Admitted place.2) d (fun _ _ _ _ => Arch.Proof.holds_iff) a b c
  refine CommitAndProve.Architecture.FromKeyed.byKeyInBatches_isSecure (fun _ _ => BatchedByKey.ifPasses_secure fun passes => ?_) (fun _ _ => BatchedByKey.ifPasses_onLinks fun passes => (each _ passes).2)
    fun _ _ passes => ⟨BatchedByKey.ifPasses_givesKeys (fun p => (Moves.givesKeys _).2 (k _ p).2.2.2.2) passes, ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, passes.once.turns.1, fun kit => (passes.once.each kit).requests.1⟩
  simp only [onBatches, dif_pos passes.once, exists_prop_of_true passes.once]; exact (each _ passes).1
theorem oneClient (planner : Planner) (parts : ∀ pp passes, (steps pp passes).below.batching.HasParts) {Admits α β ε ζ} : let X := scheme order steps placings kept planner
    X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ := fun secure =>
  have k pp : (named order steps placings pp).batching.HasParts := BatchedByKey.ifPasses_hasParts fun _ => Proof.parts (parts ..)
  ⟨fun pp => (k pp).2.some, secure.alone _ fun pp => (k pp).1⟩
/-- Drawn tables, with fresh draws. -/
def fresh (provider : Keyed.InBatches.Joined.Provider copies order kept) (pp : PublicParameters) (passes : pp.Passes copies) : Steps pp := ⟨Keyed.InBatches.Joined.keyed provider passes, Keyed.InBatches.Joined.roomKeys provider passes⟩
end KL.Arch.InBatches.Shared
