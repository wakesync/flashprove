-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongSharedTop.lean: zero knowledge of batches when corrupted clients send any request that has room, for kits that share a commitment and under a pinned root, at the errors of KL/ArchBatchSharedTop. Built, not claimed.
The simulators are told the bit of the try and, for each marked request, whether it is served and the bits at its place, in the room that ran.
Limits. Those of KL/ArchBatchSharedTop and ArchBatchWrongTop. Under a root what is heard is read at the provider's weights for the rows. -/
import KL.ArchBatchWrongTried
import KL.ArchBatchWrongTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open KL.Keyed.InBatches (Asked Heard)
open Keyed.InOrder.OwnCounts (Order)
open Arch.Shared (Room room)
variable [Lifetime] {copies : ℕ}
omit [Lifetime] in
/-- Through rooms, for steps that hide under keys that name places. -/
theorem Proof.movedHides {pp : Keyed.OwnCounts.PublicParameters} {M} {X : BatchedByKey 256 pp.Place M pp.Safeguards Asked Bool pp.Kit} {S : X.Hearing (Bool × Heard)} {P : RoomKeys X.argument room} (faithful : P.Faithful) (placing : Placing (room (pp := pp))) {shown R' N links turns ζ}
    (k : X.Hides S ⟨fun _ _ _ _ => True, fun place b => Keyed.InBatches.Joined.hasRoom pp place b.requests, shown⟩ (·.1) N links turns ζ) (takes : ∀ ρ b, Relation.takes R' ρ b → placing.takes (fun place => (pp.kit place.1).Admitted place.2) ρ b.requests)
    (same : ∀ ρ m g b, R'.shown ρ m g b = (List.range (placing.draws ρ b.requests + 1)).map fun r => (placing.place ρ b.requests r, shown (placing.place ρ b.requests r) m g (b.map (Prod.map asked id)))) :
    let Q := placing.seats fun ρ => ((pp.kit ρ.1).room ρ.2).allows; (X.moved Q P).Hides ((X.hearing S).moved Q P).simulator R' (·.1) N links turns ζ := by
  refine ⟨Proof.narrow (BatchedByKey.moved_hides (X := X.hearing S) (Q := placing.seats fun ρ => ((pp.kit ρ.1).room ρ.2).allows) faithful (room := Keyed.InBatches.Joined.hasRoom pp) (fun _ _ _ _ y => ⟨trivial, y⟩) (group := (·.1)) k.1) (fun ρ b t r le => ?_) same,
    BatchedByKey.moved_blind (X := X.hearing S) k.2⟩
  rw [Keyed.InBatches.Joined.hasRoom, List.map_map]; exact takes ρ b t r le
namespace Shared
open Keyed.OwnCounts (PublicParameters Planner)
variable (order : Order) (kept : Keyed.InBatches.Joined.Bit) (placings : Placings copies)
/-- The bit and what the marked clients hear, at these places. -/
def heardAt {pp : PublicParameters} (passes : pp.Passes copies) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims claims).Data pp part) (b : BatchOf Request) (place : pp.Place) : Bool × Heard :=
  (Keyed.InBatches.Joined.anyBatch passes order (kept pp)).shown place (data none) (data (.some (0 : Fin 1))) (b.map (Prod.map asked id))
def table (pp : PublicParameters) (ρ : Room pp) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims claims).Data pp part) (b : BatchOf Request) : List (pp.Place × Bool × Heard) :=
  if passes : pp.Passes copies then (List.range ((placings pp passes).draws ρ b.requests + 1)).map fun r => let place := (placings pp passes).place ρ b.requests r; (place, heardAt order kept passes data b place) else []
/-- **The sizes, the bit, and what the marked clients hear.** -/
def heard (pp : PublicParameters) (ρ : Room pp) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims claims).Data pp part) (b : BatchOf Request) : List ℕ × Bool × Heard :=
  (sizes ((pp.kit ρ.1).room ρ.2) b.requests, if passes : pp.Passes copies then heardAt order kept passes data b ((placings pp passes).place ρ b.requests 0) else (false, []))
theorem fixed (law : placings.BySizes) (one : ∀ pp passes, (placings pp passes).OneChoice) (pp ρ data data') (b b' : BatchOf Request) (room : (onBatches placings kept).room pp ρ b.requests) (_ : (onBatches placings kept).room pp ρ b'.requests)
    (e : heard order kept placings pp ρ data b = heard order kept placings pp ρ data' b') : table order kept placings pp ρ data b = table order kept placings pp ρ data' b' := by
  obtain ⟨passes, -⟩ := room
  obtain ⟨u, v⟩ := Prod.mk.inj e
  simp only [table, dif_pos passes] at v ⊢
  exact Proof.table (bit := heardAt order kept passes data b) (bit' := heardAt order kept passes data' b') (law pp passes) u (fun r le => congrArg _ (one pp passes _ _ r le)) (fun r le => congrArg _ (one pp passes _ _ r le)) v
variable {kept} (steps : ∀ pp : PublicParameters, pp.Passes copies → Steps pp) (below : ∀ pp passes, (steps pp passes).below.Hearing (Bool × Heard))
def hearing (planner : Planner) : (scheme order steps placings kept planner).Hearing fun pp => List (pp.Place × Bool × Heard) :=
  CommitAndProve.Architecture.FromKeyed.hearing fun pp => BatchedByKey.ifPassesHearing fun passes : Keyed.InOrder.OwnCounts.Passes copies order pp =>
    (((steps pp passes.once).below.hearing (below pp passes.once)).moved ((placings pp passes.once).seats fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (steps pp passes.once).keys).simulator
variable {order placings steps below}
theorem hides {ζ} (planner : Planner) (k : ∀ pp (passes : Keyed.InOrder.OwnCounts.Passes copies order pp), (steps pp passes.once).keys.Faithful ∧
      (steps pp passes.once).below.Hides (below pp passes.once) (Keyed.InBatches.Joined.anyBatch passes.once order (kept pp)) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns ζ) :
    (scheme order steps placings kept planner).HidesFromAnyClients (table order kept placings) (hearing order placings steps below planner) ζ :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches_hides fun _ _ => BatchedByKey.ifPasses_hides fun passes => Proof.movedHides (k _ passes).1 _ (k _ passes).2 (fun _ _ y => y.2) fun _ _ _ _ => dif_pos passes.once
end Shared
namespace Rooted
open Keyed.OwnRoot (PublicParameters Planner)
variable {order : Order} {kept : Keyed.InBatches.UnderRoot.Bit} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) (placings : Placings copies)
/-- The bit and what the marked clients hear, at these places. -/
def heardAt {pp : PublicParameters} (passes : pp.Passes copies) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims claims).Data pp part) (b : BatchOf Request) (place : pp.kits.Place) : Bool × Heard :=
  (Keyed.InBatches.UnderRoot.anyBatch provider passes).shown place (data none) (data (.some (0 : Fin 1))) (b.map (Prod.map asked id))
def table (pp : PublicParameters) (ρ : Room pp.kits) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims claims).Data pp part) (b : BatchOf Request) : List (pp.kits.Place × Bool × Heard) :=
  if passes : pp.Passes copies then (List.range ((placings pp passes).draws ρ b.requests + 1)).map fun r => let place := (placings pp passes).place ρ b.requests r; (place, heardAt provider passes data b place) else []
/-- **The sizes, the bit, and what the marked clients hear.** -/
def heard (pp : PublicParameters) (ρ : Room pp.kits) (data : ∀ part, (CommitAndProve.Architecture.FromKeyed.claims claims).Data pp part) (b : BatchOf Request) : List ℕ × Bool × Heard :=
  (sizes ((pp.kits.kit ρ.1).room ρ.2) b.requests, if passes : pp.Passes copies then heardAt provider passes data b ((placings pp passes).place ρ b.requests 0) else (false, []))
theorem fixed (law : placings.BySizes) (one : ∀ pp passes, (placings pp passes).OneChoice) (pp ρ data data') (b b' : BatchOf Request) (room : (onBatches kept placings).room pp ρ b.requests) (_ : (onBatches kept placings).room pp ρ b'.requests)
    (e : heard provider placings pp ρ data b = heard provider placings pp ρ data' b') : table provider placings pp ρ data b = table provider placings pp ρ data' b' := by
  obtain ⟨passes, -⟩ := room
  obtain ⟨u, v⟩ := Prod.mk.inj e
  simp only [table, dif_pos passes] at v ⊢
  exact Proof.table (bit := heardAt provider passes data b) (bit' := heardAt provider passes data' b') (law pp passes) u (fun r le => congrArg _ (one pp passes _ _ r le)) (fun r le => congrArg _ (one pp passes _ _ r le)) v
def hearing (planner : Planner) : (scheme provider placings planner).Hearing fun pp => List (pp.kits.Place × Bool × Heard) :=
  CommitAndProve.Architecture.FromKeyed.hearing fun pp => BatchedByKey.ifPassesHearing fun passes : Keyed.Joined.UnderRoot.Passes copies order pp =>
    (((Keyed.InBatches.UnderRoot.keyed provider passes.once).hearing (Keyed.InBatches.UnderRoot.hearing provider passes.once)).moved ((placings pp passes.once).seats fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) (Keyed.InBatches.UnderRoot.roomKeys provider passes.once)).simulator
theorem hides (planner : Planner) {price} (keys : ∀ pp passes, Keyed.InBatches.OnTree.price (provider.keys pp passes) = price) : (scheme provider placings planner).HidesFromAnyClients (table provider placings) (hearing provider placings planner)
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + price else 1 :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches_hides fun _ _ => BatchedByKey.ifPasses_hides fun passes =>
    Proof.movedHides (Keyed.InBatches.UnderRoot.faithful provider passes.once) _ (keys _ passes.once ▸ Keyed.InBatches.UnderRoot.hidesAny provider passes) (fun _ _ y => y.2) fun _ _ _ _ => dif_pos passes.once
end Rooted
variable {order : Order}

/-! ## The tops -/

open Keyed.InBatches.Joined in
/-- **Kits that share a commitment.** Under every law the table of places is declared, with bit and what is heard at each; under a law that follows the sizes and names one choice of places, the sizes, the bit and what is heard. -/
theorem hidesFromAnyClients_forSharedCommitments {kept} (planner : Keyed.OwnCounts.Planner) (placings : Shared.Placings copies) :
    let Hides steps below ζ := (let X := Shared.scheme order steps placings kept planner; let S := Shared.hearing order placings steps below planner; let table := Shared.table order kept placings; let heard := Shared.heard order kept placings
      X.HidesFromAnyClients table S ζ ∧ (placings.BySizes → (∀ pp passes, (placings pp passes).OneChoice) → X.HidesFromAnyClients heard (S.toldLess table heard) ζ))
    let ζ : ℝ≥0∞ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155
    (∀ provider : Provider copies order kept, Hides (Shared.fresh provider) (fun _ => hearing provider) fun queries => if queries ≤ 2 ^ 64 then ζ else 1) ∧
    ∀ provider : WithKeys.Provider copies order kept, Hides (Shared.fromKeys provider) (fun _ => WithKeys.hearing provider) fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1 :=
  have both {steps below ζ} (k : (Shared.scheme order steps placings kept planner).HidesFromAnyClients (Shared.table order kept placings) (Shared.hearing order placings steps below planner) ζ) := And.intro k fun law one => k.toldLess (Shared.fixed order kept placings law one)
  ⟨fun provider => both (Shared.hides planner fun _ passes => ⟨faithful provider passes.once, hidesAny provider passes⟩), fun provider => both (Shared.hides planner fun _ passes => ⟨WithKeys.faithful provider passes.once, WithKeys.hidesAny provider passes⟩)⟩
/-- **The same under a pinned root.** -/
theorem hidesFromAnyClients_underAPinnedRoot {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) (planner : Keyed.OwnRoot.Planner) (placings : Rooted.Placings copies) :
    let Hides ζ := (let X := Rooted.scheme provider placings planner; let S := Rooted.hearing provider placings planner; let table := Rooted.table provider placings; let heard := Rooted.heard provider placings
      X.HidesFromAnyClients table S ζ ∧ (placings.BySizes → (∀ pp passes, (placings pp passes).OneChoice) → X.HidesFromAnyClients heard (S.toldLess table heard) ζ))
    let ζ : ℝ≥0∞ := (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182
    ((∀ pp passes, provider.keys pp passes = none) → Hides fun queries => if queries ≤ 2 ^ 64 then ζ else 1) ∧ ((∀ pp passes, (provider.keys pp passes).isSome) → Hides fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1) := by
  have both {ζ} (k : (Rooted.scheme provider placings planner).HidesFromAnyClients (Rooted.table provider placings) (Rooted.hearing provider placings planner) ζ) := And.intro k fun law one => k.toldLess (Rooted.fixed provider placings law one)
  refine ⟨fun none => both ?_, fun some => both (Rooted.hides provider placings planner fun pp passes => ?_)⟩
  · simpa only [add_zero] using Rooted.hides provider placings planner (price := 0) fun pp passes => by rw [none]; rfl
  · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (some pp passes); rw [e]; rfl
end KL.Arch.InBatches
