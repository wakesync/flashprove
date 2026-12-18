-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchScheme.lean: batches under one key for each room, on the requests and relations of KL/ArchRequestScheme. Definitions, and the last step for any line-up. -/
import KL.ArchBatchFiles
import KL.ArchBatchMoved
import KL.ArchBatchFrom
import KL.ArchRequestSecure
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open KL.Keyed.InBatches (Asked)
open Lifetime (turns)
def asked (x : Request) : Asked := ⟨x.score, x.words, x.reply, some x.bits⟩
/-- What the commitment to a request fixes: all but the score. -/
def content (x : Request) : List Token × List Token × ℕ := (x.words, x.reply, x.bits)
section
variable {Mode Room Group W S Told Sh Sh' : Type}
/-- **The law of a batch's places**: a number up to a bound is drawn, and names places of the room. Both may follow all requests of the batch, not the secrets. With bound 0 it is a rule. Laws that read the sizes alone: KL/ArchBatchSizes. -/
structure Placing (room : Mode → Room) where
  draws : Room → List Request → ℕ
  place : Room → List Request → ℕ → Mode
  stays : ∀ ρ l r, room (place ρ l r) = ρ
abbrev Placing.seats {room : Mode → Room} (placing : Placing room) (allows : Room → List Token → Bool) : Seats Mode Asked Room Request := ⟨room, asked, fun ρ x => allows ρ x.text, placing.draws, placing.place, placing.stays⟩
/-- The room takes a batch that all places that may be drawn admit. -/
def Placing.takes {room : Mode → Room} (placing : Placing room) (Admits : Mode → List ClientRequest → Prop) (ρ : Room) (l : List Request) : Prop := ∀ r ≤ placing.draws ρ l, Admits (placing.place ρ l r) (l.map fun x => Keyed.alone x.score x.below)
/-- A rule that finds places for each batch that some places admit. -/
theorem placed {room : Mode → Room} (onto : room.Surjective) (Admits) : ∃ placing : Placing room, placing.draws = 0 ∧ ∀ mode l, Admits mode (l.map fun x => Keyed.alone x.score x.below) → placing.takes Admits (room mode) l := by
  let Some ρ (l : List Request) mode := room mode = ρ ∧ Admits mode (l.map fun x => Keyed.alone x.score x.below)
  refine ⟨⟨0, fun ρ l _ => if some : ∃ mode, Some ρ l mode then some.choose else (onto ρ).choose, fun ρ l _ => by split <;> rename_i k; exacts [k.choose_spec.1, (onto ρ).choose_spec]⟩, rfl, fun mode l k _ _ => ?_⟩
  have some : ∃ other, Some (room mode) l other := ⟨mode, rfl, k⟩
  exact (congrArg (Admits · _) (dif_pos some)).mpr some.choose_spec.2
theorem apart {x y} (same : (asked x).Same (asked y)) : content x = content y := let ⟨u, v⟩ := Prod.mk.inj same.1; Prod.ext u (Prod.ext v (same.2 _ rfl _ rfl))
variable [Inhabited Told] {X : BatchedByKey 256 Mode W S Asked Told Group} {room : Mode → Room} {placing : Placing room} {allows : Room → List Token → Bool} {P : RoomKeys X.argument room}
/-- **The last step**: score and places leave the key. -/
theorem moved (faithful : P.Faithful) {R : Relation Mode W S Asked Sh} {R' : Relation Room W S Request Sh'} {Admits : Mode → List ClientRequest → Prop} {shown} (same : ∀ mode w s x, R'.holds (room mode) w s x ↔ allows (room mode) x.text ∧ R.holds mode w s (asked x))
    {group : Room → Group} {N links count α β ε ζ} (secure : X.named.Secure (R.inBatches (fun mode l => Admits mode (l.map Asked.client)) shown) (group <| room ·) N links count α β ε ζ) (blind : X.simulator.toSimulator.ReadsOnly BatchOf.marked)
    (places : X.batching.SameAtEachPlace X.extractor Asked.Same β ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same β) : let Q := placing.seats allows; let Y := X.moved Q P
    Y.Secure (R'.inBatches (placing.takes Admits) (Q.shown shown)) content group N links count α β ε ζ ∧ Y.batching.SameOnLinks Y.linking Y.extractor (content · = content ·) β := by
  intro Q Y
  have e : placing.takes Admits = Q.takes fun mode l => Admits mode (l.map Asked.client) := by funext ρ l; simp only [Placing.takes, Seats.takes, List.map_map]; rfl
  exact ⟨⟨e ▸ BatchedByKey.moved_named (Q := Q) faithful same secure, BatchedByKey.moved_blind blind, BatchedByKey.moved_places (Q := Q) faithful (fun _ _ _ _ _ => apart) places.1⟩,
    BatchedByKey.moved_onLinks (Q := Q) faithful (fun _ _ _ _ _ => apart) places.2⟩
end
variable [Lifetime]

/-! ## One setup -/

namespace OneSetup
open Keyed.OneSetup (PublicParameters Planner)
open Keyed.InBatches.OneSetup (Serving)
abbrev Placings : Type := ∀ pp : PublicParameters, pp.Passes → Placing fun _ : pp.files.Places => ()
abbrev Providers : Type 1 := ∀ pp : PublicParameters, pp.Passes → Serving pp
/-- Tables filled by a rule, with fresh draws. -/
def byRule (rules : Keyed.OneSetup.Rules) : Providers := fun pp passes => Keyed.Once.OneSetup.provider (rules pp passes)
/-- Rules to draw from, and a key schedule for all draws. -/
structure Run {pp : PublicParameters} (passes : pp.Passes) where
  count : ℕ
  rules : Fin (count + 1) → Keyed.OneSetup.Rule passes
  keys : KeyPlan (Keyed.Turn (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard)
def fromKeys (runs : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) : Providers := fun pp passes => Keyed.InBatches.OneSetup.Proof.drawn (runs pp passes).rules (runs pp passes).keys
variable {pp : PublicParameters}
def roomKeys (passes : pp.Passes) (provider : Serving pp) : RoomKeys (Keyed.InBatches.OneSetup.keyed passes provider).byKey.argument fun _ => () := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun _ => passes.first) id (.refl _) (.refl _)
def keyed (passes : pp.Passes) (provider : Serving pp) (placing : Placing fun _ : pp.files.Places => ()) : BatchedByKey 256 Unit pp.files.Weights pp.files.Safeguard Request (List (pp.files.Places × Unit)) Unit :=
  (Keyed.InBatches.OneSetup.keyed passes provider).byKey.moved (placing.seats fun _ => pp.files.allows) (roomKeys passes provider)
variable (providers : Providers) (placings : Placings)
def named (pp : PublicParameters) : BatchedByKey 256 Unit pp.files.Weights pp.files.Safeguard Request (List (pp.files.Places × Unit)) Unit :=
  .ifPasses (Keyed.Once.OneSetup.Passes pp) fun passes => keyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses)
/-- **What is declared of batches**: the law's whole table of places for this batch, of which a proof shows the drawn ones. It hides the requests only as far as the law ignores them. -/
def onBatches : (CommitAndProve.Architecture.FromKeyed.claims (Arch.OneSetup.claims Arch.OneSetup.alone)).OnBatches where
  Told pp := List (pp.files.Places × Unit)
  Content _ := _
  room pp ρ l := ∃ passes, (placings pp passes).takes pp.files.Admitted ρ l
  shown pp ρ _ l := if passes : pp.Passes then (List.range ((placings pp passes).draws ρ l + 1)).map fun r => ((placings pp passes).place ρ l r, ()) else []
  content _ := content
def scheme (planner : Planner) : CommitAndProve.Architecture.WithBatches 256 (onBatches placings) :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches _ (fun spec par => ⟨planner spec par, spec, par⟩) (fun _ _ => ()) (named providers placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
end OneSetup

/-! ## Rooms -/

namespace Rooms
open Keyed.Rooms (PublicParameters Planner)
open Keyed.InBatches.Rooms (Serving)
abbrev Placings : Type := ∀ pp : PublicParameters, pp.Passes → Placing fun mode : pp.Mode => mode.1
abbrev Providers : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes), Serving passes
def byRule (rule : Keyed.Rooms.Rule) : Providers := fun pp passes => Keyed.Once.Rooms.serving passes (rule pp passes)
structure Run {pp : PublicParameters} (passes : pp.Passes) where
  count : ℕ
  rules : Fin (count + 1) → passes.Rule
  keys : KeyPlan (Keyed.Turn (Keyed.Indexed.Rooms.Tagged passes.rooms) pp.Weights pp.Safeguard)
def fromKeys (runs : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) : Providers := fun pp passes => Keyed.InBatches.Rooms.Proof.drawn (runs pp passes).rules (runs pp passes).keys
variable {pp : PublicParameters}
def roomKeys (passes : pp.Passes) (provider : Serving passes) : RoomKeys (Keyed.InBatches.Rooms.keyed passes provider).byKey.argument (·.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (Arch.Rooms.home passes) id (.refl _) (.refl _)
def keyed (passes : pp.Passes) (provider : Serving passes) (placing : Placing fun mode : pp.Mode => mode.1) : BatchedByKey 256 pp.Room pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  (Keyed.InBatches.Rooms.keyed passes provider).byKey.moved (placing.seats fun ρ => (pp.room ρ).allows) (roomKeys passes provider)
variable (providers : Providers) (placings : Placings)
def named (pp : PublicParameters) : BatchedByKey 256 pp.Room pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  .ifPasses (Keyed.Once.Rooms.Passes pp) fun passes => keyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses)
def onBatches : (CommitAndProve.Architecture.FromKeyed.claims (Arch.Rooms.claims Arch.Rooms.alone)).OnBatches where
  Told pp := List (pp.Mode × Unit)
  Content _ := _
  room pp ρ l := ∃ passes, (placings pp passes).takes pp.Admitted ρ l
  shown pp ρ _ l := if passes : pp.Passes then (List.range ((placings pp passes).draws ρ l + 1)).map fun r => ((placings pp passes).place ρ l r, ()) else []
  content _ := content
def scheme (planner : Planner) : CommitAndProve.Architecture.WithBatches 256 (onBatches placings) :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches _ planner.derive (fun _ _ => ()) (named providers placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
end Rooms
end KL.Arch.InBatches
