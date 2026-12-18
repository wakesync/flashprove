-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Base

/-! A set of length keys. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty.OneSet
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference TwoParty.Carry
variable {kinds} {rooms : Rooms kinds} [Lifetime] (N : Type) (formed : rooms.FormedOnce) (other : rooms.Staff) (budget : LinkBudget)
include formed
/-- **Completeness and zero knowledge**, with a routine that is fixed or drawn. -/
theorem routinesServe : ∃ simulator, ∀ provider : rooms.Provider, other.plans = provider.plans → provider.Renews budget → ∀ safeguard weights,
    let Serves (service : Service rooms.keyedInterface) error := Serves (N := N) service.handsBitsInTurns provider.limits (claims provider safeguard weights) (Served provider safeguard weights budget) simulator (error + Lifetime.turns / 2 ^ 166)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Rooms.Routine provider.toStaff safeguard weights, provider.PicksBy routine → Serves (provider.onceService routine budget) error) ∧
    ∀ count (routines : Fin (count + 1) → Rooms.Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Serves (provider.onceDrawn routines budget keys) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨_, fun provider same renews s w => have k := Rooms.Once.routinesServeWithBits formed provider other same budget renews (safeguard := s) (weights := w)
    ⟨fun r p => serves (count := Lifetime.turns) (k.1 r p) tellsRooms (carriesRooms.mono fitting) ((FilesAll.files routes).underRule _),
      fun n r keys p => serves (k.2 n r keys p) tellsRooms (carriesRooms.mono fitting) (.keyed (fun _ => FilesAll.files routes) keys)⟩⟩
end TwoParty.OneSet
