-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Base

/-! Values and served records for sets under roots. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
namespace Ring
variable {J : Final.Ring} (x : J.circle.Secrets) (hash : Hash)
/-- Each turn has the values of its set. -/
def claimsOn (P : Type) := claimsOfSets (fun i => (J.site i).provider) (fun i => (x.own i).2) (fun i => (x.own i).1) P
def claims : Claims J.onceInterface J.circle.interface.Mode := claimsOn x _
/-- Each set serves as alone, under one commitment for each master, and each bond or twin passes under these stamps. -/
def ServedUnder (r : Record J.keyedInterfaceAsRun) (stamps : Fin J.n → Bool → Tag × Bytes) : Prop :=
  ((∀ i, OneSet.AsRunBy (J.site i).provider (x.own i).1 (J.site i).budget (J.site i).rooms.outer (Final.Provider.Opens (setup := (J.site i).rooms.setup 0) (x.own i).2 (x.own i).1 hash) hash
    (Record.only (I := keyedTurns Unit) r.without i)) ∧ Final.Ring.OneId r.published) ∧ J.circle.BondsPassOnce hash r.published stamps
/-- Each key that ran stands for the one that was asked, and its verifier accepts requests as for a setup. -/
def Served (r : Record J.onceInterface) : Prop :=
  (ServedUnder x hash { r.asRun with published := r.published.1 } r.published.2 ∧ ∀ shown ∈ r.turns, ⟨shown.2.1.1.1, (J.site _).member.standsFor shown.2.1.1.2⟩ = shown.1) ∧
  AcceptedAt (fun i => (J.site i).provider) (fun i => (x.own i).2) (fun i => (x.own i).1) (fun i => (J.site i).rooms.outer) hash r.published.1.1 r.handed
end Ring

/-! ## Proofs -/
namespace Carry
variable {J : Final.Ring} (x : J.circle.Secrets)
abbrev RingFits (m : J.circle.interface.Mode) := Provability (J.site m.1).provider (x.own _).2 (x.own _).1 m.2
theorem ringFits [Lifetime] (m l) (a : J.circle.limits.admits m l) : RingFits x m l := fitting _ _ a
variable {x} in
theorem servedUnder {h u stamps hd} (k : Final.Ring.ServedUnder x h u stamps) : Ring.ServedUnder x h (recorded u hd) stamps := ⟨⟨fun i => asRunBy (k.1.1 i), k.1.2⟩, k.2⟩
theorem carriesRingFits : Carries (Ring.claims x) (RingFits x) () openingAt seatInTurn (Final.Ring.OnceServed x) (Ring.Served x) := .of fun h u _ _ _ _ hd k shows items =>
  ⟨⟨servedUnder k.1, k.2⟩, acceptedAt k.1.1.1 shows items⟩
theorem carriesRing [Lifetime] : Carries (Ring.claims x) J.circle.limits.admits () openingAt seatInTurn (Final.Ring.OnceServed x) (Ring.Served x) := (carriesRingFits x).mono (ringFits x)
variable (J) in
abbrev ringReads : Reads J.circle.interface.Mode J.circle.interface.Mode (J.circle.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (Option ℕ)) := inTurnsReads (fun _ d => d.2.isSome) fun _ => Prod.mk
theorem tellsRing : Tells (Ring.claims x) (ringReads J) (servedSlots ·.2.2) bitsInTurn (Circle.leak x) :=
  tellsSets (provider := fun i => (J.site i).provider) (s := fun i => (x.own i).2) (w := fun i => (x.own i).1) (P := J.onceInterface.Published)
end Carry
end TwoParty
