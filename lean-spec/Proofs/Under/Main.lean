-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Seals

/-! The page's provers write the implementation's files behind its first step. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Under
open Statements Proofs.Prover Proofs.Witnesses Proofs.Framing Proofs.Keyed
open KL.Cards.Rooms (sideUnder renewalsUnder)
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {T : Tables files}

theorem frame_eq (I : Option PublicIndex) (new : Option Bytes) {old} (own : ∀ x ∈ I, x.label = old) :
    (I.map fun x => { x with label := new.getD x.label }) = I.map ({ · with label := new.getD old }) := by
  cases I; · rfl
  rw [← own _ rfl]; rfl

/-- The protocol with a framing. -/
def Variant.framed (f : DomainSeparators) : Variant files :=
  have own (g) : ∀ x ∈ (bif g then files.iop.safeguard.index else files.iop.weights.index), x.label = (files.rooms.setup 0).onceFrame g := by
    rw [files.commitIndex_eq 0 g]; split <;> rintro _ ⟨⟩; rfl
  ⟨roomSeal files f, (files.iopWith f).weights.index, (files.iopWith f).safeguard.index, (files.iopWith f).indices, index_framed f,
    (frame_eq _ _ (own false)).trans (by obtain ⟨_, _, _, _, _, _, _, _ | _⟩ := f <;> rfl), (frame_eq _ _ (own true)).trans (by obtain ⟨_, _, _, _, _, _, _, _ | _⟩ := f <;> rfl)⟩

abbrev oneTypes {setup : KL.Final.Setup} (provider : KL.Final.Provider setup) := KL.Spun.dressedTypes (setup.kernel.tagged 0) provider.planned

variable (O : files.OutputsAgree) (V : files.VerdictsAgree) [files.Faithful]
include O V

section staff
variable {batches} {staff : files.rooms.Staff} (of : OfStaff contents T batches staff)
  (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts))
include of admitted

theorem staff_realizes (f alone classes secrets h) : let b := roomSeal files f; let y := files.rooms.namesTagged (files.rooms.stamped b (roomsMade _ b h))
    let side := sideUnder staff.tagged staff.someTagged staff.blank y
    RealizesLinksAt (T := staff.tagged.best.dressedTypes) ((T.provers contents alone classes).labelled f) secrets (batches secrets) (src secrets)
      (roomsAdding (P := files.iopWith f) _ b files.placementEquiv h) side.toStrategies side.sample (renewalsUnder staff.tagged staff.links staff.someTagged staff.blank y) h :=
  byKernel% (staff_serves (.framed f) O V of admitted alone classes secrets staff.blank h)

theorem own_staff_realizes (alone classes secrets h) : let b := files.rooms.own; let y := files.rooms.namesTagged (files.rooms.stamped b (roomsMade _ b h))
    let side := sideUnder staff.tagged staff.someTagged staff.blank y
    RealizesLinksAt (T := staff.tagged.best.dressedTypes) (T.provers contents alone classes) secrets (batches secrets) (src secrets)
      (roomsAdding (P := files.iop) _ b files.placementEquiv h) side.toStrategies side.sample (renewalsUnder staff.tagged staff.links staff.someTagged staff.blank y) h :=
  byKernel% (staff_serves (.own files) O V of admitted alone classes secrets staff.blank h)
end staff

variable {provider : KL.Final.Provider (files.rooms.setup 0)} (of : OfProvider contents T provider)
include of

theorem provider_realizes (f alone classes secrets h) : let b := setSeal files f; let b' := (files.rooms.setup 0).stamped b (oneMade (files.rooms.setup 0) b h); let side := namedProvers provider b'
    let H := (T.provers contents alone classes).labelled f; let A := oneAdding (P := files.iopWith f) (files.rooms.setup 0) b (onlyPlaces of.one) h
    RealizesAt (T := oneTypes provider) H secrets (fun p texts => files.iop.Admitted p (requestsOf texts)) (src secrets) A side.toStrategies side.sample h ∧
    (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) →
      RealizesLinksAt (T := oneTypes provider) H secrets (fun p texts => files.iop.Admitted p (requestsOf texts)) (src secrets) A side.toStrategies side.sample (namedRenewals provider b') h) :=
  byKernel% (provider_serves (.framed f) O V of alone classes secrets h)

theorem own_provider_realizes (alone classes secrets h) : let b := files.rooms.own.at 0; let b' := (files.rooms.setup 0).stamped b (oneMade (files.rooms.setup 0) b h); let side := namedProvers provider b'
    let H := T.provers contents alone classes; let A := oneAdding (P := files.iop) (files.rooms.setup 0) b (onlyPlaces of.one) h
    RealizesAt (T := oneTypes provider) H secrets (fun p texts => files.iop.Admitted p (requestsOf texts)) (src secrets) A side.toStrategies side.sample h ∧
    (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) →
      RealizesLinksAt (T := oneTypes provider) H secrets (fun p texts => files.iop.Admitted p (requestsOf texts)) (src secrets) A side.toStrategies side.sample (namedRenewals provider b') h) :=
  byKernel% (provider_serves (.own files) O V of alone classes secrets h)

omit of provider in
theorem framed_pass (f) (plans : ProverSetup files) (secrets) : Serves.BatchesPass (plans.provers.labelled f) secrets (Serves.admittedTexts files.iop.Admitted) ∧
    (KL.Klv.honestLinks (files.contents 0).schedules (plans.description 0) → Serves.RenewalsPass (plans.provers.labelled f) secrets (Serves.admittedTexts files.iop.Admitted)) := by
  rcases plans.accepted with ⟨one, planned⟩ | planned
  · obtain ⟨provider, of, -⟩ := provider_exists O V ⟨secrets.1⟩ plans one planned
    exact byKernel% (provider_pass (.framed f) O V of plans.alone plans.scoresToTry secrets)
  · obtain ⟨staff, of, -⟩ := staff_of_plans O V ⟨secrets.1⟩ plans planned
    exact byKernel% ((staff_pass (.framed f) O V of (fun _ _ _ => id) plans.alone plans.scoresToTry secrets).imp_right fun k (_ : KL.Klv.honestLinks (files.contents 0).schedules (plans.description 0)) => k)

end Proofs.Under
