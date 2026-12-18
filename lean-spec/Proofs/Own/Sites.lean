-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.FramedSites
import Proofs.Earlier.PickedInstallations
import Proofs.Earlier.Staggered
import Proofs.Own.Extend

open scoped Proofs.Conditions

/-! Sites, installations and rules, completed to all secrets, with the same public parts and services. -/

noncomputable section
open scoped Classical
namespace Proofs.Own
open Statements
attribute [local irreducible] drawSalts withWorkFallback drawShared

abbrev Starts := ((Bool → RandomTape) × Salts → (Bool → RandomTape) × Salts) → RandomizedAlgorithm (Commitment × ProofStrings × Kept)

abbrev totalSites (J : CoServices) : CoServices := { J with
  member i := { J.member i with proverDescription := narrowed (J.member i).proverDescription (J.tables · i) }
  tables c i := filled (J.member i).proverDescription (J.tables · i) c }

scoped instance (J : CoServices) : (totalSites J).Total := ⟨fun c i => filled_all (J.member i).proverDescription (J.tables · i) c⟩

section
variable {J : CoServices} (y : J.Secrets)

theorem right (i) : Right (J.member i).proverDescription (J.tables · i) (y.own i) := fun c => y.areWitnesses c i

theorem sites_matrix (c i) : ((totalSites J).tables c i).matrix (y.own i) = (J.tables c i).matrix (y.own i) := patched_matrix _ _ _ (right y i)

abbrev liftSites : (totalSites J).Secrets where
  own := y.own
  scoresToTry := y.scoresToTry
  tied c i j g e := by rw [sites_matrix, sites_matrix]; exact y.tied c i j g e
  areWitnesses c i := (totalSites J).areWitnesses c i _

theorem sites_limits : J.limits y = (totalSites J).limits (liftSites y) :=
  congrArg (fun F : ∀ i, (J.iop i).BatchLayout → _ → Prop => jointLimits (P := J.iop) fun i p l => F i p ((J.provers y 0 i).scored (y.own i).1 l))
    (funext fun i => narrowed_fits (right y i))

theorem site_same (c i) : let H' := (totalSites J).provers (liftSites y) c i; Same (J.provers y c i) H'.both H'.onlineProver (y.own i) :=
  patched_same _ (right y i) (y.areWitnesses c i) _ _

theorem site_framed (c i x) : let H' := ((totalSites J).provers (liftSites y) c i).labelled x
    Same ((J.provers y c i).labelled x) H'.both H'.onlineProver (y.own i) :=
  patched_framed _ (right y i) (y.areWitnesses c i) _ _ x

theorem sites_service (keys) : J.service y keys = (totalSites J).service (liftSites y) keys :=
  congrArg (Service.drawn keys) <| funext fun c => congrArg₂ (fun (Z : ∀ i, Parts (J.iop i).interface.withRenewals Kept) (A : Fin J.count → Starts) =>
      Service.together (P := J.iop) (fun i => ofParts (Z i)) do
        let shared ← J.draw
        inOrder fun i => A i (withShared (J.member i).offline (J.member i).verifierDescription.format (shared ∘ J.commitmentOf i)))
    (funext fun i => ((site_same y c i).renewing (J.member i).bound).symm) (funext fun i => (site_same y c i).startWith.symm)

theorem sites_staggered (c) : Service.staggered (J.each y c) J.draw (J.start y c) =
    Service.staggered ((totalSites J).each (liftSites y) c) (totalSites J).draw ((totalSites J).start (liftSites y) c) :=
  congrArg₂ (fun (Z : ∀ i, Parts (J.iop i).interface.withRenewals Kept) (A : Fin J.count → Starts) =>
      Service.staggered (P := J.iop) (fun i => ofParts (Z i)) J.draw fun shared i =>
        A i (withShared (J.member i).offline (J.member i).verifierDescription.format (shared ∘ J.commitmentOf i)))
    (funext fun i => ((site_same y c i).renewing (J.member i).bound).symm) (funext fun i => (site_same y c i).startWith.symm)

theorem sites_serviceWith : J.serviceWith y = (totalSites J).serviceWith (liftSites y) :=
  funext fun x => congrArg (Service.drawn none) <| funext fun c =>
    congrArg₂ (fun (Z : ∀ i, Parts ((J.member i).verifierDescription.iopWith (x.own i)).interface.withRenewals Kept) (A : Fin J.count → Starts) =>
      Service.together (P := fun i => (J.member i).verifierDescription.iopWith (x.own i)) (fun i => ofParts (Z i)) do
        let shared ← J.draw
        inOrder fun i => A i (withShared (J.member i).offline (J.member i).verifierDescription.format (shared ∘ J.commitmentOf i)))
    (funext fun i => ((site_framed y c i _).renewing (J.member i).bound).symm) (funext fun i => (site_framed y c i _).startWith.symm)
end

end Proofs.Own
