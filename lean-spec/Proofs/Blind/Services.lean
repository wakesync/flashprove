-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Plans
import Proofs.Long.Partial
import Proofs.Under.Couples

open scoped Proofs.Conditions

/-! The page's services, with one simulator for all tables. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind.Services
open Statements Proofs.Prover Proofs.Late Proofs.Framing Proofs.Witnesses Proofs.Under Proofs.Blind.Sharp
open KL.Klv (linkBound)
open Proofs.Keys (hides_mono)
attribute [local irreducible] VerifiableInference.ZeroKnowledgeBy keyedBound

/-- Drawing among copies of one simulator changes nothing. -/
theorem undrawn {I : Interface} {A B : Type} {S : ServiceSimulator I A B} {n Z leak limits e}
    (h : ZeroKnowledgeBy (Keys.drawnSimulator fun _ : Fin (n + 1) => S) Z leak limits e) : ZeroKnowledgeBy S Z leak limits e := fun run => by
  simpa only [Keys.drawn_ideal, PMF.bind_const] using h run

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} (contents : Fin (files.last + 1) → KL.Klv.Scrolls)

/-- Take the simulator of any one staff with these plans. -/
theorem any_staff {α : Type 1} {U : α → Prop} (blank : ∃ a, U a) (sim : files.rooms.Staff → α) (usual : ∀ other, U (sim other)) :
    ∃ a, U a ∧ ∀ [files.Faithful] {first} {T : Tables files} {batches}, files.iop.Weights → files.rooms.Planned contents first → T.AllWitnesses contents batches →
      (∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) → (∀ secrets p, batches secrets ⟨0, p⟩ []) → files.iop.BatchLayout →
      ∃ other staff, a = sim other ∧ OfStaff contents T batches staff ∧ staff.plans = other.plans ∧ staff.somePlaces = other.somePlaces := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  by_cases h : ∃ other : files.rooms.Staff, other.plans = contents
  · obtain ⟨other, e⟩ := h
    refine ⟨_, usual other, @fun _ _ _ _ w planned witnesses admitted idle _ => ?_⟩
    obtain ⟨staff, of, -, -, places⟩ := staff_exists O V ⟨w⟩ planned witnesses admitted idle (fun _ => []) other.somePlaces
    exact ⟨other, staff, rfl, of, of.plans.trans e.symm, places⟩
  · refine blank.imp fun _ u => ⟨u, @fun _ _ _ _ w planned witnesses admitted idle p => ?_⟩
    obtain ⟨staff, of, -⟩ := staff_exists O V ⟨w⟩ planned witnesses admitted idle (fun _ => []) (files.placementEquiv p)
    exact (h ⟨staff, of.plans⟩).elim

/-- Take the simulator of any one provider or staff with these plans. -/
theorem any_plans {α : Type 1} {U : α → Prop} (blank : ∃ a, U a) (sim₁ : files.last = 0 → KL.Final.Provider (files.rooms.setup 0) → α)
    (sim : files.rooms.Staff → α) (usual₁ : ∀ one other, U (sim₁ one other)) (usual : ∀ other, U (sim other)) :
    ∃ a, U a ∧ ∀ [files.Faithful] (plans : ProverSetup files), files.iop.Weights → plans.description = contents →
      (∃ one other provider, a = sim₁ one other ∧ OfProvider plans.description plans.tables provider ∧
        provider.plans = other.plans ∧ provider.somePlaces = other.somePlaces) ∨
      ∃ other staff, a = sim other ∧ OfStaff plans.description plans.tables (fun _ p texts => files.iop.Admitted p (requestsOf texts)) staff ∧
        staff.plans = other.plans ∧ staff.somePlaces = other.somePlaces := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  by_cases planned : files.rooms.Planned contents fun _ => false
  · obtain ⟨a, u, k⟩ := any_staff contents blank sim usual
    refine ⟨a, u, ?_⟩
    rintro _ plans w rfl
    exact .inr (k w planned plans.allWitnesses (fun _ _ _ => id) (fun _ _ => files.admitted_nil _) (plans.alone default))
  by_cases h : ∃ (_ : files.last = 0) (other : KL.Final.Provider (files.rooms.setup 0)), other.plans = contents 0
  · obtain ⟨one, other, e⟩ := h
    refine ⟨_, usual₁ one other, ?_⟩
    rintro _ plans w rfl
    obtain ⟨provider, of, -⟩ := provider_exists O V ⟨w⟩ plans one (plans.accepted.resolve_right planned).2
    exact .inl ⟨one, other, { provider with somePlaces := other.somePlaces, takesAnyOne := other.takesAnyOne }, rfl,
      ⟨of.one, of.plans, of.once, of.batch, of.settled⟩, of.plans.trans e.symm, rfl⟩
  · refine blank.imp fun _ u => ⟨u, ?_⟩
    rintro _ plans w rfl
    obtain ⟨one, ok⟩ := plans.accepted.resolve_right planned
    obtain ⟨provider, of, -⟩ := provider_exists O V ⟨w⟩ plans one ok
    exact (h ⟨one, provider, of.plans⟩).elim

variable (files) in
abbrev ownStep := oneStep (files.rooms.setup 0) (files.rooms.own.at 0)
variable (files) in
abbrev ownSteps := roomsStep files.rooms files.rooms.own

theorem own_law (h) : (ownSteps files).ruled.run h = PMF.pure (roomsMade files.rooms files.rooms.own h) := plain_law ..

theorem own_staff [files.Faithful] {contents} {T : Tables files} {batches} {staff : files.rooms.Staff} (of : OfStaff contents T batches staff)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) (alone classes secrets h) :
    let E := ownSteps files; let y : E.Y := roomsMade files.rooms files.rooms.own h
    Keyed.RealizesLinksAt (T := staff.tagged.best.dressedTypes) (T.provers contents alone classes) secrets (batches secrets) (src secrets) (roomsAt E y files.placementEquiv h)
      (roomsSide staff (E.bytes y)).toStrategies (roomsSide staff (E.bytes y)).sample (roomsLater staff (E.bytes y)) h :=
  kernel% (own_staff_realizes files.full_outputsAgree files.full_verdictsAgree of admitted alone classes secrets h)

theorem service : ∃ S : ServiceSimulator files.iop.interface _ _, Bits.UsualBits S ∧ ∀ (plans : ProverSetup files) secrets, plans.description = contents → ∀ classes n bitChecks, ∀ k ≤ plans.provers.onlineRunsPerCopy,
    let H := plans.tables.provers plans.description plans.alone classes
    ZeroKnowledgeBy S (H.service secrets) (H.leakWithBits secrets) ⟨files.iop.Admitted, k, n, bitChecks⟩ (keyedBound 0 k (n + k) (most files)) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨S, u, each⟩ := any_plans contents (U := fun S : ServiceSimulator files.iop.interface _ _ => Bits.UsualBits S) (Bits.blank_opens (I := files.iop.interface) ProofStrings.empty ({}, []) ProofStrings.empty _ _ _)
    (fun one other => plainSimulator (P := files.iop) (onlyPlaces one) (oneSimulator (ownStep files) other))
    (fun other => plainSimulator (P := files.iop) files.placementEquiv (roomsSimulator (ownSteps files) other))
    (fun one other => plain_opens _ (provider_good (files.roomsFormed 0).1 other _)) fun other => plain_opens _ (staff_good files.roomsFormed other _)
  refine ⟨S, u, fun plans secrets e classes n bitChecks k few => ?_⟩
  have := plans.faithful
  intro H
  obtain ⟨one, other, provider, rfl, of, same, places⟩ | ⟨other, staff, rfl, of, same, places⟩ := each plans secrets.1 e
  · rw [show most files = KL.Klv.tier (files.rooms.setup 0).schedules.pair from most_of_one one]
    have few : k ≤ provider.plans.serves (files.contents 0).schedules.pair := by rw [of.plans]; exact few.trans_eq (Counts.serves_eq ..)
    have suits := provider_suits (H := H) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O provider one (μ := onlyPlaces one) (fun _ => rfl) scored_good
    exact hides_plain (relation := (files.rooms.setup 0).kernel.relation (src secrets).1) (reports := (files.rooms.setup 0).kernel.reports provider.tables (src secrets)) (admits' := provider.tables.admits)
      (fun p l a => (suits p l a).relation) (provider_verdicts V provider one fun _ => rfl) (widest _) (provider_admits provider one fun _ => rfl)
      (plain_law _ _ _ _) (s := oneService provider (ownStep files) (src secrets)) (fun h => one_couples (own_provider_realizes O V of plans.alone classes secrets h).1 suits)
      (provider_after (files.roomsFormed 0).1 other provider same places (one_short (files.roomsFormedOnce.2 0).1 _) few (n + k) bitChecks (src secrets))
  · have few : k ≤ staff.serves := by rw [KL.Final.Rooms.Staff.serves, of.plans]; exact few.trans_eq (Counts.serves_eq ..)
    have suits := staff_suits (H := H) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O staff (fun _ _ => id) scored_good
    exact hides_plain (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets)) (admits' := staff.troupe.Fits (src secrets))
      (fun p l a => (suits p l a).relation) (fun p l a => verdicts_at V a (Verdicts.fillerFits_of_rooms staff.accepted)) (widest _)
      (staff_fits of _ secrets fun _ _ => admitted_nonceless) own_law (s := roomsService staff (ownSteps files) (src secrets))
      (fun h => rooms_couples (own_staff of (fun _ _ _ => id) plans.alone classes secrets h) suits)
      (kernel% (staff_after files.roomsFormed other staff same places most_bounds (rooms_short files.roomsFormedOnce files.rooms.own) few (n + k) bitChecks (src secrets)))

abbrev staffLinks (budget : ChosenProofBound) (other : files.rooms.Staff) := linkSimulator (P := files.iop) files.placementEquiv (roomsLinkSimulator (ownSteps files) other (srcBudget budget))

variable {contents} in
theorem staff_renewing [files.Faithful] {T : Tables files} {batches} {other staff : files.rooms.Staff} (of : OfStaff contents T batches staff)
    (same : staff.plans = other.plans) (places : staff.somePlaces = other.somePlaces)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) {budget : ChosenProofBound} {limit}
    (renews : AllowsLinks (files.contents 0).schedules (contents 0) budget.links budget.batches limit) (alone classes) (secrets : files.iop.Secrets)
    {admits : files.iop.BatchLayout → List ClientRequest → Prop}
    (good : ∀ p l, admits p l → batches secrets p ((T.provers contents alone classes).scored secrets.1 l)) (n bitChecks k) :
    let H := T.provers contents alone classes
    ZeroKnowledgeBy (staffLinks budget other) (H.renewingService budget secrets) (H.renewingLeak secrets)
      ⟨fun move requests => move.elim (requests = []) (admits · requests), k, n, bitChecks⟩ (keyedBound (srcBudget budget).links k (n + k) (most files)) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  have weakly p l (a : admits p l) := admitted_of_scored (admitted _ _ _ (good p l a))
  have ⟨_, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.files 0).schedules (staff.plans 0) budget.links budget.batches limit).1 (by rw [of.plans]; exact renews)
  have suits := staff_suits O staff weakly good
  exact hides_links (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets)) (admits' := staff.troupe.Fits (src secrets))
      (fun p l a => (suits p l a).relation) (fun p l a => verdicts_at V (weakly p l a) (Verdicts.fillerFits_of_rooms staff.accepted)) (widest _)
    (fun p l a => staff_fits_scored of _ secrets p l (good p l a)) own_law (s := roomsTurns staff (ownSteps files) (src secrets) (srcBudget budget))
    (fun h => rooms_couples_links (own_staff of admitted alone classes secrets h) (masked _ _ _ _ _) suits)
    (kernel% (staff_links_after files.roomsFormed other staff same places most_bounds (rooms_short files.roomsFormedOnce files.rooms.own) (budget := srcBudget budget) room few k (n + k) bitChecks (src secrets)))

theorem renewing (budget : ChosenProofBound) : ∃ S : ServiceSimulator files.iop.interface.withRenewals _ _, Bits.UsualBits S ∧ ∀ (plans : ProverSetup files) secrets, plans.description = contents → ∀ {limit},
    AllowsLinks (files.contents 0).schedules (plans.description 0) budget.links budget.batches limit → ∀ classes n bitChecks k,
    let H := plans.tables.provers plans.description plans.alone classes
    ZeroKnowledgeBy S (H.renewingService budget secrets) (H.renewingLeak secrets)
      ⟨fun move requests => move.elim (requests = []) (files.iop.Admitted · requests), k, n, bitChecks⟩
      (keyedBound (srcBudget budget).links k (n + k) (most files)) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨S, u, each⟩ := any_plans contents (U := fun S : ServiceSimulator files.iop.interface.withRenewals _ _ => Bits.UsualBits S) (Bits.blank_opens (I := files.iop.interface.withRenewals) ProofStrings.empty none none _ _ _)
    (fun one other => linkSimulator (P := files.iop) (onlyPlaces one) (oneLinkSimulator (ownStep files) other (srcBudget budget))) (staffLinks budget)
    (fun one other => link_opens _ (provider_links_good (files.roomsFormed 0).1 other _ _)) fun other => link_opens _ (staff_links_good files.roomsFormed other _ _)
  refine ⟨S, u, fun plans secrets e limit renews classes n bitChecks k => ?_⟩
  have := plans.faithful
  obtain ⟨one, other, provider, rfl, of, same, places⟩ | ⟨other, staff, rfl, of, same, places⟩ := each plans secrets.1 e
  swap; · exact staff_renewing of same places (fun _ _ _ => id) renews plans.alone classes secrets scored_good n bitChecks k
  intro H
  rw [show most files = KL.Klv.tier (files.rooms.setup 0).schedules.pair from most_of_one one]
  have ⟨links, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.setup 0).schedules provider.plans budget.links budget.batches limit).1 (by rw [of.plans]; exact renews)
  have suits := provider_suits (H := H) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O provider one (μ := onlyPlaces one) (fun _ => rfl) scored_good
  exact hides_links (relation := (files.rooms.setup 0).kernel.relation (src secrets).1) (reports := (files.rooms.setup 0).kernel.reports provider.tables (src secrets)) (admits' := provider.tables.admits)
      (fun p l a => (suits p l a).relation) (provider_verdicts V provider one fun _ => rfl) (widest _) (provider_admits provider one fun _ => rfl)
    (plain_law _ _ _ _) (s := oneTurns provider (ownStep files) (src secrets) (srcBudget budget))
    (fun h => one_couples_links (masked _ _ _ _ _) ((own_provider_realizes O V of plans.alone classes secrets h).2 renews.1) suits)
    (provider_links_after (files.roomsFormed 0).1 other provider same places (one_short (files.roomsFormedOnce.2 0).1 _) links room few k (n + k) bitChecks (src secrets))

theorem fitting (budget : ChosenProofBound) : ∃ S : ServiceSimulator files.iop.interface.withRenewals _ _, Bits.UsualBits S ∧ ∀ (plans : PartialProverDescription files) (T : Tables files) alone secrets, plans.contents = contents →
    AllowsLinks (files.contents 0).schedules (plans.contents 0) budget.links budget.batches → T.AllWitnesses plans.contents plans.Fits → ∀ classes k,
    let H := T.provers plans.contents alone classes
    ZeroKnowledgeBy S (H.renewingService budget secrets) (H.renewingLeak secrets)
      { H.renewingLimits k with admits := fun mode l => mode.elim (l = []) (plans.Fits secrets · (H.scored secrets.1 l)) }
      (keyedBound budget.links k (2 ^ 64 + k) (most files)) := by
  obtain ⟨S, u, each⟩ := any_staff contents (U := fun S : ServiceSimulator files.iop.interface.withRenewals _ _ => Bits.UsualBits S) (Bits.blank_opens (I := files.iop.interface.withRenewals) ProofStrings.empty none none _ _ _)
    (staffLinks budget) fun other => link_opens _ (staff_links_good files.roomsFormed other _ _)
  refine ⟨S, u, ?_⟩
  rintro plans T alone secrets rfl renews witnesses classes k
  have := plans.faithful
  obtain ⟨other, staff, rfl, of, same, places⟩ := each secrets.1 plans.accepted witnesses plans.admitted (Long.fits_nil plans) (alone default)
  exact staff_renewing of same places plans.admitted renews alone classes secrets (fun _ _ => id) (2 ^ 64) (2 ^ 64) k

variable (first : RandomizedAlgorithm DomainSeparators)
variable (files) in
abbrev framedStep := oneAfter (files.rooms.setup 0) first (setSeal files) noFraming
variable (files) in
abbrev framedSteps := roomsAfter files.rooms first (roomSeal files) noFraming

theorem framed : ∃ S : ServiceSimulator (files.iop.interface.also DomainSeparators) _ _, Bits.UsualBits S ∧ ∀ (plans : ProverSetup files) secrets, plans.description = contents → ∀ classes,
    let H := plans.tables.provers plans.description plans.alone classes
    first.QueryBound (2 ^ 32) → ZeroKnowledgeBy S (Service.after (I := files.iop.interface) first none fun f => (H.labelled f).service secrets)
      (H.leakWithBits secrets) plans.provers.limits (errorOf files 0 (2 ^ 15)) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨S, u, each⟩ := any_plans contents (U := fun S : ServiceSimulator (files.iop.interface.also DomainSeparators) _ _ => Bits.UsualBits S)
    (Bits.blank_opens (I := files.iop.interface.also DomainSeparators) (ProofStrings.empty, noFraming) ({}, []) ProofStrings.empty _ _ _)
    (fun one other => plainAfter (P := files.iop) (onlyPlaces one) Prod.fst (oneSimulator (framedStep files first) other))
    (fun other => plainAfter (P := files.iop) files.placementEquiv Prod.fst (roomsSimulator (framedSteps files first) other))
    (fun one other => plainAfter_opens _ _ (provider_good (files.roomsFormed 0).1 other _))
    fun other => plainAfter_opens _ _ (staff_good files.roomsFormed other _)
  refine ⟨S, u, fun plans secrets e classes => ?_⟩
  have := plans.faithful
  intro H short
  have small : keyedBound 0 (finalReplyCount plans.provers) (2 ^ 64 + finalReplyCount plans.provers + 2 ^ 32) (most files) ≤ errorOf files 0 (2 ^ 15) := by
    simp only [errorOf, keyedBound, linkBound]; grw [show finalReplyCount plans.provers ≤ 2 ^ 15 from min_le_right ..]
  suffices all : ∀ m, first.QueryBound m → ∀ n bitChecks, ∀ k ≤ plans.provers.onlineRunsPerCopy,
      ZeroKnowledgeBy S (Service.after (I := files.iop.interface) first none fun f => (H.labelled f).service secrets) (H.leakWithBits secrets)
        ⟨files.iop.Admitted, k, n, bitChecks⟩ (keyedBound 0 k (n + k + m) (most files)) from
    hides_mono (all _ short (2 ^ 64) (2 ^ 64) (finalReplyCount plans.provers) (min_le_left ..)) small
  intro m short n bitChecks k few
  obtain ⟨one, other, provider, rfl, of, same, places⟩ | ⟨other, staff, rfl, of, same, places⟩ := each plans secrets.1 e
  · rw [show most files = KL.Klv.tier (files.rooms.setup 0).schedules.pair from most_of_one one]
    have few : k ≤ provider.plans.serves (files.contents 0).schedules.pair := by rw [of.plans]; exact few.trans_eq (Counts.serves_eq ..)
    have suits := provider_suits (H := H) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O provider one
      (μ := onlyPlaces one) (fun _ => rfl) scored_good
    exact plain_after (relation := (files.rooms.setup 0).kernel.relation (src secrets).1) (reports := (files.rooms.setup 0).kernel.reports provider.tables (src secrets))
      (admits' := provider.tables.admits) (fun p l a => (suits p l a).relation) (provider_admits provider one fun _ => rfl)
      (provider_verdicts V provider one fun _ => rfl) (widest _)
      (fun _ _ => rfl) (after_law _ _ _ first _ _) (s := oneService provider (framedStep files first) (src secrets))
      (fun h f => kernel% (one_couples (P := files.iopWith f) (E := framedStep files first) (y := (f, _)) (limits := ⟨files.iop.Admitted, k, n, bitChecks⟩)
        (provider_realizes O V of f plans.alone classes secrets h).1 fun p l a => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩))
      (provider_after (files.roomsFormed 0).1 other provider same places (oneAfter_short (files.roomsFormedOnce.2 0).1 short _ _) few (n + k) bitChecks (src secrets))
  · have few : k ≤ staff.serves := by rw [KL.Final.Rooms.Staff.serves, of.plans]; exact few.trans_eq (Counts.serves_eq ..)
    have suits := staff_suits (H := H) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O staff (fun _ _ => id) scored_good
    exact plain_after (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets)) (fun p l a => (suits p l a).relation)
      (staff_fits of _ secrets fun _ _ => admitted_nonceless) (fun p l a => verdicts_at V a (Verdicts.fillerFits_of_rooms staff.accepted)) (widest _)
      (fun _ _ => rfl) (after_law _ _ _ first _ _) (s := roomsService staff (framedSteps files first) (src secrets))
      (fun h f => kernel% (rooms_couples (P := files.iopWith f) (E := framedSteps files first) (y := (f, _)) (limits := ⟨files.iop.Admitted, k, n, bitChecks⟩)
        (staff_realizes O V of (fun _ _ _ => id) f plans.alone classes secrets h) fun p l a => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩))
      (staff_after files.roomsFormed other staff same places most_bounds (roomsAfter_short files.roomsFormedOnce short _ _) few (n + k) bitChecks (src secrets))

theorem framed_renewing (budget : ChosenProofBound) : ∃ S : ServiceSimulator (files.iop.interface.withRenewals.also DomainSeparators) _ _, Bits.UsualBits S ∧ ∀ (plans : ProverSetup files) secrets, plans.description = contents →
    plans.Renews budget.links budget.batches → ∀ classes turns, let H := plans.tables.provers plans.description plans.alone classes
    first.QueryBound (2 ^ 32) → ZeroKnowledgeBy S
      (Service.after (I := files.iop.interface.withRenewals) first none fun f => (H.labelled f).renewingService budget secrets)
      (H.renewingLeak secrets) (plans.provers.renewingLimits turns) (errorOf files budget.links turns) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨S, u, each⟩ := any_plans contents (U := fun S : ServiceSimulator (files.iop.interface.withRenewals.also DomainSeparators) _ _ => Bits.UsualBits S)
    (Bits.blank_opens (I := files.iop.interface.withRenewals.also DomainSeparators) (ProofStrings.empty, noFraming) none none _ _ _)
    (fun one other => linkAfter (P := files.iop) (onlyPlaces one) Prod.fst (oneLinkSimulator (framedStep files first) other (srcBudget budget)))
    (fun other => linkAfter (P := files.iop) files.placementEquiv Prod.fst (roomsLinkSimulator (framedSteps files first) other (srcBudget budget)))
    (fun one other => linkAfter_opens _ _ (provider_links_good (files.roomsFormed 0).1 other _ _))
    fun other => linkAfter_opens _ _ (staff_links_good files.roomsFormed other _ _)
  refine ⟨S, u, fun plans secrets e renews classes turns => ?_⟩
  have := plans.faithful
  intro H short
  suffices all : ∀ m, first.QueryBound m → ∀ n bitChecks k,
      ZeroKnowledgeBy S (Service.after (I := files.iop.interface.withRenewals) first none fun f => (H.labelled f).renewingService budget secrets) (H.renewingLeak secrets)
        ⟨fun move requests => Option.elim move (requests = []) (files.iop.Admitted · requests), k, n, bitChecks⟩
        (keyedBound (srcBudget budget).links k (n + k + m) (most files)) from
    hides_mono (all _ short _ _ _) (errorOf.eq_1 files budget.links turns).ge
  intro m short n bitChecks k
  obtain ⟨one, other, provider, rfl, of, same, places⟩ | ⟨other, staff, rfl, of, same, places⟩ := each plans secrets.1 e
  · rw [show most files = KL.Klv.tier (files.rooms.setup 0).schedules.pair from most_of_one one]
    have ⟨links, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.setup 0).schedules provider.plans budget.links budget.batches (2 ^ 15)).1 (by rw [of.plans]; exact renews)
    have suits := provider_suits (H := H) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O provider one
      (μ := onlyPlaces one) (fun _ => rfl) scored_good
    exact links_after (relation := (files.rooms.setup 0).kernel.relation (src secrets).1) (reports := (files.rooms.setup 0).kernel.reports provider.tables (src secrets))
      (admits' := provider.tables.admits) (fun p l a => (suits p l a).relation) (provider_admits provider one fun _ => rfl)
      (provider_verdicts V provider one fun _ => rfl) (widest _)
      (fun _ _ => rfl) (after_law _ _ _ first _ _) (s := oneTurns provider (framedStep files first) (src secrets) (srcBudget budget))
      (fun h f => kernel% (one_couples_links (P := files.iopWith f) (E := framedStep files first) (y := (f, _)) (budget := budget)
        (limits := ⟨fun move requests => Option.elim move (requests = []) (files.iop.Admitted · requests), k, n, bitChecks⟩) (masked plans.tables plans.description plans.alone classes secrets)
        ((provider_realizes O V of f plans.alone classes secrets h).2 renews.1) fun p l a => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩))
      (provider_links_after (files.roomsFormed 0).1 other provider same places (oneAfter_short (files.roomsFormedOnce.2 0).1 short _ _) links room few k (n + k) bitChecks (src secrets))
  · have ⟨_, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.files 0).schedules (staff.plans 0) budget.links budget.batches (2 ^ 15)).1 (by rw [of.plans]; exact renews)
    have suits := staff_suits (H := H) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O staff (fun _ _ => id) scored_good
    exact links_after (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets)) (fun p l a => (suits p l a).relation)
      (staff_fits of _ secrets fun _ _ => admitted_nonceless) (fun p l a => verdicts_at V a (Verdicts.fillerFits_of_rooms staff.accepted)) (widest _)
      (fun _ _ => rfl) (after_law _ _ _ first _ _) (s := roomsTurns staff (framedSteps files first) (src secrets) (srcBudget budget))
      (fun h f => kernel% (rooms_couples_links (P := files.iopWith f) (E := framedSteps files first) (y := (f, _)) (budget := budget)
        (limits := ⟨fun move requests => Option.elim move (requests = []) (files.iop.Admitted · requests), k, n, bitChecks⟩)
        (staff_realizes O V of (fun _ _ _ => id) f plans.alone classes secrets h) (masked plans.tables plans.description plans.alone classes secrets) fun p l a => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩))
      (staff_links_after files.roomsFormed other staff same places most_bounds (roomsAfter_short files.roomsFormedOnce short _ _) room few k (n + k) bitChecks (src secrets))

end Proofs.Blind.Services
