-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HandFiles
import Proofs.Core.SharedNear
import Proofs.Extra.LiftStand

open scoped Proofs.Conditions

/-! The simulators of one description and of sites make packages late. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
section
open Statements Proofs.Prover Proofs.Witnesses Proofs.Blind Proofs.Framing Proofs.Under Proofs.Blind.Sharp Proofs.Blind.Services Proofs.Joint Proofs.Sites Proofs.Core.At
open FlashProve.Compiler (Protocol Honest LinkStrategies openingAt bitsInTurn)
open FlashProve.Compiler.Joint (ownFace)
open VerifiableInference (ServiceTypes leakWithLinks)
open VerifiableInference.Given (nodeAt)
open KL.Paths (Sealing Indexing)

theorem above_shows {Mode' B V M B' : Type} {first : VerifiableInference.DeterministicOracleAlgorithm V} {Y : Adds Mode' (B × V) M B'} {a : ℕ} (fine : Fine Y a) {G : V → Sets (ownFace Mode' B ℕ)}
    {join : Mode' → List Bool → _} (g : ∀ v, Shower (I := ownFace Mode' B ℕ) () openingAt bitsInTurn (2 ^ 24) (G v) join) {join'} (same : ∀ k m, join (Y.mode k m) = join' m) :
    Nonempty (Shower (I := keyedFace M B') () openingAt bitsInTurn (2 ^ 24) (above first Y G) join') :=
  (Shower.after (first := first.asExperimentStep) g).elim fun g => Shower.recast (I := ownFace Mode' (B × V) ℕ) (R := Y) g
    ⟨fun _ _ _ => ⟨fewer (fine.blind ..), always (fun _ _ => rfl) _⟩, by rw [fine.plain.part]; exact fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl⟩ fine.blind same

def Good.late {T : ServiceTypes} {G V Z M Y V' : Type} {W' G' : Y → Type} {Tape : T.Mode → Type} {protocol : Y → T.Mode → Protocol T.Weights G V} {honest : ∀ y, Honest (protocol y) Z Tape ℕ}
    {later : ∀ y, LinkStrategies (protocol y) Z Tape} {modes : ∀ y, FlashProve.Compiler.Modes (M × KL.Tag) (W' y) (G' y) V'} {X : ∀ y, Sealing (modes y)} {N : Y → Indexing M KL.Tag} {named : T.Mode ≃ M × KL.Tag}
    {more : Y → Keyed.More} {first : VerifiableInference.DeterministicOracleAlgorithm Y} {budget : ChosenProofBound} {P : HolographicProtocol} (μ : P.BatchLayout → M)
    (good : Good honest later X N named more first budget) : LateStand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize) :=
  ⟨good.stand μ, fun (m : Option M) c => m.map fun _ => (c, List.range c.length), fun m _ => by cases m <;> rfl,
    (above_shows good.fine (join := fun (m : Option T.Mode) c => m.map fun _ => (c, List.range c.length)) (fun y => .node (nodeAt honest later (srcBudget budget) y) (good.salted y).slots (KL.Final.Afterwards.both _ (good.salted y).seats)) fun _ m => by cases m <;> rfl).some⟩

variable {files : ParsedVerifierDescription} (f : DomainSeparators) (budget : ChosenProofBound)

attribute [local irreducible] Stand.Backs setBound KL.Klv.linkBound in
set_option maxHeartbeats 1000000 in
theorem late_service (contents) : let P := files.iopWith f; ∃ D : Option (LateStand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize)), ∀ (plans : ProverSetup files) secrets, plans.description = contents →
    plans.Renews budget.links budget.batches → ∀ q m k, ∀ Q : Trace, Q.length ≤ m → let H := plans.provers.labelled f
      ∃ d ∈ D, d.toStand.Backs (H.renewingService budget secrets) (fun _ => H.score secrets.1) (fun move l => move.elim (l = []) (P.Admitted · l)) (H.renewingLeak secrets) (Q.lookup ·) k q
        (setBound budget.links (q + m) k + (1 : ℕ) * stuckAt (Q.lookup ·)) := by
  intro P
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨D, -, each⟩ := Services.any_plans contents (U := fun _ => True) ⟨none, trivial⟩ (fun one other => some ((one_good f budget other).late (P := P) (onlyPlaces one)))
    (fun other => some ((staff_good f budget other).late (P := P) files.placementEquiv)) (fun _ _ => trivial) fun _ => trivial
  refine ⟨D, fun plans secrets e renews q m k Q short => ?_⟩
  intro H
  have := plans.faithful
  have big : most files ≤ 2 ^ 51 := by unfold most; split <;> norm_num
  obtain ⟨one, other, provider, rfl, of, same, places⟩ | ⟨other, staff, rfl, of, same, places⟩ := each plans secrets.1 e
  · rw [show most files = KL.Klv.tier (files.rooms.setup 0).schedules.pair from most_of_one one] at big
    have ⟨links, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.setup 0).schedules provider.plans budget.links budget.batches (2 ^ 15)).1 (by rw [of.plans]; exact renews)
    let s := files.rooms.setup 0; let E := oneStep s (setSeal files f)
    have suits := provider_suits (H := plans.provers) (secrets := secrets) (μ := onlyPlaces one) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O provider one (fun _ => rfl) scored_good
    refine ⟨_, rfl, (one_good f budget other).backs (P := P) (onlyPlaces one) (relation := s.kernel.relation (src secrets).1) (reports := s.kernel.reports provider.tables (src secrets))
      (leak := fun b => s.kernel.tells provider.tables (src secrets) ⟨b.mode.1, b.members⟩) (fits := provider.tables.admits) (fun _ _ _ => id) (fun _ _ _ => rfl) big short
      (fun y => (provider_links (files.roomsFormed 0).1 other provider same places (budget := srcBudget budget) links room few k _ _ (src secrets)).2 _) fun h => ?_⟩
    exact byKernel% (keyed_starts (T := oneTypes provider) (namedProvers provider <| E.bytes ·) (namedRenewals provider <| E.bytes ·) (s.sealingUnder <| E.bytes ·) (s.indexingUnder <| E.bytes ·) (.refl _) E.more budget
      (P := P) (onlyPlaces one) (H := H) (secrets := secrets) (admits := P.Admitted) (relation := s.kernel.relation (src secrets).1) (reports := s.kernel.reports provider.tables (src secrets))
      (x := src secrets) (Fits := fun p texts => files.iop.Admitted p (requestsOf texts)) (y := oneMade s (setSeal files f) h) (fits := provider.tables.admits) (fun _ _ _ => rfl) (masked _ _ plans.alone plans.scoresToTry secrets) (widest (files := files) secrets.1)
      (fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩) (fun p l a => ⟨(suits p l a).relation, provider_verdicts (H := plans.provers) V provider one (fun _ => rfl) p l a⟩)
      (provider_admits (H := plans.provers) provider one fun _ => rfl) ((provider_realizes O V of f plans.alone plans.scoresToTry secrets h).2 renews.1))
  · have ⟨_, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.files 0).schedules (staff.plans 0) budget.links budget.batches (2 ^ 15)).1 (by rw [of.plans]; exact renews)
    let E := roomsStep files.rooms (roomSeal files f)
    have suits := staff_suits (H := plans.provers) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O staff (fun _ _ => id) scored_good
    refine ⟨_, rfl, (staff_good f budget other).backs (P := P) files.placementEquiv (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets))
      (leak := staff.tagged.best.tells (src secrets)) (fits' := staff.tagged.Fits (src secrets)) (fits := staff.troupe.Fits (src secrets)) (most := most files)
      (s := fun y => KL.Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank (srcBudget budget) (files.rooms.namesTagged (E.bytes y)) (src secrets))
      (fun _ _ _ y => (KL.Final.Keyed.Proof.fits files.roomsFormed staff ..).2 y) (fun m _ l => KL.Troupe.tells_tagged (C := staff.troupe) _ m.1 m.2 _ l) big short
      (fun y => byKernel% ((staff_links files.roomsFormed other staff same places most_bounds (budget := srcBudget budget) room few k (q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) k (src secrets)).2 (files.rooms.namesTagged (E.bytes y)))) fun h => ?_⟩
    exact byKernel% (keyed_starts (T := staff.tagged.best.dressedTypes) (roomsSides staff E) (roomsLaters staff E) (files.rooms.sealingUnder <| E.bytes ·) (files.rooms.indexingUnder <| E.bytes ·) files.rooms.named E.more budget
      (P := P) files.placementEquiv (H := H) (secrets := secrets) (admits := P.Admitted) (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets))
      (y := roomsMade files.rooms (roomSeal files f) h) (fits := staff.troupe.Fits (src secrets)) (fun _ _ _ => rfl) (masked _ _ plans.alone plans.scoresToTry secrets) (widest (files := files) secrets.1)
      (fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩) (fun p l a => ⟨(suits p l a).relation, verdicts_at (H := plans.provers) V a (Verdicts.fillerFits_of_rooms staff.accepted)⟩)
      (staff_fits of plans.provers secrets fun _ _ => admitted_nonceless) (staff_realizes O V of (fun _ _ _ => id) f plans.alone plans.scoresToTry secrets h))

end

open Statements Proofs.Prover Proofs.Sites Proofs.Framing Proofs.Joint Proofs.BlindSites Proofs.Core.At HashCore.F128
open FlashProve.Compiler (openingAt bitsInTurn)

def fleetShows (F : KL.Fleet p128) (blank) (few : ∀ i r, ((F.C i).room r).slots ≤ 2 ^ 24) :
    Shower () openingAt bitsInTurn (2 ^ 24) (F.sites blank).program fun move c => move.2.map fun _ => (c, List.range c.length) :=
  .sites _ (fun e => by
    simp only [KL.Fleet.sites]
    generalize F.split e = u
    obtain ⟨kit, number⟩ := u
    cases (number.1 != 0) <;> exact fun m => few kit m.1) fun e => by
    simp only [KL.Fleet.sites]; generalize ((F.split e).2.1 != 0) = link
    cases link <;> exact fun r m => KL.Final.Afterwards.seated _ (by exact fun _ => trivial) ((few _ m.1).trans (show 2 ^ 24 ≤ 2 ^ 26 by norm_num)) _ r

def lateSites {K : PublicCoServices} (places : ∀ i, (K.verifierDescription i).rooms.Places) {r₀ : Rest K} (blank : r₀.sites.Secrets) (v : Frames r₀.sites) (fit : r₀.sites.Fit) :
    LateStand (jointInterface r₀.sites.iop).Mode (jointInterface r₀.sites.iop).Published (turnsAt r₀.sites).slots := let s := crew places blank 0
  ⟨stand places blank v fit, fun (m : Modes r₀.sites) c => m.2.map fun _ => (c, List.range c.length), fun ⟨_, m⟩ _ => by cases m <;> rfl,
    (above_shows (added_fine s v fit) (join := fun m c => m.2.map fun _ => (c, List.range c.length)) (fun made => fleetShows (fleetAt s v made) (ownOf blank)
      fun i r => (((KL.Final.Rooms.Proof.steady (s i).staff).1.1.1 [] (s i).staff.blank).small.2 r).1.1.2) fun _ ⟨_, m⟩ => by cases m <;> rfl).some⟩

theorem lateSites_stand {K : PublicCoServices} (places : ∀ i, (K.verifierDescription i).rooms.Places) {r₀ : Rest K} (blank : r₀.sites.Secrets) (v fit) : (lateSites places blank v fit).toStand = stand places blank v fit := rfl

end Proofs.Core.Shared
