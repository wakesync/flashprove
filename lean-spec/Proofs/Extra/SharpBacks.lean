-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HandFiles

open scoped Proofs.Conditions

/-! As Proofs/Core/HandFiles, with the number of queries for a batch kept in the error. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Witnesses Proofs.Blind Proofs.Framing Proofs.Under Proofs.Blind.Sharp Proofs.Blind.Services Proofs.Joint Proofs.Sites Proofs.Core.At
open FlashProve.Compiler (Protocol Honest LinkStrategies Modes openingAt bitsInTurn)
open FlashProve.Compiler.Joint (ownFace)
open VerifiableInference (ServiceTypes leakWithLinks)
open VerifiableInference.Given (nodeAt)
open KL.Paths (Sealing Indexing)

def setAt (most links q k : ℕ) : ℝ≥0∞ := let all := q + k * (5 * 2 ^ 47 + 4) + 9 * 2 ^ 50
  KL.Klv.linkBound links k all most + (4 * 2 ^ 24 * k * all : ℕ) * (1 / 2 ^ 256)

section
variable {T : ServiceTypes} {G V Z M Y V' : Type} {W' G' : Y → Type} {Tape : T.Mode → Type} {protocol : Y → T.Mode → Protocol T.Weights G V} (honest : ∀ y, Honest (protocol y) Z Tape ℕ)
  (later : ∀ y, LinkStrategies (protocol y) Z Tape) {modes : ∀ y, Modes (M × KL.Tag) (W' y) (G' y) V'} (X : ∀ y, Sealing (modes y)) (N : Y → Indexing M KL.Tag) (named : T.Mode ≃ M × KL.Tag)
  (more : Y → Keyed.More) (first : VerifiableInference.DeterministicOracleAlgorithm Y) (budget : ChosenProofBound) {P : HolographicProtocol} (μ : P.BatchLayout → M)

variable {H : HonestProvers P} {secrets : P.Secrets} {admits : P.BatchLayout → List ClientRequest → Prop} {relation : M → List Token → List Token → Prop} {reports : M → List VerifiableInference.ClientRequest → List ℕ}

variable {honest later X N named more first budget} (good : Good honest later X N named more first budget)
include good
attribute [local irreducible] KL.Klv.linkBound VerifiableInference.ZeroKnowledgeAtValuesBy VerifiableInference.Given.Close in
theorem Good.backsAt {S : Service (turnFace _ _)} {score takes leak₀} {s : Y → _} {leak : VerifiableInference.Batch T.Mode → _} {fits'} {fits : M → List VerifiableInference.ClientRequest → Prop} {links k q m most}
    (keeps : ∀ m tag l, fits m l → fits' (named.symm (m, tag)) l) (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = tellsOf relation reports ⟨m, l⟩) {l : Trace} (brief : l.length ≤ m)
    (z : ∀ y, Both (fun T => ((honest y).linkingSimulator (later y) T).within (srcBudget budget)) (s y) (leakWithLinks leak) (.withLinks ⟨fits', k, q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49), k⟩) (KL.Klv.linkBound links k · most))
    (real : ∀ h, let y := first.evaluate (ruledHash h); Starts (turnsBy μ) score S (s y) takes h (addsBy X N more named y) readOne ∧
      ∀ b : Batch (Option P.BatchLayout), takes b.mode (b.members.map (·.1)) → Tells (turnsBy μ) score (fun m l => m.elim (l = []) (fits · l)) (toldOf relation reports) leak₀ b) :
    (good.stand μ).Backs S score takes leak₀ (l.lookup ·) k q (setAt most links (q + m) k + (1 : ℕ) * stuckAt (l.lookup ·)) := by
  let told (b : VerifiableInference.Batch (Option T.Mode)) := toldOf relation reports ⟨(addsAll X N named more).back b.mode, b.members⟩
  have e : leakWithLinks leak = fun b => PMF.pure (told b) := funext fun b => Eq.trans (by
    obtain ⟨_ | m, l⟩ := b; · rfl
    exact congrArg (PMF.map _) ((congrArg (leak ⟨·, l⟩) (named.symm_apply_apply m).symm).trans (blind ..))) (sure relation reports _).choose_spec
  refine ⟨_, _, _, addsAll X N named more, _, _, k, good.fine.plain, le_rfl, fun h => Starts.behind (real h).1, (real default).2, ?_⟩
  refine (near_above good.fine good.short (takes' := fun m l => m.elim (l = []) (fits' · l)) (tells' := told) (c := 0) (ε := setAt most links (q + m) k)
    ⟨fun | _, none, _, y => y | _, some _, _, y => keeps _ _ _ y, fun k b => by simp only [told, VerifiableInference.Recast.back_mode]⟩ fun y l' u => ?_).mono (by simp)
  have := (good.salted y).close (l := l') (by rw [e]; exact fun _ => ⟨_, rfl⟩) ((z y).2 _ l' u)
  rw [e] at this
  refine this.mono ?_
  rw [zero_mul, add_zero]
  refine add_le_add (most_mono ?_ le_rfl) (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ ?_)) _) <;> exact show q + _ + _ + _ ≤ _ by omega
end

variable {files : ParsedVerifierDescription} (f : DomainSeparators) (budget : ChosenProofBound)

attribute [local irreducible] Stand.Backs setAt KL.Klv.linkBound in
set_option maxHeartbeats 1000000 in
theorem hand_serviceAt (contents) : let P := files.iopWith f; ∃ D : Option (Stand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize)), ∀ (plans : ProverSetup files) secrets, plans.description = contents →
    plans.Renews budget.links budget.batches → ∀ q m k, ∀ Q : Trace, Q.length ≤ m → let H := plans.provers.labelled f
      ∃ d ∈ D, d.Backs (H.renewingService budget secrets) (fun _ => H.score secrets.1) (fun move l => move.elim (l = []) (P.Admitted · l)) (H.renewingLeak secrets) (Q.lookup ·) k q
        (setAt (most files) budget.links (q + m) k + (1 : ℕ) * stuckAt (Q.lookup ·)) := by
  intro P
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨D, -, each⟩ := Services.any_plans contents (U := fun _ => True) ⟨none, trivial⟩ (fun one other => some ((one_good f budget other).stand (P := P) (onlyPlaces one)))
    (fun other => some ((staff_good f budget other).stand (P := P) files.placementEquiv)) (fun _ _ => trivial) fun _ => trivial
  refine ⟨D, fun plans secrets e renews q m k Q short => ?_⟩
  intro H
  have := plans.faithful
  obtain ⟨one, other, provider, rfl, of, same, places⟩ | ⟨other, staff, rfl, of, same, places⟩ := each plans secrets.1 e
  · rw [show most files = KL.Klv.tier (files.rooms.setup 0).schedules.pair from most_of_one one]
    have ⟨links, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.setup 0).schedules provider.plans budget.links budget.batches (2 ^ 15)).1 (by rw [of.plans]; exact renews)
    let s := files.rooms.setup 0; let E := oneStep s (setSeal files f)
    have suits := provider_suits (H := plans.provers) (secrets := secrets) (μ := onlyPlaces one) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O provider one (fun _ => rfl) scored_good
    refine ⟨_, rfl, (one_good f budget other).backsAt (P := P) (onlyPlaces one) (relation := s.kernel.relation (src secrets).1) (reports := s.kernel.reports provider.tables (src secrets))
      (leak := fun b => s.kernel.tells provider.tables (src secrets) ⟨b.mode.1, b.members⟩) (fits := provider.tables.admits) (fun _ _ _ => id) (fun _ _ _ => rfl) short
      (fun y => (provider_links (files.roomsFormed 0).1 other provider same places (budget := srcBudget budget) links room few k _ _ (src secrets)).2 _) fun h => ?_⟩
    exact byKernel% (keyed_starts (T := oneTypes provider) (namedProvers provider <| E.bytes ·) (namedRenewals provider <| E.bytes ·) (s.sealingUnder <| E.bytes ·) (s.indexingUnder <| E.bytes ·) (.refl _) E.more budget
      (P := P) (onlyPlaces one) (H := H) (secrets := secrets) (admits := P.Admitted) (relation := s.kernel.relation (src secrets).1) (reports := s.kernel.reports provider.tables (src secrets))
      (x := src secrets) (Fits := fun p texts => files.iop.Admitted p (requestsOf texts)) (y := oneMade s (setSeal files f) h) (fits := provider.tables.admits) (fun _ _ _ => rfl) (masked _ _ plans.alone plans.scoresToTry secrets) (widest (files := files) secrets.1)
      (fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩) (fun p l a => ⟨(suits p l a).relation, provider_verdicts (H := plans.provers) V provider one (fun _ => rfl) p l a⟩)
      (provider_admits (H := plans.provers) provider one fun _ => rfl) ((provider_realizes O V of f plans.alone plans.scoresToTry secrets h).2 renews.1))
  · have ⟨_, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.files 0).schedules (staff.plans 0) budget.links budget.batches (2 ^ 15)).1 (by rw [of.plans]; exact renews)
    let E := roomsStep files.rooms (roomSeal files f)
    have suits := staff_suits (H := plans.provers) (secrets := secrets) (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) O staff (fun _ _ => id) scored_good
    refine ⟨_, rfl, (staff_good f budget other).backsAt (P := P) files.placementEquiv (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets))
      (leak := staff.tagged.best.tells (src secrets)) (fits' := staff.tagged.Fits (src secrets)) (fits := staff.troupe.Fits (src secrets)) (most := most files)
      (s := fun y => KL.Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank (srcBudget budget) (files.rooms.namesTagged (E.bytes y)) (src secrets))
      (fun _ _ _ y => (KL.Final.Keyed.Proof.fits files.roomsFormed staff ..).2 y) (fun m _ l => KL.Troupe.tells_tagged (C := staff.troupe) _ m.1 m.2 _ l) short
      (fun y => byKernel% ((staff_links files.roomsFormed other staff same places most_bounds (budget := srcBudget budget) room few k (q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) k (src secrets)).2 (files.rooms.namesTagged (E.bytes y)))) fun h => ?_⟩
    exact byKernel% (keyed_starts (T := staff.tagged.best.dressedTypes) (roomsSides staff E) (roomsLaters staff E) (files.rooms.sealingUnder <| E.bytes ·) (files.rooms.indexingUnder <| E.bytes ·) files.rooms.named E.more budget
      (P := P) files.placementEquiv (H := H) (secrets := secrets) (admits := P.Admitted) (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets))
      (y := roomsMade files.rooms (roomSeal files f) h) (fits := staff.troupe.Fits (src secrets)) (fun _ _ _ => rfl) (masked _ _ plans.alone plans.scoresToTry secrets) (widest (files := files) secrets.1)
      (fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩) (fun p l a => ⟨(suits p l a).relation, verdicts_at (H := plans.provers) V a (Verdicts.fillerFits_of_rooms staff.accepted)⟩)
      (staff_fits of plans.provers secrets fun _ _ => admitted_nonceless) (staff_realizes O V of (fun _ _ _ => id) f plans.alone plans.scoresToTry secrets h))

end Proofs.Core.Shared
