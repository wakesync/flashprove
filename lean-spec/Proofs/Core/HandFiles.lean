-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PickedSetNode
import Proofs.Blind.Services
import Proofs.Core.SharedPlays
import Proofs.Joint.Adding
import Proofs.Sites.Staff

open scoped Proofs.Conditions

/-! One simulator for the services of a verifier description under any labels, after given answers. -/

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

/-- The error at so many links, q queries and k turns, without those of the rule for work and of late openings. -/
def setBound (links q k : ℕ) : ℝ≥0∞ := let all := q + k * (5 * 2 ^ 47 + 4) + 9 * 2 ^ 50
  KL.Klv.linkBound links k all (2 ^ 51) + (4 * 2 ^ 24 * k * all : ℕ) * (1 / 2 ^ 256)

theorem setBound_mono {l l' q q' j k} (a : l ≤ l') (b : q ≤ q') (c : j ≤ k) : setBound l q j ≤ setBound l' q' k := by simp only [setBound, KL.Klv.linkBound]; gcongr
theorem most_mono {l k q q' a b} (few : q ≤ q') (le : a ≤ b) : KL.Klv.linkBound l k q a ≤ KL.Klv.linkBound l k q' b := by simp only [KL.Klv.linkBound]; gcongr

def readOne {Mode : Type} (l : List SrcFiles × Setups) : ProofStrings × (Mode → Setups) := (pageFiles l.2 (firstFiles l.1), fun _ => l.2)

theorem sure {M} (relation reports) (b : VerifiableInference.Batch (Option M)) : ∃ y, leakWithLinks (tellsOf relation reports) b = PMF.pure y := by
  obtain ⟨_ | m, l⟩ := b; exacts [⟨_, rfl⟩, ⟨_, PMF.pure_map ..⟩]
def toldOf {M : Type} (relation : M → List Token → List Token → Prop) (reports : M → List VerifiableInference.ClientRequest → List ℕ) (b : VerifiableInference.Batch (Option M)) : Told := (sure relation reports b).choose

section
variable {T : ServiceTypes} {G V Z M Y V' : Type} {W' G' : Y → Type} {Tape : T.Mode → Type} {protocol : Y → T.Mode → Protocol T.Weights G V} (honest : ∀ y, Honest (protocol y) Z Tape ℕ)
  (later : ∀ y, LinkStrategies (protocol y) Z Tape) {modes : ∀ y, Modes (M × KL.Tag) (W' y) (G' y) V'} (X : ∀ y, Sealing (modes y)) (N : Y → Indexing M KL.Tag) (named : T.Mode ≃ M × KL.Tag)
  (more : Y → Keyed.More) (first : VerifiableInference.DeterministicOracleAlgorithm Y) (budget : ChosenProofBound) {P : HolographicProtocol} (μ : P.BatchLayout → M)

def addsBy {U : Type} (named : U ≃ M × KL.Tag) (y : Y) : Adds (Option U) (List SrcFiles) (Option M) (List SrcFiles × Setups) :=
  noting (((X y).recast (N y) named ℕ).withLinks (List SrcFiles)) fun c l => more y c (firstFiles l)
def addsAll : Adds (Option T.Mode) (List SrcFiles × Y) (Option M) (List SrcFiles × Setups) := Joint.behind (addsBy X N more named) (back := Option.map (named · |>.1)) fun _ => rfl

structure Good : Prop where
  few : ∀ y, ((X y).recast (N y) named ℕ).Asks (2 ^ 53) (5 * 2 ^ 47 + 4)
  blind : ∀ y, KL.Final.Keyed.Proof.Blind ((X y).recast (N y) named ℕ)
  cheap : ∀ y c l, (more y c l).asExperimentStep.QueryBound (2 ^ 49)
  short : first.asExperimentStep.QueryBound (0 + 2 ^ 44)
  salted : ∀ y, (nodeAt honest later (srcBudget budget) y).Salted (2 ^ 24)

variable {H : HonestProvers P} {secrets : P.Secrets} {admits : P.BatchLayout → List ClientRequest → Prop} {relation : M → List Token → List Token → Prop} {reports : M → List VerifiableInference.ClientRequest → List ℕ}

/-- The implementation's service starts and tells as the page's. -/
theorem keyed_starts {Fits x h y} {fits : M → List VerifiableInference.ClientRequest → Prop} (slot : ∀ mode (t : Tape mode) i, (honest y).slot t i = i) (masked : Masked H secrets) (widest : Widest P secrets.1)
    (suits : ∀ p l, admits p l → ∀ tag, Suits H secrets Fits ((honest y).relation x (named.symm (μ p, tag))) (protocol y (named.symm (μ p, tag))).slots p l)
    (right : ∀ p l, admits p l → (∀ text ∈ H.scored secrets.1 l, relation (μ p) text.1 text.2 ↔ P.ValidOutput secrets.1 text.1 text.2) ∧
      reports (μ p) (classed H secrets.1 l) = (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 l)))
    (fit : ∀ p l, admits p l → fits (μ p) (classed H secrets.1 l))
    (k : Keyed.RealizesLinksAt H secrets Fits x (Keyed.adding (X y) (N y) named μ (more y) (ruledHash h)) (honest y).toStrategies (honest y).sample (later y) h) :
    Starts (turnsBy μ) (fun _ => H.score secrets.1) (A := ProofStrings) (H.renewingService budget secrets) (((honest y).linkingService (later y) x).within (srcBudget budget))
      (fun m l => m.elim (l = []) (admits · l)) h (addsBy X N more named y) readOne ∧
    ∀ b : Batch (Option P.BatchLayout), b.mode.elim (b.members.map (·.1) = []) (admits · (b.members.map (·.1))) →
      Tells (turnsBy μ) (fun _ => H.score secrets.1) (fun m l => m.elim (l = []) (fits · l)) (toldOf relation reports) (H.renewingLeak secrets) b := by
  let A := nodeAt honest later (srcBudget budget) y
  have S : Stands H budget secrets admits Fits x (sealAdder (A := A) (X y) (N y) named μ (more y)) (toldOf relation reports) :=
    ⟨rfl, slot, masked, widest, fun _ _ _ p l a => suits p l a _, relation, reports, funext fun b => (sure relation reports b).choose_spec.symm, right⟩
  refine ⟨?_, S.tells fit⟩
  have e : (A.service x).start.run (ruledHash h) = (A.honest.sample.run (ruledHash h)).map (srcStarted A x (ruledHash h)) := by
    refine (Src.run_bind ..).trans ?_
    erw [Src.run_bind, Src.run_bind, PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun _ => ?_)
    erw [Src.run_bind, Src.run_step, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind]; rfl
  unfold Starts
  erw [e, run_renewing_start]
  refine k.map fun a _ r _ u => ?_
  have b := Matched.begun (D := sealAdder (A := A) (X y) (N y) named μ (more y)) u
  dsimp only
  erw [noting_start]
  exact ⟨b.commitment, b.published, S.sims b⟩

variable {honest later X N named more first budget} (good : Good honest later X N named more first budget)
include good
theorem Good.fine : Fine (addsAll X N named more) (2 ^ 53 + 2 ^ 49) :=
  Fine.behind fun y => Fine.noting (extra := fun c l => more y c (firstFiles l)) ⟨plain_sealing (X y) (N y) named, (good.few y).withLinks _, (good.blind y).withLinks _⟩ fun _ _ => good.cheap ..

def Good.stand : Stand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize) :=
  ⟨_, _, Option.map μ, readOne, above first (addsAll X N named more) fun y => (nodeAt honest later (srcBudget budget) y).program,
    (above_opens good.fine fun y => .ofLaid _ (FlashProve.Compiler.Bits.node_starts _ (good.salted y).slots)).some⟩

attribute [local irreducible] KL.Klv.linkBound VerifiableInference.ZeroKnowledgeAtValuesBy VerifiableInference.Given.Close in
theorem Good.backs {S : Service (turnFace _ _)} {score takes leak₀} {s : Y → _} {leak : VerifiableInference.Batch T.Mode → _} {fits'} {fits : M → List VerifiableInference.ClientRequest → Prop} {links k q m most}
    (keeps : ∀ m tag l, fits m l → fits' (named.symm (m, tag)) l) (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = tellsOf relation reports ⟨m, l⟩) (le : most ≤ 2 ^ 51) {l : Trace} (brief : l.length ≤ m)
    (z : ∀ y, Both (fun T => ((honest y).linkingSimulator (later y) T).within (srcBudget budget)) (s y) (leakWithLinks leak) (.withLinks ⟨fits', k, q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49), k⟩) (KL.Klv.linkBound links k · most))
    (real : ∀ h, let y := first.evaluate (ruledHash h); Starts (turnsBy μ) score S (s y) takes h (addsBy X N more named y) readOne ∧
      ∀ b : Batch (Option P.BatchLayout), takes b.mode (b.members.map (·.1)) → Tells (turnsBy μ) score (fun m l => m.elim (l = []) (fits · l)) (toldOf relation reports) leak₀ b) :
    (good.stand μ).Backs S score takes leak₀ (l.lookup ·) k q (setBound links (q + m) k + (1 : ℕ) * stuckAt (l.lookup ·)) := by
  let told (b : VerifiableInference.Batch (Option T.Mode)) := toldOf relation reports ⟨(addsAll X N named more).back b.mode, b.members⟩
  have e : leakWithLinks leak = fun b => PMF.pure (told b) := funext fun b => Eq.trans (by
    obtain ⟨_ | m, l⟩ := b; · rfl
    exact congrArg (PMF.map _) ((congrArg (leak ⟨·, l⟩) (named.symm_apply_apply m).symm).trans (blind ..))) (sure relation reports _).choose_spec
  refine ⟨_, _, _, addsAll X N named more, _, _, k, good.fine.plain, le_rfl, fun h => Starts.behind (real h).1, (real default).2, ?_⟩
  refine (near_above good.fine good.short (takes' := fun m l => m.elim (l = []) (fits' · l)) (tells' := told) (c := 0) (ε := setBound links (q + m) k)
    ⟨fun | _, none, _, y => y | _, some _, _, y => keeps _ _ _ y, fun k b => by simp only [told, VerifiableInference.Recast.back_mode]⟩ fun y l' u => ?_).mono (by simp)
  have := (good.salted y).close (l := l') (by rw [e]; exact fun _ => ⟨_, rfl⟩) ((z y).2 _ l' u)
  rw [e] at this
  refine this.mono ?_
  rw [zero_mul, add_zero]
  refine add_le_add (most_mono ?_ le) (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ ?_)) _) <;> exact show q + _ + _ + _ ≤ _ by omega
end

variable {files : ParsedVerifierDescription} (f : DomainSeparators) (budget : ChosenProofBound)

theorem one_good (other : KL.Final.Provider (files.rooms.setup 0)) : let s := files.rooms.setup 0; let E := oneStep s (setSeal files f)
    Good (T := oneTypes other) (namedProvers other <| E.bytes ·) (namedRenewals other <| E.bytes ·) (s.sealingUnder <| E.bytes ·) (s.indexingUnder <| E.bytes ·) (.refl _) E.more
      (s.outerUnder (setSeal files f)).make budget := by
  intro s E
  obtain ⟨-, -, -, -, v, -⟩ := KL.Klv.honest_plain (S := s.kernel) (KL.Final.Proof.planned other) rfl rfl rfl
  have brief := one_short (files.roomsFormedOnce.2 0).1 (setSeal files f)
  have k y r m : let h := namedProvers other y; FlashProve.Compiler.Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
    KL.Final.Afterwards.seated _ (by exact fun _ => trivial) (v.trans (by norm_num)) _ r
  exact ⟨fun _ => adds_under (files.roomsFormed 0).1 _, fun _ => KL.Final.Keyed.Proof.blindUnder (files.roomsFormed 0).1 _, brief.2, brief.1.1, fun y => ⟨fun _ => v, fun r m => ⟨k _ r m, fun _ => k _ _ m⟩⟩⟩

set_option maxHeartbeats 2000000 in
theorem staff_good (other : files.rooms.Staff) : let E := roomsStep files.rooms (roomSeal files f)
    Good (T := other.tagged.best.dressedTypes) (roomsSides other E) (roomsLaters other E) (files.rooms.sealingUnder <| E.bytes ·) (files.rooms.indexingUnder <| E.bytes ·) files.rooms.named E.more
      (files.rooms.outerUnder (roomSeal files f)).make budget := by
  intro E
  have v (m : other.tagged.Mode) := (((KL.Final.Rooms.Proof.steady other).1.1.1 [] other.blank).small.2 m.1).1.1.2
  have brief := rooms_short files.roomsFormedOnce (roomSeal files f)
  have k y r (m : other.tagged.Mode) : let h := roomsSide other y; FlashProve.Compiler.Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
    KL.Final.Afterwards.seated _ (by exact fun _ => trivial) ((v m).trans (by norm_num)) _ r
  exact ⟨fun _ => KL.Final.Rooms.Keyed.Proof.addsAll _ files.roomsFormed, fun _ => KL.Final.Keyed.Proof.blindRoomsUnder files.roomsFormed _, brief.2, brief.1.1, fun y => ⟨v, fun r m => ⟨k (E.bytes y) r m, fun _ => k (E.bytes y) _ m⟩⟩⟩

attribute [local irreducible] Stand.Backs setBound KL.Klv.linkBound in
set_option maxHeartbeats 1000000 in
theorem hand_service (contents) : let P := files.iopWith f; ∃ D : Option (Stand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize)), ∀ (plans : ProverSetup files) secrets, plans.description = contents →
    plans.Renews budget.links budget.batches → ∀ q m k, ∀ Q : Trace, Q.length ≤ m → let H := plans.provers.labelled f
      ∃ d ∈ D, d.Backs (H.renewingService budget secrets) (fun _ => H.score secrets.1) (fun move l => move.elim (l = []) (P.Admitted · l)) (H.renewingLeak secrets) (Q.lookup ·) k q
        (setBound budget.links (q + m) k + (1 : ℕ) * stuckAt (Q.lookup ·)) := by
  intro P
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨D, -, each⟩ := Services.any_plans contents (U := fun _ => True) ⟨none, trivial⟩ (fun one other => some ((one_good f budget other).stand (P := P) (onlyPlaces one)))
    (fun other => some ((staff_good f budget other).stand (P := P) files.placementEquiv)) (fun _ _ => trivial) fun _ => trivial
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

end Proofs.Core.Shared
