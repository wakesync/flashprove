-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Opens
import Proofs.Under.Main

open scoped Proofs.Conditions

set_option maxRecDepth 20000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Framing
open Statements Proofs.Prover Proofs.Keys Proofs.Serves
open KL.Klv (linkBound)

/-- The error before rounding. -/
def errorOf {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] (files : ParsedVerifierDescription scope) (links turns : ℕ) : ℝ≥0∞ := keyedBound links turns (2 ^ 64 + turns + 2 ^ 32) (most files)

theorem bound_one_copy {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] (files : ParsedVerifierDescription scope) : errorOf files 0 (2 ^ 15) + 1 / 2 ^ 192 ≤ files.zeroKnowledgeError := Late.copy_error files le_rfl

theorem bound_renewals {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} {links : ℕ} (t : StepCount) (few : links ≤ 2 ^ 15) :
    errorOf files links t + 1 / 2 ^ 192 ≤ files.renewalError t := Late.renewal_error files t few le_rfl

theorem releases_reframed {Secret : Type} {S : Encoding Secret} {linking c n frame proofFrame} {new : PublicIndex → Bytes} (k : Releases S linking c n) :
    Releases { S with label := frame, proofLabel := proofFrame, index := S.index.map fun I => { I with label := new I } } linking { c with } n :=
  ⟨k.1, fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact (k.2.1 I e :), k.2.2⟩

theorem cheap_framed {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} (tables : Tables files) {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {first}
    (accepted : (files.last = 0 ∧ (files.rooms.setup 0).Planned (contents 0)) ∨ files.rooms.Planned contents first) (alone classes f) :
    Cheap ((tables.provers contents alone classes).labelled f) (KL.Klv.honestLinks (files.contents 0).schedules (contents 0)) :=
  .of (modest_plans accepted 0) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (string_length (files.rooms.setup 0).toPublicFiles files.toConstrainedModel) ⟨⟨_, rfl⟩, _, rfl⟩ rfl
    (fun _ _ _ => releases_reframed (releases_files files false ..)) (fun _ _ _ => releases_reframed (releases_files files true ..))
    (fun _ _ _ _ _ _ _ _ _ _ _ => even_follow _ _ _ _ _ _) (fun p => ⟨_, _, modest_plans accepted p.1, same_counts files p.1, rfl, effort_files files p⟩)
    ⟨List.length_mapIdx.trans_le (light_files files).1, fun _ m => by
      obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; exact ((light_files files).2 _ (List.getElem_mem lt) :)⟩

theorem price_one_copy {k : ℕ} (few : k ≤ 2 ^ 15) : priceOf (2 ^ 64 + k * (13 * 2 ^ 50 + 2) + (2 ^ 32 + (2 ^ 48 + 2 ^ 40)) + 2) (16 * k + 1024) ≤ 1 / 2 ^ 165 :=
  priceOf_le 165 91 rfl (by grw [few]; norm_num)

theorem price_links (t : StepCount) : priceOf (2 ^ 64 + t * (5 * 2 ^ 53 + 2) + (2 ^ 32 + 2 ^ 50) + 2) (16 * t + 1024) ≤ keyError t := by
  letI := Late.lifetime t
  show priceOf (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 53 + 2) + (2 ^ 32 + 2 ^ 50) + 2) (16 * Lifetime.turns + 1024) ≤ keyError Lifetime.turns
  simp only [priceOf, keyError]; over_turns

/-- after_keys, with the limits' numbers named. -/
theorem after_keys_at {I : Interface} {X A B : Type} {limits : Limits I.Mode} {first : RandomizedAlgorithm X} {n} {Z : X → Fin (n + 1) → Service I}
    {S : Fin (n + 1) → ServiceSimulator (I.also X) A B} {leak e p a b m q k}
    (le : priceOf (q + k * (b + 2) + (m + a) + 2) (16 * k + 1024) ≤ p) (few : first.QueryBound m) (asks : ∀ x i, AsksAt (Z x i) a b)
    (each : ∀ i, ZeroKnowledgeBy (S i) (Service.after first none (Z · i)) leak limits e) (queries : limits.queries = q) (batches : limits.batches = k) (keys) :
    ZeroKnowledgeBy (drawnSimulator S) (Service.after first keys fun x => .drawn none (Z x)) leak limits (e + if keys.isSome then p else 0) :=
  after_keys each few asks (by rwa [queries, batches]) keys

section drawn
variable {P : HolographicProtocol} {n : ℕ} (H : Fin (n + 1) → HonestProvers P) (same : ∀ i, (H i).scoresToTry = (H 0).scoresToTry) {secrets : P.Secrets}
  {Good : P.BatchLayout → Texts → Prop} (scored : Scored P secrets.1) (pass : ∀ i, BatchesPass (H i) secrets Good)
include same scored pass

theorem drawn_serves {limits : Limits P.BatchLayout} (good : ∀ i p l, limits.admits p l → Good p ((H i).scored secrets.1 l)) :
    HoldsInEveryRun (.drawn none fun i => (H i).service secrets) limits fun h v => (H 0).ServesClients secrets h v ∧ (H 0).ServesOpenings secrets h v := by
  refine drawn_holds fun i => ?_
  have k := service_holds scored (pass i) (good i)
  rw [← (same_classes (same i)).1, ← (same_classes (same i)).2.1]
  exact fun run h v m => ⟨k.1 run h v m, k.2 run h v m⟩

theorem drawn_turns (renewed : ∀ i, RenewalsPass (H i) secrets Good) (budget) {limits : Limits (Option P.BatchLayout)}
    (good : ∀ i p l, limits.admits (some p) l → Good p ((H i).scored secrets.1 l)) :
    HoldsInEveryRun (.drawn none fun i => (H i).renewingService budget secrets) limits ((H 0).ServesTurns budget secrets) :=
  drawn_holds fun i => (same_classes (same i)).2.2.1 ▸ renewing_holds scored (pass i) (renewed i) (good i)
end drawn

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} (c : WitnessChoices files .univ) (first : RandomizedAlgorithm DomainSeparators) (secrets : files.iop.Secrets)
  (classes : ClientRequest → List ℕ)

abbrev chosen (i : Fin (c.last + 1)) : HonestProvers files.iop := (c.proverSetup i).tables.provers (c.proverSetup i).description (c.proverSetup i).alone classes

theorem chosen_serves [files.Faithful] (f) : let H := (chosen c classes 0).labelled f
    HoldsInEveryRun (.drawn none fun i => ((chosen c classes i).labelled f).service secrets) (chosen c classes 0).limits
      fun h v => H.ServesClients secrets h v ∧ H.ServesOpenings secrets h v :=
  drawn_serves (P := files.iopWith f) (fun i => (chosen c classes i).labelled f) (fun _ => rfl) (Good := admittedTexts files.iop.Admitted) (scored files _)
    (fun i => (Under.framed_pass files.full_outputsAgree files.full_verdictsAgree f { c.proverSetup i with scoresToTry := classes } secrets).1)
    fun i p l => (admitted_scored (chosen c classes i) secrets.1 p l).2

theorem chosen_renews {budget : ChosenProofBound} (renews : (c.proverSetup 0).Renews budget.links budget.batches) (i) :
    (c.proverSetup i).Renews budget.links budget.batches := by rwa [ProverSetup.Renews, c.same i]

theorem chosen_turns [files.Faithful] {budget : ChosenProofBound} (renews : (c.proverSetup 0).Renews budget.links budget.batches) (turns f) :
    HoldsInEveryRun (.drawn none fun i => ((chosen c classes i).labelled f).renewingService budget secrets) { (chosen c classes 0).renewingLimits turns with asks := turns }
      (((chosen c classes 0).labelled f).ServesTurns budget secrets) :=
  have pass i := Under.framed_pass files.full_outputsAgree files.full_verdictsAgree f { c.proverSetup i with scoresToTry := classes } secrets
  drawn_turns (P := files.iopWith f) (fun i => (chosen c classes i).labelled f) (fun _ => rfl) (Good := admittedTexts files.iop.Admitted) (scored files _)
    (fun i => (pass i).1) (fun i => (pass i).2 (chosen_renews c renews i).1) budget fun i p l => (admitted_scored (chosen c classes i) secrets.1 p l).2

variable {c first secrets classes} (short : first.QueryBound (2 ^ 32))
include short

/-- From each entry's zero knowledge to that of the drawn service with keys, for any simulators and error. -/
theorem chosen_hides {S : Fin (c.last + 1) → _} {e} (each : ∀ i, ZeroKnowledgeBy (S i)
      (Service.after (I := files.iop.interface) first none fun f => ((chosen c classes i).labelled f).service secrets)
      ((chosen c classes i).leakWithBits secrets) (c.proverSetup i).provers.limits e) (keys) :
    ZeroKnowledgeBy (drawnSimulator S)
      (Service.after (I := files.iop.interface) first keys fun f => .drawn none fun i => ((chosen c classes i).labelled f).service secrets)
      ((chosen c classes 0).leakWithBits secrets) (chosen c classes 0).limits (e + if keys.isSome then 1 / 2 ^ 165 else 0) := by
  refine after_keys_at (I := files.iop.interface) (price_one_copy (k := finalReplyCount (chosen c classes 0)) (min_le_right ..)) short
    (fun f i => ((cheap_framed (c.proverSetup i).tables (c.proverSetup i).accepted (c.proverSetup i).alone classes f).service secrets :)) (fun i => ?_) rfl rfl keys
  have limits : (c.proverSetup i).provers.limits = (chosen c classes 0).limits :=
    congrArg (fun X : Fin (files.last + 1) → _ =>
      (⟨files.iop.Admitted, min (batchesPerCopy (files.rooms.setup 0).schedules (X 0)) (2 ^ 15), 2 ^ 64, 2 ^ 64⟩ : Limits _)) (c.same i)
  rw [← (same_classes (H := chosen c classes i) (H' := chosen c classes 0) rfl).2.2.2.2.1, ← limits]
  exact each i

theorem chosen_hides_links {budget : ChosenProofBound} (renews : (c.proverSetup 0).Renews budget.links budget.batches) {S : Fin (c.last + 1) → _} {e} (t : StepCount)
    (each : ∀ i, ZeroKnowledgeBy (S i)
      (Service.after (I := files.iop.interface.withRenewals) first none fun f => ((chosen c classes i).labelled f).renewingService budget secrets)
      ((chosen c classes i).renewingLeak secrets) ((c.proverSetup i).provers.renewingLimits t) e) (keys) :
    ZeroKnowledgeBy (drawnSimulator S)
      (Service.after (I := files.iop.interface.withRenewals) first keys fun f => .drawn none fun i => ((chosen c classes i).labelled f).renewingService budget secrets)
      ((chosen c classes 0).renewingLeak secrets) ((chosen c classes 0).renewingLimits t) (e + if keys.isSome then keyError t else 0) := by
  refine after_keys_at (I := files.iop.interface.withRenewals) (price_links t) short
    (fun f i => (asksAt_of ((cheap_framed (c.proverSetup i).tables (c.proverSetup i).accepted (c.proverSetup i).alone classes f).renewing
      (chosen_renews c renews i).1 budget secrets) :)) (fun i => ?_) rfl rfl keys
  rw [← (same_classes (H := chosen c classes i) (H' := chosen c classes 0) rfl).2.2.2.2.2]
  exact each i

end Proofs.Framing
