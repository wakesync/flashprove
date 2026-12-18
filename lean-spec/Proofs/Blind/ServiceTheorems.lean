-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Top
import Proofs.Blind.Services
import Proofs.Goals.Keys
import Proofs.Goals.SmallDescriptions
import Proofs.Late.Theorems
import Proofs.Long.Choosing
import Proofs.Own.Extend

open scoped Proofs.Conditions

/-! The page's theorems on one service under late corruptions. -/

set_option exponentiation.threshold 400
open scoped ENNReal Classical
open Statements Proofs Proofs.Late Proofs.Keys
open Proofs.Blind.Services (undrawn)

namespace Proofs.Blind.Services
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] (files : ParsedVerifierDescription scope)
  (contents : ParsedProverDescription files)

theorem onOneCopy : ∃ simulator : LateSimulator _ _ _, ∀ secrets (plans : ProverSetup files {secrets}), plans.description = contents →
    let H := plans.provers; let Z := (H.service secrets).withBits files.iop.TakesIn
    HoldsInEveryRun Z H.limits (H.Serves secrets) ∧
      LateZeroKnowledgeBy simulator.perAsk Z (leakBySlot files.iop.TakesIn (H.leakWithBits secrets)) H.limits (files.zeroKnowledgeError + 1 / 2 ^ 151) := by
  obtain ⟨S, opens, hides⟩ := service (files := files) contents
  obtain ⟨S', late⟩ := Bits.upgrade (I := files.iop.interface) ProofStrings.empty (fun _ => id) id opens files.iop.TakesIn
  refine ⟨S', fun secrets plans e => ?_⟩
  have := plans.faithful
  have few : finalReplyCount plans.provers ≤ 2 ^ 15 := min_le_right ..
  dsimp only; rw [Own.service_eq]
  exact ⟨Bits.service_holds (H := (Own.total plans).provers) (Serves.scored files _) (Serves.batchesPass files.full_outputsAgree files.full_verdictsAgree _ secrets)
      (fun _ _ => (Serves.admitted_scored ..).2) fun _ _ a => few_requests a.1,
    (late (hides (Own.total plans) secrets e plans.scoresToTry (2 ^ 64) (2 ^ 64) (finalReplyCount plans.provers) (min_le_left ..))
      (bitsRead_splits _ _ fun _ _ a => few_requests a.1) (few.trans (by norm_num)) le_rfl (few.trans (by norm_num))).mono
        (add_le_add (copy_error files few (by omega)) (Bits.copy_price few))⟩

theorem inTurns (budget : ChosenProofBound) : ∃ simulator : LateSimulator _ _ _, ∀ secrets (plans : ProverSetup files {secrets}), plans.description = contents →
    plans.Renews budget.links budget.batches → let H := plans.provers
    ∀ t : StepCount, LateZeroKnowledgeBy simulator.perAsk ((H.renewingService budget secrets).withBits files.iop.TakesIn)
      (leakBySlot files.iop.TakesIn (H.renewingLeak secrets)) (H.renewingLimits t) (files.renewalError t + bitsError t) := by
  obtain ⟨S, opens, hides⟩ := renewing (files := files) contents budget
  obtain ⟨S', late⟩ := Bits.upgrade (I := files.iop.interface.withRenewals) none (fun _ => id) id opens files.iop.TakesIn
  refine ⟨S', fun secrets plans e renews => ?_⟩
  have := plans.faithful
  dsimp only; rw [Own.renews_eq]
  exact fun t => (late (hides (Own.total plans) secrets e renews plans.scoresToTry (2 ^ 64) (2 ^ 64) t)
    (renewing_splits _ _ fun _ _ a => few_requests a.1) t.2.2 le_rfl (Bits.turns_room t)).mono (add_le_add (renewal_error files t renews.2.1.1) le_rfl)

theorem withKeys (budget : ChosenProofBound) : ∃ simulator : LateSimulator _ _ _, ∀ secrets (choices : WitnessChoices files {secrets}) scoresToTry keys,
    (choices.proverSetup 0).description = contents → (choices.proverSetup 0).Renews budget.links budget.batches →
    let H i := { (choices.proverSetup i).provers with scoresToTry }
    let Z := (Service.drawn keys fun i => (H i).renewingService budget secrets).withBits files.iop.TakesIn
    (∀ turns, HoldsInEveryRun Z ((H 0).renewingLimits turns) ((H 0).ServesEveryTurn budget secrets)) ∧
      ∀ t : StepCount, LateZeroKnowledgeBy simulator.perAsk Z (leakBySlot files.iop.TakesIn ((H 0).renewingLeak secrets)) ((H 0).renewingLimits t)
        (files.renewalError t + bitsError t + if keys.isSome then keyError t else 0) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨S, opens, hides⟩ := renewing (files := files) contents budget
  obtain ⟨S', late⟩ := Bits.upgrade (I := files.iop.interface.withRenewals) none (fun _ => id) id opens files.iop.TakesIn
  refine ⟨S', fun secrets own classes keys e renews => ?_⟩
  have := (own.proverSetup 0).faithful
  dsimp only; rw [funext fun i => Own.total_renews (own.proverSetup i) classes budget]
  let c := Own.totalChoices own
  replace renews : (c.proverSetup 0).Renews budget.links budget.batches := renews
  have r i : (c.proverSetup i).Renews budget.links budget.batches := by rwa [ProverSetup.Renews, c.same i]
  let H i : HonestProvers files.iop := { (c.proverSetup i).provers with scoresToTry := classes }
  refine ⟨fun turns => ?_, fun t => ?_⟩
  · let plans i : ProverSetup files := { c.proverSetup i with scoresToTry := classes }
    exact Bits.holds_turns (H := H 0) (limits := { (H 0).renewingLimits turns with asks := turns })
      (.drawn (fun i => Bits.seated_renewing (H := H i) (Serves.scored files _) (Bits.few_turns fun _ _ a => few_requests a.1)) keys) le_rfl
      (keys_holds (fun i => (same_classes (H := H i) (H' := H 0) rfl).2.2.1 ▸ Serves.renewing_holds (H := H i) (Serves.scored files _) (Serves.batchesPass O V (plans i) secrets)
        (Serves.renewalsPass O V (plans i) secrets (r i).1) fun p l => (Serves.admitted_scored _ _ p l).2) keys) (2 ^ 64)
  have k := renewing_keys (S := fun _ => S) H (fun _ => rfl)
    (admits := ((c.proverSetup 0).provers.renewingLimits t).admits) (fun i => (cheap_plans (c.proverSetup i)).classes classes) (fun i => (r i).1) t
    (fun i => ⟨Serves.servesTurns O V { c.proverSetup i with scoresToTry := classes } secrets (r i).1 budget t,
      hides (c.proverSetup i) secrets ((c.same i).trans e) (r i) classes (2 ^ 64) (2 ^ 64) t⟩) keys
  exact (late (undrawn k.2) (renewing_splits _ _ fun _ _ a => few_requests a.1) t.2.2 le_rfl (Bits.turns_room t)).mono (Bits.with_keys (renewal_error files t renews.2.1.1) le_rfl _)

end Proofs.Blind.Services

/-- The form in which the scheduler asks for any placement that fits. -/
theorem Proofs.Long.servesFitting : ∀ (files : ParsedVerifierDescription) (contents : ParsedProverDescription files) (budget : ChosenProofBound)
    (renews : AllowsLinks (files.contents 0).schedules (contents 0) budget.links budget.batches),
    ∃ simulator : LateSimulator _ _ _, ∀ (plans : PartialProverDescription files) n (T : Fin (n + 1) → Tables files) alone classes secrets keys (t : StepCount), plans.contents = contents →
      (∀ i, (T i).AreWitnesses contents secrets (plans.Fits secrets)) →
      let H i := (T i).provers contents alone classes
      let Z := (Service.drawn keys fun i => (H i).renewingService budget secrets).withBits files.iop.TakesIn
      let Fits p (requests : List ClientRequest) := plans.Fits secrets p ((H 0).scored secrets.1 requests)
      let limits := { (H 0).renewingLimits t with admits := fun mode requests => mode.elim (requests = []) (Fits · requests) }
      HoldsInEveryRun Z limits ((H 0).ServesEveryTurn budget secrets) ∧
        LateZeroKnowledgeBy simulator.perAsk Z (leakBySlot files.iop.TakesIn ((H 0).renewingLeak secrets)) limits (renewalError t + bitsError t + if keys.isSome then keyError t else 0) := by
  intro files contents budget renews
  obtain ⟨S, opens, hides⟩ := Blind.Services.fitting (files := files) contents budget
  obtain ⟨S', late⟩ := Bits.upgrade (I := files.iop.interface.withRenewals) none (fun _ => id) id opens files.iop.TakesIn
  refine ⟨S', ?_⟩
  rintro own n U alone classes secrets keys t rfl right
  have := own.faithful
  dsimp only
  rw [funext fun i => ((Own.patched_same (Good := Own.Right own U) (Own.partial_others own).choose right (right i) alone classes).renews budget).symm, Own.narrowed_fits right]
  let plans := Own.narrowed own U; let T := Own.filled own U
  have witnesses := Own.filled_all own U
  have k := renewing_keys (fun i => (T i).provers plans.contents alone classes) (fun _ => rfl) (S := fun _ => S) (secrets := secrets) (budget := budget)
    (admits := (Long.fitting plans ((T 0).provers plans.contents alone classes) secrets t).admits)
    (fun i => cheap_tables (T i) (.inr plans.accepted) alone classes) (fun _ => renews.1) t
    (fun i => ⟨Long.partial_serves plans (witnesses i) alone classes secrets budget t, hides plans (T i) alone secrets rfl renews (witnesses i) classes t⟩) keys
  have few p (l : List ClientRequest) (a : plans.Fits secrets p (((T 0).provers plans.contents alone classes).scored secrets.1 l)) : l.length ≤ 2 ^ 32 := by
    simpa [HonestProvers.scored] using few_requests (plans.admitted _ _ _ a).1
  exact ⟨Bits.holds_turns (.drawn (fun i => Bits.seated_renewing (Serves.scored files _) (Bits.few_turns few)) keys) (Bits.turns_room t) k.1 (2 ^ 64),
    (late (undrawn k.2) (renewing_splits _ _ few) t.2.2 le_rfl (Bits.turns_room t)).mono (Bits.with_keys ((renewal_error files t renews.2.1.1).trans (renewalError_le ..)) le_rfl _)⟩

