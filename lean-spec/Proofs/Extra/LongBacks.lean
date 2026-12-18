-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HandFiles
import Proofs.Core.Serve

open scoped Proofs.Conditions

/-! Partial length variants under any labels: batches that fit pass, and are simulated after given answers. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Long
open Statements Proofs.Prover Proofs.Witnesses Proofs.Blind Proofs.Framing Proofs.Under Proofs.Blind.Sharp Proofs.Blind.Services Proofs.Joint Proofs.Sites Proofs.Core.At Proofs.Core.Shared
variable {files : ParsedVerifierDescription} (f : DomainSeparators) (budget : ChosenProofBound)

attribute [local irreducible] Stand.Backs setBound KL.Klv.linkBound in
set_option maxHeartbeats 1000000 in
theorem all_backed (contents) : let P := files.iopWith f; ∃ D : Option (Stand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize)),
    ∀ (plans : PartialProverDescription files) (T : Tables files) alone classes secrets, plans.contents = contents → T.AllWitnesses plans.contents plans.Fits →
    AllowsLinks (files.contents 0).schedules (plans.contents 0) budget.links budget.batches → ∀ q m k, ∀ Q : Trace, Q.length ≤ m → let H := (T.provers plans.contents alone classes).labelled f
      ∃ d ∈ D, d.Backs (H.renewingService budget secrets) (fun _ => H.score secrets.1) (fun move l => move.elim (l = []) (plans.Fits secrets · (H.scored secrets.1 l))) (H.renewingLeak secrets) (Q.lookup ·) k q
        (setBound budget.links (q + m) k + (1 : ℕ) * stuckAt (Q.lookup ·)) := by
  intro P
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨D, -, each⟩ := Services.any_staff contents (U := fun _ => True) ⟨none, trivial⟩ (fun other => some ((staff_good f budget other).stand (P := P) files.placementEquiv)) fun _ => trivial
  refine ⟨D, ?_⟩
  rintro plans T alone classes secrets rfl witnesses renews q m k Q short H
  have := plans.faithful
  let G := T.provers plans.contents alone classes
  let admits p l := plans.Fits secrets p (G.scored secrets.1 l)
  have big : most files ≤ 2 ^ 51 := by unfold most; split <;> norm_num
  obtain ⟨other, staff, rfl, of, same, places⟩ := each secrets.1 plans.accepted witnesses plans.admitted (Long.fits_nil plans) (alone default)
  have ⟨_, ⟨_, room⟩, few⟩ := (renews_iff (files.rooms.files 0).schedules (staff.plans 0) budget.links budget.batches (2 ^ 15)).1 (by rw [of.plans]; exact renews)
  let E := roomsStep files.rooms (roomSeal files f)
  have ok p l (a : admits p l) := admitted_of_scored (plans.admitted _ _ _ a)
  have suits := staff_suits (H := G) (secrets := secrets) (Good := plans.Fits secrets) O staff ok fun _ _ => id
  refine ⟨_, rfl, (staff_good f budget other).backs (P := P) files.placementEquiv (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets))
    (leak := staff.tagged.best.tells (src secrets)) (fits' := staff.tagged.Fits (src secrets)) (fits := staff.troupe.Fits (src secrets)) (most := most files)
    (s := fun y => KL.Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank (srcBudget budget) (files.rooms.namesTagged (E.bytes y)) (src secrets))
    (fun _ _ _ y => (KL.Final.Keyed.Proof.fits files.roomsFormed staff ..).2 y) (fun m _ l => KL.Troupe.tells_tagged (C := staff.troupe) _ m.1 m.2 _ l) big short
    (fun y => byKernel% ((staff_links files.roomsFormed other staff same places most_bounds (budget := srcBudget budget) room few k (q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) k (src secrets)).2 (files.rooms.namesTagged (E.bytes y)))) fun h => ?_⟩
  exact byKernel% (keyed_starts (T := staff.tagged.best.dressedTypes) (roomsSides staff E) (roomsLaters staff E) (files.rooms.sealingUnder <| E.bytes ·) (files.rooms.indexingUnder <| E.bytes ·) files.rooms.named E.more budget
    (P := P) files.placementEquiv (H := H) (secrets := secrets) (admits := admits) (relation := staff.provers.relation (src secrets)) (reports := staff.troupe.best.reports (src secrets))
    (y := roomsMade files.rooms (roomSeal files f) h) (fits := staff.troupe.Fits (src secrets)) (fun _ _ _ => rfl) (masked _ _ alone classes secrets) (widest (files := files) secrets.1)
    (fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩) (fun p l a => ⟨(suits p l a).relation, verdicts_at (H := G) V (ok p l a) (Verdicts.fillerFits_of_rooms staff.accepted)⟩)
    (fun p l a => staff_fits_scored of G secrets p l a) (staff_realizes O V of plans.admitted f alone classes secrets h))

attribute [local irreducible] Stand.Backs setBound in
/-- The same for tables that are witnesses for the secrets in use. -/
theorem backed (contents) : let P := files.iopWith f; ∃ D : Option (Stand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize)),
    ∀ (plans : PartialProverDescription files) (T : Tables files) alone classes secrets, plans.contents = contents → T.AreWitnesses plans.contents secrets (plans.Fits secrets) →
    AllowsLinks (files.contents 0).schedules (plans.contents 0) budget.links budget.batches → ∀ q m k, ∀ Q : Trace, Q.length ≤ m → let H := (T.provers plans.contents alone classes).labelled f
      ∃ d ∈ D, d.Backs (H.renewingService budget secrets) (fun _ => H.score secrets.1) (fun move l => move.elim (l = []) (plans.Fits secrets · (H.scored secrets.1 l))) (H.renewingLeak secrets) (Q.lookup ·) k q
        (setBound budget.links (q + m) k + (1 : ℕ) * stuckAt (Q.lookup ·)) := by
  intro P
  obtain ⟨D, each⟩ := all_backed f budget contents
  refine ⟨D, fun plans T alone classes secrets e own renews q m k Q short => ?_⟩
  have := plans.faithful
  have right : Own.Right plans (fun _ : Unit => T) secrets := fun _ => own
  have z := each (Own.narrowed plans fun _ : Unit => T) (Own.filled plans (fun _ => T) ()) alone classes secrets e (Own.filled_all plans (fun _ => T) ()) renews q m k Q short
  dsimp only
  rw [← (Own.patched_framed (Good := Own.Right plans fun _ : Unit => T) (Own.partial_others plans).choose right own alone classes f).renews budget, Own.narrowed_fits right]
  exact byKernel% z

theorem passing (plans : PartialProverDescription files) (T : Tables files) (alone classes secrets) (own : T.AreWitnesses plans.contents secrets (plans.Fits secrets)) :
    let H := (T.provers plans.contents alone classes).labelled f
    Serves.BatchesPass H secrets (plans.Fits secrets) ∧ Serves.RenewalsPass H secrets (plans.Fits secrets) := by
  have := plans.faithful
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  have right : Own.Right plans (fun _ : Unit => T) secrets := fun _ => own
  let D := Own.narrowed plans fun _ : Unit => T
  obtain ⟨staff, of, -⟩ := Witnesses.staff_exists O V ⟨secrets.1⟩ D.accepted (Own.filled_all plans (fun _ => T) ()) D.admitted (Long.fits_nil D) (fun _ => []) (files.placementEquiv (alone default))
  have k := Own.patched_framed (Good := Own.Right plans fun _ : Unit => T) (Own.partial_others plans).choose right own alone classes f
  have z := Under.staff_pass (.framed f) O V of D.admitted alone classes secrets
  rw [Own.narrowed_fits right]
  exact ⟨Steps.pass_of_same k.committers k.online (byKernel% z.1), Core.Serve.again_of_same k.committers k.online (byKernel% z.2)⟩

end Proofs.Extra.Long
