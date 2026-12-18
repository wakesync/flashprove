-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Kernel
import Proofs.Judges.Provers
import Proofs.Prover.Hides
import Proofs.Serves.Renewals

/-! A judge's service, its leaks and what it owes its clients are the implementation's. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical ENNReal Proofs.Blind.Kernel
namespace Proofs.Judges
open Statements Proofs.Prover
variable {J : Judge} {plans : JudgeProverSetup J} {W : (src J).kernel.Witnesses}

theorem scored (w) : Serves.Scored J.iop w := fun x y =>
  have same := wellFormed_class J (c := 0) (by decide) x y
  ⟨fun wf => ⟨same.1 wf, rfl⟩, fun _ v => by cases v.2; exact same.2 v.1⟩

theorem widest (w) : Widest J.iop w := fun _ _ v => nomatch (v.2 : 0 = 20)

theorem masked (plans : JudgeProverSetup J) (placement secrets) : Masked (plans.provers placement) secrets := by
  have count (shape) : (indicesWithin shape).length = (shape.map (· + 1)).prod := by
    induction shape <;> simp [indicesWithin, *]
  have length (shape array) : (bytesOf 16 shape array).length = 16 * (shape.map (· + 1)).prod := by
    simp [bytesOf, littleEndian, count, mul_comm]
  exact fun _ _ _ _ _ _ _ => length ..

theorem good_scored (H : HonestProvers J.iop) (w) {p requests} (a : J.iop.Admitted p requests) : Good J w (H.scored w requests) :=
  (List.length_map _).trans_le a

variable (A : AreTables plans W) (secrets : J.iop.Secrets) {H : HonestProvers J.iop}
local notation "SIDE" h => Source.side (src J) plans.description W (names J h)
local notation "LATER" h => Source.renewals (src J) plans.description W (names J h)
local notation "TYPES" h => KL.Spun.dressedTypes (Source.under (src J) (names J h)) (planned plans)
include A

theorem agrees (h) : Serves.Agrees (P := (J.iop.direct (keys J h)).held) (T := TYPES h) secrets (fun m => ((), m.2)) (fun _ => Good J secrets.1) (SIDE h) (LATER h)
    (secretsEquiv J secrets) (fun mode => (src J).taggedKernel.IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (fun m => W.admits m.1) where
  protocols := (fits J h).same
  some _ := (sane plans).slots
  few _ _ g := g
  admitted _ texts g := (A.admits secrets.1 _).2 (by rwa [Serves.texts_requestsFor])
  valid p _ _ t _ valid := ⟨(relation_iff secrets.1 t.1 t.2).2 valid, fun v right =>
    verdict_of_reading J (reading := ((), v)) valid.1 (KL.Final.Judge.Proof.right (src J) _ _ t.1 t.2 ((), v) right) p.1⟩

theorem suits (p requests) (a : J.iop.Admitted p requests) :
    Suits H secrets (fun _ => Good J secrets.1) ((src J).kernel.relation (weightsOf J secrets.1) ()) J.contents.schedules.slots p requests :=
  ⟨good_scored H _ a, a, (sane plans).slots, rfl, fun t _ => relation_iff secrets.1 t.1 t.2⟩

theorem admits_classed (p requests) (a : J.iop.Admitted p requests) : W.admits () (classed H secrets.1 requests) :=
  (A.admits secrets.1 _).2 ((congrArg (Good J _) (texts_classed H secrets.1 requests)).mpr (good_scored H _ a))

theorem reports_eq (p requests) : (src J).kernel.reports W (secretsEquiv J secrets) () (classed H secrets.1 requests) =
    (List.range (J.iop.maxBatchSize p)).map (J.iop.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests)) := by
  rw [← texts_classed, ← A.verdict]; rfl

variable (placement : J.iop.BatchLayout)
theorem batchesPass : Serves.BatchesPass (plans.provers placement) secrets fun _ => Good J secrets.1 := fun h =>
  Keyed.batchesPass_of_held (T := TYPES h) (named := .refl (Unit × KL.Tag)) (x := secretsEquiv J secrets) (right := fun mode => (src J).taggedKernel.IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (admits := fun m => W.admits m.1)
    (μ := fun _ => ()) (honest := SIDE h) (later := LATER h) (pasting J h) (sealed plans h) (same% (agrees A secrets h)) (same% (realizes A placement secrets h)) (Source.writesFirst (judge := src J) _ plans.accepted A.meets (formed J) _)

abbrev addingAt (J : Judge) (h : Hash) := Keyed.adding (P := J.iop) (sealingAt J (names J h)) (indexingAt J (names J h)) (.refl _) (fun _ => ()) (more J (made J h)) (ruledHash h)

theorem keyed (h) : Keyed.RealizesAt (T := TYPES h) (plans.provers placement) secrets (fun _ => Good J secrets.1) (secretsEquiv J secrets) (addingAt J h) (SIDE h).toStrategies (SIDE h).sample h :=
  Keyed.realizes_of_held (T := TYPES h) (named := .refl (Unit × KL.Tag)) (x := secretsEquiv J secrets) (right := fun mode => (src J).taggedKernel.IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (admits := fun m => W.admits m.1)
    (μ := fun _ => ()) (honest := SIDE h) (later := LATER h) (pasting J h) (sealed plans h) (same% (agrees A secrets h)) (same% (realizes A placement secrets h)) (Source.writesFirst (judge := src J) _ plans.accepted A.meets (formed J) _)

variable (links : KL.Klv.honestLinks J.contents.schedules plans.description)
include links

theorem renewalsPass : Serves.RenewalsPass (plans.provers placement) secrets fun _ => Good J secrets.1 := fun h =>
  Keyed.renewalsPass_of_held (T := TYPES h) (named := .refl (Unit × KL.Tag)) (x := secretsEquiv J secrets) (right := fun mode => (src J).taggedKernel.IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (admits := fun m => W.admits m.1)
    (μ := fun _ => ()) (honest := SIDE h) (later := LATER h) (pasting J h) (sealed plans h) (same% (agrees A secrets h)) (same% (realizesLinks A placement secrets h links)) (Source.writesAfter (judge := src J) _ plans.accepted A.meets (formed J) links _)

theorem keyedLinks (h) : Keyed.RealizesLinksAt (T := TYPES h) (plans.provers placement) secrets (fun _ => Good J secrets.1) (secretsEquiv J secrets) (addingAt J h) (SIDE h).toStrategies (SIDE h).sample (LATER h) h :=
  Keyed.realizesLinks_of_held (T := TYPES h) (named := .refl (Unit × KL.Tag)) (x := secretsEquiv J secrets) (right := fun mode => (src J).taggedKernel.IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (admits := fun m => W.admits m.1)
    (μ := fun _ => ()) (honest := SIDE h) (later := LATER h) (pasting J h) (sealed plans h) (same% (agrees A secrets h)) (same% (realizesLinks A placement secrets h links))
    (Source.writesFirst (judge := src J) _ plans.accepted A.meets (formed J) _) (Source.writesAfter (judge := src J) _ plans.accepted A.meets (formed J) links _)

theorem servesTurns (budget t) (asks := 2 ^ 64) : let H := plans.provers placement
    HoldsInEveryRun (H.renewingService budget secrets) { H.renewingLimits t with asks } (H.ServesTurns budget secrets) :=
  Serves.renewing_holds (scored _) (batchesPass A secrets placement) (renewalsPass A secrets placement links) fun p _ a => good_scored _ _ (p := p) a

end Proofs.Judges
