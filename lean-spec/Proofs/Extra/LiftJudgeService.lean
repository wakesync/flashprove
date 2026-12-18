-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftJudgeProvers

/-! A judge's batches pass and are the implementation's, under any labels. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical ENNReal Proofs.Blind.Kernel
namespace Proofs.Judges.Framed
open Statements Proofs.Prover
variable {J : Judge} {plans : JudgeProverSetup J} {W : (src J).kernel.Witnesses}
variable (A : AreTables plans W) (secrets : J.iop.Secrets) (F : Frames J)
local notation "SIDE" h => Source.side (src J) plans.description W (names F h) (front F)
local notation "LATER" h => Source.renewals (src J) plans.description W (names F h) (front F)
local notation "TYPES" h => KL.Spun.dressedTypes (Source.under (src J) (names F h) (front F)) (planned plans)
include A

theorem agrees (h) : Serves.Agrees (P := ((iop F).direct (keys F h)).held) (T := TYPES h) secrets (fun m => ((), m.2)) (fun _ => Good J secrets.1) (SIDE h) (LATER h)
    (secretsEquiv J secrets) (fun mode => (Source.tagged (src J) (front F)).IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (fun m => W.admits m.1) where
  protocols := (fits F h).same
  some _ := (sane plans).slots
  few _ _ g := g
  admitted _ texts g := (A.admits secrets.1 _).2 (by rwa [Serves.texts_requestsFor])
  valid p _ _ t _ valid := ⟨(relation_iff secrets.1 t.1 t.2).2 valid, fun v right =>
    verdict_of_reading J (reading := ((), v)) valid.1 (KL.Final.Judge.Proof.right (src J) _ _ t.1 t.2 ((), v) right) p.1⟩

variable (placement : J.iop.BatchLayout) (c : ClientRequest → List ℕ)
theorem batchesPass : Serves.BatchesPass (provers F (plans.provers placement) c) secrets fun _ => Good J secrets.1 := fun h =>
  Keyed.batchesPass_of_held (T := TYPES h) (named := .refl (Unit × KL.Tag)) (x := secretsEquiv J secrets) (right := fun mode => (Source.tagged (src J) (front F)).IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (admits := fun m => W.admits m.1)
    (μ := fun _ => ()) (honest := SIDE h) (later := LATER h) (pasting F h) (sealed F plans h) (same% (agrees A secrets F h)) (same% (realizes A placement secrets F c h)) (Source.writesFirst (judge := src J) _ _ plans.accepted A.meets (formed J) _)

omit A in
abbrev addingAt (h : Hash) := Keyed.adding (P := iop F) (sealingAt F (names F h)) (indexingAt F (names F h)) (.refl _) (fun _ => ()) (more F (made F h)) (ruledHash h)

variable (links : KL.Klv.honestLinks J.contents.schedules plans.description)
include links

theorem renewalsPass : Serves.RenewalsPass (provers F (plans.provers placement) c) secrets fun _ => Good J secrets.1 := fun h =>
  Keyed.renewalsPass_of_held (T := TYPES h) (named := .refl (Unit × KL.Tag)) (x := secretsEquiv J secrets) (right := fun mode => (Source.tagged (src J) (front F)).IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (admits := fun m => W.admits m.1)
    (μ := fun _ => ()) (honest := SIDE h) (later := LATER h) (pasting F h) (sealed F plans h) (same% (agrees A secrets F h)) (same% (realizesLinks A placement secrets F c h links)) (Source.writesAfter (judge := src J) _ _ plans.accepted A.meets (formed J) links _)

theorem keyedLinks (h) : Keyed.RealizesLinksAt (T := TYPES h) (provers F (plans.provers placement) c) secrets (fun _ => Good J secrets.1) (secretsEquiv J secrets) (addingAt F h) (SIDE h).toStrategies (SIDE h).sample (LATER h) h :=
  Keyed.realizesLinks_of_held (T := TYPES h) (named := .refl (Unit × KL.Tag)) (x := secretsEquiv J secrets) (right := fun mode => (Source.tagged (src J) (front F)).IsRight mode (secretsEquiv J secrets).1.1 (secretsEquiv J secrets).2.1) (admits := fun m => W.admits m.1)
    (μ := fun _ => ()) (honest := SIDE h) (later := LATER h) (pasting F h) (sealed F plans h) (same% (agrees A secrets F h)) (same% (realizesLinks A placement secrets F c h links))
    (Source.writesFirst (judge := src J) _ _ plans.accepted A.meets (formed J) _) (Source.writesAfter (judge := src J) _ _ plans.accepted A.meets (formed J) links _)

theorem servesTurns (budget t) (asks := 2 ^ 64) : let H := provers F (plans.provers placement) (plans.provers placement).scoresToTry
    HoldsInEveryRun (H.renewingService budget secrets) { H.renewingLimits t with asks } (H.ServesTurns budget secrets) :=
  Serves.renewing_holds (same% (scored secrets.1)) (batchesPass A secrets F placement _) (renewalsPass A secrets F placement _ links) fun p _ a => same% (good_scored (plans.provers placement) secrets.1 (p := p) a)

end Proofs.Judges.Framed
