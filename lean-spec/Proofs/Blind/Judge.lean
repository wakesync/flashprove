-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.JudgeSource
import Proofs.Framing.Opens
import Proofs.Goals.JudgeKeys
import Proofs.Joint.Bits
import Proofs.Judges.Service
import Proofs.Keys.Judge
import Proofs.Own.Extend

/-! One simulator for a judge, whatever its tables. -/

set_option exponentiation.threshold 400
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
noncomputable section
open scoped Classical ENNReal
open Statements Proofs Proofs.Judges
namespace Proofs.Blind.OfJudge
open Proofs.Prover (hides_plain hides_links couples_plain couples_links plainSimulator linkSimulator srcBudget)

variable {J : Judge} {plans : JudgeProverSetup J} {W₀ W : (src J).kernel.Witnesses}

theorem copy_error {k} (few : k ≤ 2 ^ 15) : Prover.keyedBound 0 k (2 ^ 64 + k) (KL.Klv.tier J.contents.schedules.pair) ≤ J.zeroKnowledgeError := by
  have : KL.Klv.tier J.contents.schedules.pair = 2 ^ 48 ∨ KL.Klv.tier J.contents.schedules.pair = 2 ^ 51 := by unfold KL.Klv.tier; split <;> simp
  rw [Judge.zeroKnowledgeError, show queryBound J.contents.schedules = KL.Klv.tier J.contents.schedules.pair from rfl]
  rcases this with e | e <;> rw [e] <;> [rw [if_pos rfl]; rw [if_neg (by norm_num)]] <;>
  · simp only [Prover.keyedBound, KL.Klv.linkBound]
    grw [few]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    norm_num

theorem hides (m₀ : (src J).kernel.Meets (planned plans) W₀) (A : AreTables plans W) (placement secrets) :
    let H := plans.provers placement
    ZeroKnowledgeBy (plainSimulator (P := J.iop) (fun _ => ()) (plainSim (src J) plans.description W₀)) (H.service secrets)
      (H.leakWithBits secrets) H.limits J.zeroKnowledgeError := by
  intro H
  have few : finalReplyCount H ≤ min (plans.description.serves (src J).schedules.pair) (2 ^ 15) := by
    rw [finalReplyCount, show H.onlineRunsPerCopy = batchesPerCopy J.contents.schedules plans.description from rfl, Counts.serves_eq]
  have z := service_cross (judge := src J) (X := plans.description) (W := W) plans.accepted m₀ A.meets (formedOnce J) (le_min_iff.1 few).1 (2 ^ 64 + finalReplyCount H) (2 ^ 64) (secretsEquiv J secrets)
  rw [Nat.add_zero] at z
  have c h := couples_plain (T := KL.Spun.dressedTypes (Source.under (src J) (names J h)) (planned plans)) (H := H) (named := .refl _) (μ := fun _ => ()) (honest := Source.side (src J) plans.description W (names J h))
    (fun _ _ _ => rfl) (keyed A secrets placement h) (limits := ⟨J.iop.Admitted, finalReplyCount H, 2 ^ 64, 2 ^ 64⟩) fun p l a _ => byKernel% (suits (H := H) A secrets p l a)
  have := hides_plain (H := H) (μ := fun _ => ()) (admits := J.iop.Admitted) (relation := fun _ => (src J).kernel.relation (weightsOf J secrets.1) ()) (reports := (src J).kernel.reports W (secretsEquiv J secrets)) (admits' := W.admits)
    (fun p l a => (suits (H := H) A secrets p l a).relation) (fun p l _ => reports_eq A secrets p l) (widest _) (admits_classed A secrets) (batches := finalReplyCount H) (queries := 2 ^ 64) (bitChecks := 2 ^ 64)
    (ε := Prover.keyedBound 0 (finalReplyCount H) (2 ^ 64 + finalReplyCount H) (KL.Klv.tier J.contents.schedules.pair)) (law (src J))
    (s := fun y => (((Source.side (src J) plans.description W ((src J).stamped y)).service (secretsEquiv J secrets)).recast
      (Prover.adds (sealAt (src J) y) (indexAt (src J) y) (.refl _) (moreAt (src J) y))).underRule FlashProve.Compiler.endRule)
    (fun h => byKernel% (c h)) (sim := plainSim (src J) plans.description W₀) (byKernel% z)
  exact Keys.hides_mono this (copy_error (le_min_iff.1 few).2)

theorem hides_renewing (m₀ : (src J).kernel.Meets (planned plans) W₀) (A : AreTables plans W) (placement secrets) {budget : ChosenProofBound}
    (renews : AllowsLinks J.contents.schedules plans.description budget.links budget.batches) (t : StepCount) :
    let H := plans.provers placement
    ZeroKnowledgeBy (linkSimulator (P := J.iop) (fun _ => ()) (linkSim (src J) plans.description W₀ (srcBudget budget)))
      (H.renewingService budget secrets) (H.renewingLeak secrets) (H.renewingLimits t) (renewalError t (queryBound J.contents.schedules)) := by
  have r := (Counts.renews_eq ..).1 renews
  have z := renewals_cross (judge := src J) (X := plans.description) (W := W) (budget := srcBudget budget) plans.accepted m₀ A.meets (formedOnce J)
    r.1 r.2.1.2 r.2.2 t (2 ^ 64 + t) (2 ^ 64) (secretsEquiv J secrets)
  rw [Nat.add_zero] at z
  let H := plans.provers placement
  have c h := couples_links (T := KL.Spun.dressedTypes (Source.under (src J) (names J h)) (planned plans)) (H := H) (named := .refl _) (μ := fun _ => ()) (honest := Source.side (src J) plans.description W (names J h))
    (later := Source.renewals (src J) plans.description W (names J h)) (fun _ _ _ => rfl) (masked plans placement secrets) (keyedLinks A secrets placement r.1 h) budget
    (limits := ⟨fun move requests => move.elim (requests = []) (J.iop.Admitted · requests), t, 2 ^ 64, 2 ^ 64⟩) fun p l a _ => byKernel% (suits (H := H) A secrets p l a)
  have := hides_links (H := H) (μ := fun _ => ()) (admits := J.iop.Admitted) (relation := fun _ => (src J).kernel.relation (weightsOf J secrets.1) ()) (reports := (src J).kernel.reports W (secretsEquiv J secrets)) (admits' := W.admits)
    (fun p l a => (suits (H := H) A secrets p l a).relation) (fun p l _ => reports_eq A secrets p l) (widest _) (admits_classed A secrets) (batches := t) (queries := 2 ^ 64) (bitChecks := 2 ^ 64)
    (ε := Prover.keyedBound budget.links t (2 ^ 64 + t) (KL.Klv.tier J.contents.schedules.pair)) (law (src J)) (budget := budget)
    (s := fun y => ((((Source.side (src J) plans.description W ((src J).stamped y)).linkingService (Source.renewals (src J) plans.description W ((src J).stamped y)) (secretsEquiv J secrets)).within (srcBudget budget)).recast
      (Prover.addsLinked (sealAt (src J) y) (indexAt (src J) y) (.refl _) (moreAt (src J) y))).underRule FlashProve.Compiler.endRule)
    (fun h => byKernel% (c h)) (sim := linkSim (src J) plans.description W₀ (srcBudget budget)) (byKernel% z)
  refine Keys.hides_mono this (le_self_add.trans ((Late.renewal_bound t r.2.1.1 (by unfold KL.Klv.tier; split <;> simp) (by have := t.2.2; omega)).trans_eq ?_))
  rfl

theorem few_slots (plans : JudgeProverSetup J) : J.parameters.slots ≤ 2 ^ 24 := by
  have few {J : KL.Says.Judging} {T L a b proofs X most} (ok : J.planned T L a b proofs X most) : T.slots ≤ 2 ^ 24 :=
    (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).2).2.2.2.2.1
  have ok := plans.accepted
  dsimp only at ok
  exact few ok

open KL.Final FlashProve.Compiler Proofs.Framing in
theorem good {judge : KL.Final.Judge} (formed : judge.FormedOnce) (few : judge.schedules.slots ≤ 2 ^ 24) (X W₀) : PlainGood (plainSim judge X W₀) ∧ ∀ budget, LinkGood (linkSim judge X W₀ budget) :=
  have seated y r m : let h := Source.side judge X W₀ y; Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
    Afterwards.seated _ (by exact fun _ => trivial) (few.trans (by norm_num)) _ r
  have blind m : Keyed.Proof.Blind ((sealAt judge m).recast (indexAt judge m) (.refl (Unit × KL.Tag)) ℕ) :=
    fun _ _ _ => Keyed.Proof.blind_then (Keyed.Proof.blind_then (Judge.Proof.pasteAsksAt formed ..))
  ⟨good_adds blind (.after fun x T => .intro (.begun (Later.alone_good _ (seated (judge.stamped x)))) (Bits.alone (Source.side judge X W₀ (judge.stamped x)) (fun _ => few) T) (.begun (.alone _))),
    fun budget => good_linked blind (.after fun x T => .intro (Afterwards.tabled_good (Afterwards.node (Source.side judge X W₀ (judge.stamped x)) (Source.renewals judge X W₀ (judge.stamped x)) budget)
      (fun r m => ⟨seated _ r m, fun _ => seated _ _ m⟩) T) (Bits.linked (Source.side judge X W₀ (judge.stamped x)) _ T budget fun _ => few) Bits.Proof.fitsTabled)⟩

/-- The simulator runs any tables for the plans. If there are none, nothing is claimed of it. -/
theorem of_any_tables {I : Interface} {A B : Type} (published : I.Published) (file : I.BatchString) (package : I.Package) (X : KL.Klv.Scrolls)
    {Q : ServiceSimulator I A B → JudgeProverSetup J → Prop} (S : (src J).kernel.Witnesses → ServiceSimulator I A B)
    (h : ∀ (plans : JudgeProverSetup J) W₀ W, plans.description = X → (src J).kernel.Meets (X.plans J.contents.schedules.pair) W₀ → AreTables plans W →
      Q (S W₀) plans) :
    ∃ simulator, ∀ plans : JudgeProverSetup J, plans.description = X → plans.AllWitnesses → Q simulator plans := by
  by_cases some : ∃ W₀, (src J).kernel.Meets (X.plans J.contents.schedules.pair) W₀
  · obtain ⟨W₀, m₀⟩ := some
    exact ⟨S W₀, fun plans e w => (tables_exist plans w).elim fun W A => h plans W₀ W e m₀ A⟩
  refine ⟨⟨Unit, fun _ => PMF.pure (default, published, ()), fun _ _ => PMF.pure default,
    fun _ _ _ _ => PMF.pure (file, fun _ => package, ()), fun _ _ _ _ => PMF.pure (none, ())⟩, ?_⟩
  rintro plans rfl w
  exact (some ((tables_exist plans w).imp fun _ A => A.meets)).elim

theorem serves (J : Judge) (X) : ∃ simulator, ∀ plans : JudgeProverSetup J, plans.description = X → plans.AllWitnesses → Bits.UsualBits simulator ∧ ∀ placement secrets,
    let H := plans.provers placement
    HoldsInEveryRun (H.service secrets) H.limits (H.ServesClients secrets) ∧ HoldsInEveryRun (H.service secrets) H.limits (H.ServesOpenings secrets) ∧
      ZeroKnowledgeBy simulator (H.service secrets) (H.leakWithBits secrets) H.limits J.zeroKnowledgeError := by
  refine of_any_tables (I := J.iop.interface) ProofStrings.empty ({}, []) ProofStrings.empty X
    (fun W₀ => plainSimulator (P := J.iop) (fun _ => ()) (plainSim (src J) X W₀)) ?_
  rintro plans W₀ W rfl m₀ A
  refine ⟨Framing.plain_opens _ (good (formedOnce J) (few_slots plans) plans.description W₀).1, fun placement secrets => and_assoc.1 ⟨?_, hides m₀ A placement secrets⟩⟩
  exact Serves.service_holds (scored _) (batchesPass A secrets placement) fun p _ => good_scored _ _ (p := p)

theorem renews (J : Judge) (X) (budget : ChosenProofBound) : ∃ simulator, ∀ plans : JudgeProverSetup J, plans.description = X → plans.AllWitnesses →
    AllowsLinks J.contents.schedules X budget.links budget.batches → Bits.UsualBits simulator ∧ ∀ placement secrets (t : StepCount),
    let H := plans.provers placement
    HoldsInEveryRun (H.renewingService budget secrets) (H.renewingLimits t) (H.ServesTurns budget secrets) ∧
      ZeroKnowledgeBy simulator (H.renewingService budget secrets) (H.renewingLeak secrets) (H.renewingLimits t) (renewalError t (queryBound J.contents.schedules)) := by
  refine of_any_tables (I := J.iop.interface.withRenewals) ProofStrings.empty none none X (fun W₀ => linkSimulator (P := J.iop) (fun _ => ())
    (linkSim (src J) X W₀ (srcBudget budget))) ?_
  rintro plans W₀ W rfl m₀ A allowed
  exact ⟨Framing.link_opens _ ((good (formedOnce J) (few_slots plans) plans.description W₀).2 (srcBudget budget)), fun placement secrets t => ⟨servesTurns A secrets placement ((Counts.renews_eq ..).1 allowed).1 budget t, hides_renewing m₀ A placement secrets allowed t⟩⟩

theorem undrawn {I : Interface} {A B : Type} {n : ℕ} {S : ServiceSimulator I A B} {Z leak limits e}
    (h : ZeroKnowledgeBy (Keys.drawnSimulator fun _ : Fin (n + 1) => S) Z leak limits e) : ZeroKnowledgeBy S Z leak limits e := fun run => by
  simpa only [Keys.drawn_ideal, PMF.bind_const] using h run

end Proofs.Blind.OfJudge
open Proofs Proofs.Blind Proofs.Keys

