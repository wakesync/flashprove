-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Judge
import Proofs.Core.HandHides
import Proofs.Core.Serve
import Proofs.Extra.LiftJudgeService
import Proofs.Judges.Picked

/-! A judge's service hides after any earlier queries, and its batches pass, under any labels. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal Proofs.Blind.Kernel
namespace Proofs.Judges.Framed
section
open KL KL.Klv KL.Final KL.Spun FlashProve FlashProve.Compiler VerifiableInference Proofs.Judges.Framed.Source Proofs.Blind.Sharp
variable {judge : Final.Judge} (formed : judge.FormedOnce)
include formed
attribute [local irreducible] Both in
theorem linked {X : Scrolls} {W₀ W : judge.kernel.Witnesses} (ok : judge.Planned X) (m₀ : judge.kernel.Meets (X.plans judge.schedules.pair) W₀) (m : judge.kernel.Meets (X.plans judge.schedules.pair) W)
    {budget : LinkBudget} (more : honestLinks judge.schedules X) (room : budget.links * Scrolls.reads judge.schedules.pair ≤ X.spare judge.schedules.pair) (each : budget.batches ≤ X.serves judge.schedules.pair) (k q parts y n) (x : (under judge y n).Secrets) :
    Both (fun T => ((side judge X W₀ y n).linkingSimulator (renewals judge X W₀ y n) T).within budget) (((side judge X W y n).linkingService (renewals judge X W y n) x).within budget)
      (leakWithLinks ((under judge y n).tells (tables W y n) x)) (Limits.withLinks ⟨(tables W y n).admits, k, q, parts⟩) (linkBound budget.links k · (tier judge.schedules.pair)) := by
  have h := Judges.Source.plans_honest ok
  obtain ⟨-, -, -, u, v, -⟩ := honest_plain (S := judge.kernel) h rfl rfl rfl
  have big : judge.kernel.forest ≤ 2 ^ 26 := (Nat.add_le_add_right (Nat.add_le_add u v) 2).trans (by norm_num)
  obtain ⟨⟨-, links, hopes, -, r, r'⟩, -⟩ := links_plain (S := judge.kernel) h more rfl rfl rfl each 0 0
  have u' : judge.schedules.pair.atLink.widest ≤ 2 ^ 24 := by
    simp only [honestLinks, Bool.and_eq_true, decide_eq_true_eq] at more
    exact more.2.2.2.1
  have p := planned_under y n ok m formed.1
  have z := spun_links (S := under judge y n) ((), someTag) ⟨(under_ok y n formed.1).1, (under_ok y n formed.1).2.1, p.sizes.1, p.plans, PairLinks.passes_named _ _ links, ⟨_, _, _, p.hopes, Spun.hopes_named hopes y, p.overflow, r, r'⟩, big,
      (Nat.add_le_add_right (Nat.add_le_add u' v) 2).trans (by norm_num)⟩ (planned_under y n ok m₀ formed.1).meets p.meets budget room k q parts x
  have bound q := (links_plain (S := judge.kernel) h more rfl rfl rfl each k q).2
  exact same% (z.mono bound)
end

open Statements Proofs.Prover Proofs.Core.At Proofs.Core.Shared Proofs.Core.Hand Proofs.Serves Proofs.Own
variable {J : Judge} (F : Frames J) (X : KL.Klv.Scrolls) (budget : ChosenProofBound)

abbrev types := KL.Spun.dressedTypes (Source.under (src J) (base F) (front F)) (X.plans J.contents.schedules.pair)
abbrev firsts (m : KL.Stamps) : type_of% ((Source.under (src J) (base F) (front F)).firstAt (X.plans (src J).schedules.pair)) := (Source.under (src J) (stamped F m) (front F)).firstAt (X.plans (src J).schedules.pair)
abbrev Reels (_ : (types F X).Mode) := KL.Guarded.Reel (Source.under (src J) (base F) (front F)) (X.plans (src J).schedules.pair) × FlashProve.Compiler.Salts
abbrev sideAt (W : (src J).kernel.Witnesses) (m : KL.Stamps) : FlashProve.Compiler.Honest (T := types F X) (firsts F X m) (src J).kernel.Secrets (Reels F X) ℕ := Source.side (src J) X W (stamped F m) (front F)
abbrev laterAt (W : (src J).kernel.Witnesses) (m : KL.Stamps) : FlashProve.Compiler.LinkStrategies (T := types F X) (firsts F X m) (src J).kernel.Secrets (Reels F X) := Source.renewals (src J) X W (stamped F m) (front F)

theorem good (W) (v : J.contents.schedules.slots ≤ 2 ^ 24) : Core.Shared.Good (T := types F X) (protocol := firsts F X) (sideAt F X W) (laterAt F X W) (sealingAt F <| stamped F ·) (indexingAt F <| stamped F ·) (.refl _) (more F) (outer F).make budget := by
  have c := KL.Says.Judging.checked (src J).accepted
  have brief := KL.Spun.cheapOnce (base F) (front F) F.indexFrame F.onceFrame (formedOnce J).2.1 c.1.passes c.2.1
  have k y r m : let h := Source.side (src J) X W y (front F); FlashProve.Compiler.Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
    KL.Final.Afterwards.seated _ (by exact fun _ => trivial) (v.trans (by norm_num)) _ r
  exact ⟨fun _ => few (formedOnce J) .., fun _ _ _ _ => KL.Final.Keyed.Proof.blind_then (KL.Final.Keyed.Proof.blind_then (pasteAsks (formedOnce J) ..)),
    fun y => Blind.Sharp.pasting_cheap (brief.2 y), VerifiableInference.ManyProofsKit.qb_mono (by norm_num) brief.1, fun y => ⟨fun _ => v, fun r m => ⟨k (stamped F y) r m, fun _ => k (stamped F y) _ m⟩⟩⟩

attribute [local irreducible] Stand.Backs setBound KL.Klv.linkBound in
theorem backed : let P := iop F; ∃ D : Option (Stand (Option P.BatchLayout) ProofStrings (Option.map P.maxBatchSize)), ∀ (plans : JudgeProverSetup J) p c secrets, plans.description = X → plans.AllWitnesses →
    AllowsLinks J.contents.schedules X budget.links budget.batches → ∀ q m k, ∀ Q : Trace, Q.length ≤ m → let H := provers F (plans.provers p) c
      ∃ d ∈ D, d.Backs (H.renewingService budget secrets) (fun _ => H.score secrets.1) (fun move l => move.elim (l = []) (P.Admitted · l)) (H.renewingLeak secrets) (Q.lookup ·) k q
        (setBound budget.links (q + m) k + (1 : ℕ) * stuckAt (Q.lookup ·)) := by
  intro P
  by_cases some : J.contents.schedules.slots ≤ 2 ^ 24 ∧ ∃ W₀, (src J).kernel.Meets (X.plans J.contents.schedules.pair) W₀; swap
  · refine ⟨none, ?_⟩
    rintro plans - - - rfl w
    exact (some ⟨Blind.OfJudge.few_slots plans, (tables_exist plans w).imp fun _ A => A.meets⟩).elim
  obtain ⟨v, W₀, m₀⟩ := some
  refine ⟨.some ((good F X budget W₀ v).stand (P := P) fun _ => ()), ?_⟩
  rintro plans p c secrets rfl w allowed q m k Q short H
  obtain ⟨W, A⟩ := tables_exist plans w
  have r := (Counts.renews_eq ..).1 allowed
  let K := (src J).kernel; let x := secretsEquiv J secrets
  let H₀ : HonestProvers J.iop := { plans.provers p with scoresToTry := c }
  have big : KL.Klv.tier J.contents.schedules.pair ≤ 2 ^ 51 := by unfold KL.Klv.tier; split <;> norm_num
  refine ⟨_, rfl, (good F _ budget W₀ v).backs (P := P) (fun _ => ()) (relation := fun _ => K.relation x.1 ()) (reports := K.reports W x)
    (leak := fun b => K.tells W x ⟨b.mode.1, b.members⟩) (fits := W.admits) (fits' := (W.admits ·.1))
    (s := fun y => ((sideAt F plans.description W y).linkingService (laterAt F plans.description W y) x).within (srcBudget budget)) (fun _ _ _ => id) (fun _ _ _ => rfl) big short
    (fun y => byKernel% (linked (formedOnce J) plans.accepted m₀ A.meets (budget := srcBudget budget) r.1 r.2.1.2 r.2.2 k (q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) k (stamped F y) (front F) x)) fun h => ?_⟩
  exact byKernel% (keyed_starts (T := types F plans.description) (protocol := firsts F plans.description) (sideAt F plans.description W) (laterAt F plans.description W) (sealingAt F <| stamped F ·) (indexingAt F <| stamped F ·) (.refl _) (more F) budget
    (P := P) (fun _ => ()) (H := H) (secrets := secrets) (admits := P.Admitted) (relation := fun _ => K.relation x.1 ()) (reports := K.reports W x)
    (x := x) (Fits := fun _ => Good J secrets.1) (h := h) (y := made F h) (fits := W.admits) (fun _ _ _ => rfl) (byKernel% (masked plans p secrets)) (byKernel% (widest secrets.1))
    (fun p l a _ => have k := suits (H := H₀) A secrets p l a; ⟨byKernel% k.1, k.2, k.3, byKernel% k.4, byKernel% k.5⟩)
    (fun p l a => ⟨byKernel% (suits (H := H₀) A secrets p l a).relation, byKernel% (reports_eq (H := H₀) A secrets p l)⟩)
    (fun p l a => byKernel% (admits_classed (H := H₀) A secrets p l a)) (byKernel% (keyedLinks A secrets F p c r.1 h)))

theorem total_same (plans : JudgeProverSetup J) (p c) {s} (own : plans.HaveWitnesses s) : let H' := provers F ((totalJudge plans).provers p) c
    Same (provers F (plans.provers p) c) H'.both H'.onlineProver s :=
  have k := patchedJudge_same (Proved.judgeWitnessesExist J plans).2.1.choose own p
  same (funext₂ fun ρ ρ' => congrArg (fun c : Committer J.iop.weights × Committer J.iop.safeguard =>
    (({ c.1 with }, { c.2 with }) : Committer (iop F).weights × Committer (iop F).safeguard)) (congrFun₂ k.committers ρ ρ')) k.online

/-- The claim, for a protocol and provers that are the judge's. -/
def FrontHides (P : HolographicProtocol) (own : P.Secrets → J.iop.Secrets) (under : HonestProvers J.iop → HonestProvers P) : Prop :=
  AllowsLinks J.contents.schedules X budget.links budget.batches → ∀ {Keys K Y W Pf : Type} (G : Front (Option P.BatchLayout) ProofStrings K Y W Pf),
    ∃ S : StatefulSimulator Keys K Y Pf, ∀ (plans : JudgeProverSetup J) p c, plans.description = X → let H := under { plans.provers p with scoresToTry := c }
    ∀ Secrets State start prove Admits (secrets : Secrets → P.Secrets) (index : DeterministicAlgorithm (Option Keys)) N, let Z : StatefulProver Keys K Y Pf := ⟨Secrets, W, State, start, prove, Admits⟩
      (∀ z, plans.HaveWitnesses (own (secrets z))) →
      (∀ z h keys k, index.evaluate h = some keys → Front.Acts (Z := Z) G (H.renewingService budget (secrets z)) z keys (min k N) h) →
      (∀ z l y u, Admits z l y u → (G.mode y).elim ((G.batch y u).members.map (·.1) = []) (P.Admitted · ((G.batch y u).members.map (·.1))) ∧
        G.Serves (fun _ => H.score (secrets z).1) (Option.map P.maxBatchSize) (H.renewingLeak (secrets z)) y u) →
      HidesAfter Z S 1 index N fun n m k => handBound budget.links n m (min k N)

attribute [local irreducible] Stand.Backs in
theorem framed_hides : FrontHides X budget (iop F) id fun H => provers F H H.scoresToTry := by
  intro allowed Keys K Y W Pf G
  obtain ⟨D, backs⟩ := backed F X budget
  refine ⟨D.elim ⟨Unit, fun _ => pure (G.key default .empty, ()), fun _ _ => none, fun _ _ => pure (G.out (.empty, [], []), ())⟩ (G.simulator Keys), ?_⟩
  intro plans p c same H _ _ _ _ _ secrets index N Z held acts fair n m k session keys Q short made
  let z := secrets session.secrets
  have e : (provers F ((totalJudge plans).provers p) c).renewingService budget z = H.renewingService budget z := (total_same F plans p c (held _)).renews budget
  obtain ⟨d, ⟨⟩, near⟩ := backs (totalJudge plans) p c z same (totalJudge_all _) allowed (n + min k N) m (min k N) Q short
  rw [e] at near
  exact (Front.hides (Z := Z) G d (score := fun _ => H.score z.1) (admits := fun move l => move.elim (l = []) ((iop F).Admitted · l)) (leak := H.renewingLeak z) (byKernel% near) session keys le_rfl le_rfl (fun f => acts _ _ _ _ (made f)) (fair _)).mono (add_right_comm ..).le

/-- Batches pass, before and after renewals. -/
def Passes (P : HolographicProtocol) (own : P.Secrets → J.iop.Secrets) (under : HonestProvers J.iop → HonestProvers P) : Prop :=
  ∀ (plans : JudgeProverSetup J) p c z, plans.HaveWitnesses (own z) → let H := under { plans.provers p with scoresToTry := c }
    BatchesPass H z (admittedTexts P.Admitted) ∧ (KL.Klv.honestLinks J.contents.schedules plans.description → RenewalsPass H z (admittedTexts P.Admitted)) ∧ ∃ p, P.Admitted p [] ∧ 0 < P.maxBatchSize p

theorem framed_pass : Passes (iop F) id fun H => provers F H H.scoresToTry := fun plans p c z own => by
  obtain ⟨W, A⟩ := tables_exist _ (totalJudge_all plans)
  have k := total_same F plans p c own
  have e : admittedTexts (iop F).Admitted = fun _ => Good J z.1 := funext₂ fun _ _ => congrArg (· ≤ _) (List.length_map _)
  rw [e]
  exact ⟨Steps.pass_of_same k.committers k.online (batchesPass A z F p c), fun links => Core.Serve.again_of_same k.committers k.online (renewalsPass A z F p c links), p, Nat.zero_le _, (sane plans).slots⟩

omit F
variable (J)
theorem judge_front_hides : FrontHides X budget J.iop id id := byKernel% (framed_hides (ownFrames J) X budget)
theorem judge_front_hides_under (x : DomainSeparators) : FrontHides X budget (J.iop.under x) id (·.under x) := byKernel% (framed_hides (labelled J x) X budget)
theorem judge_pass : Passes J.iop id id := byKernel% (framed_pass (ownFrames J))
theorem judge_pass_under (x : DomainSeparators) : Passes (J.iop.under x) id (·.under x) := byKernel% (framed_pass (labelled J x))

end Proofs.Judges.Framed
