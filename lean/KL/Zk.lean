-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Zk.lean: the compiled service of an accepted function is zero knowledge by one simulator, complete, secure, and a commit-and-prove argument. -/
import KL.ZkForm
import KL.ZkLift
import KL.ZkNear
import KL.Complete
import KL.WorkRule
set_option linter.unusedSectionVars false
namespace KL.System
open FlashProve FlashProve.Compiler VerifiableInference
open Counted
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {S : System p} {H : Plans} {W : Witness S} (first : S.Mode) {ε : ℝ≥0∞} (batches queries : ℕ) {round all : ℚ≥0}

theorem Total.few (total : S.Total H W) (mode requests) (ok : W.admits mode requests) : requests.length ≤ S.slots := ((total W.blank).2.2 mode requests (.inl ok)).1

/-! ## The premises of the compiler's theorems -/

theorem serviceHides (yes : S.accepts) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W) (rare : S.Rare H W unit id first true ε) :
    Nonempty ((S.serviceLaws H W first).honest.Hides S.leak W.admits H.opens H.serves H.spare ε) :=
  let ⟨h⟩ := S.hides_of_rare H W unit id first yes plans (fun w => (total w).1) total.few (S.rare_of_hopes H W unit id first yes plans one total rare)
  ⟨hides_salted _ _ _ _ h⟩
theorem serviceForm (yes : S.accepts) (small : S.small) : (S.core H W first).Form W.admits S.proverSizes :=
  form_salted _ _ _ _ (S.formSmall H W unit id first yes small _) (S.formWithin H W unit id first yes)
theorem serviceComplete (yes : S.accepts) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W) (w : S.Weights) :
    (S.serviceProvers H W).Complete (S.claims H W batches queries) () w fun _ _ _ => True := fun mode sent ok drawn tape => by
  obtain ⟨-, -, batch, seated⟩ := S.complete H W unit id mode yes plans one total w mode drawn.1 tape.1 sent ok
  have e : sent.map ((S.claims H W batches queries).claimed () w mode) = sent := List.map_id _
  dsimp only
  rw [show (S.claims H W batches queries).claimChoice () = () from rfl, e]
  exact ⟨batch, fun i request entry => ⟨(List.getElem?_eq_some_iff.1 entry).1.trans_le (total.few _ _ ok), seated i request entry⟩⟩
theorem filesFit : (S.otherFiles H W).Fit (S.claims H W batches queries) := ⟨fun _ _ _ _ => rfl, fun _ long => ⟨long, rfl⟩⟩

theorem holds_relation {mode outcome slot masks prompt output} {w : S.Weights} (h : S.holds mode outcome slot masks prompt output) (claim : S.claim mode w.1 prompt output) :
    S.relation w mode prompt output := by
  simp only [holds, input, decide_eq_true_eq] at h
  refine ⟨claim, h.1, fun _ _ => ?_⟩
  cases e : S.inputs mode prompt output <;> simp_all [input]
theorem serviceSound (yes : S.accepts) (one : S.OneSetting) (forcing : S.Forcing) (far : Certified S.toGround S.certs) (mode : S.Mode) :
    Nonempty ((Iop.Family.at (T := S.serviceTypes H) S.family mode).RoundByRound
      ((Iop.Family.at (T := S.serviceTypes H) S.family mode).replyGoal ((S.claims H W batches queries).relation mode)) S.errors) :=
  let ⟨s⟩ := S.roundByRound (S.serviceTypes H) id yes one forcing far mode
  ⟨{ s with
    online := fun string good options data data' copy copy' entries a b => by
      refine Iop.Proof.enforces_mono (Name := ℕ) ?_ _ (s.online string good options data data' copy copy' entries a b)
      exact fun _ k w found c d slot lt prompt e h => holds_relation h (k w found c d slot lt prompt e h) }⟩
theorem fewChecks (yes : S.accepts) (mode commitment prompt output proof) :
    ((S.service H W batches queries).verify mode commitment prompt output proof).asExperimentStep.QueryBound S.queries :=
  FewAlg.queryBound (Q := Any) (FewAlg.bind (few_le ((S.sized (S.serviceTypes H) id mode yes).client ..)
    (le_trans (by omega) (le_max_left _ _))) (fun _ _ => trivial) le_rfl)

/-- The term for an overloaded copy is 0 within the batches that the plans provide for (beyond them the error says nothing). -/
theorem overload_zero (few : batches ≤ H.serves) : overload 1 H.serves batches = 0 := by
  rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
  rintro choice ⟨copy, many⟩
  exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans few))) (lt_irrefl _)

/-! ## The statements -/

section
variable (yes : S.accepts) (small : S.small) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W)
include yes small plans one total

/-- **Zero knowledge**, at all weights of all branches, by one simulator. -/
theorem zeroKnowledge (rare : S.Rare H W unit id first true ε) (w : S.Weights) : let service := S.service H W batches queries
    ZeroKnowledgeBy (S.simulator H W first) ((service.service () w).showing (service.posted (announced := ()))) (service.clientLeak () w) service.limits
      (S.hidingError H ε batches (queries + (1 + batches))) := by
  obtain ⟨hides⟩ := serviceHides first yes plans one total rare
  obtain ⟨kept⟩ := Iop.Proof.compiledProversHide (bounds := ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩) (S.serviceLaws H W first) S.layout (S.draws H) (S.serviceUniform H W first) hides
    (unguessable_salted _ _ _ _ (S.unguessable H W unit id first yes plans (fun w => (total w).1) _)) (apart_salted _ _ _ _ (S.apart H W unit id first yes))
  have unchanged {I : Interface} (service : Service I) : service.onRequests (fun _ => id) = service := by
    simp only [Service.onRequests, List.map_id]
  have core := (plainHides (back := fun _ _ => rfl) ((S.serviceLaws H W first).laidOut S.layout (S.draws H) (S.serviceUniform H W first)) (S.claims H W batches queries) ⟨W.admits, batches, queries, 0⟩ rfl kept
      (serviceForm first yes small) rfl rfl (fun _ _ => trivial) w rfl fun mode requests ok _ _ lt => lt.trans_le (total.few mode requests ok))
  rw [← unchanged (Protocols.served ..)] at core
  exact core

theorem fitLight (light : S.light) : (S.serviceProvers H W).FitFound S.layout := fun mode secrets r tape texts slot le =>
  let f := S.fitFound H W unit id yes light mode secrets r.1 tape.1 texts slot le; ⟨f.1, f.2, f.3, f.4, f.5⟩
/-- With proofs of work of up to 32 bits in all attempts: where searches find, and under the rule on proofs of work. -/
theorem servesClientsWhereFound (light : S.light) (w : S.Weights) : let service := S.service H W batches queries
    HoldsInEveryRun (service.service () w) service.limits fun hash view => SearchesFind hash → service.ServesClients () w hash (view.onRequests (service.claimed () w)) :=
  Iop.Proof.completeFound (T := S.serviceTypes H) _ _ _ _ _ () (serviceComplete batches queries yes plans one total w) (fitLight yes small plans one total light) (filesFit batches queries)

variable (count : S.within round all) (forcing : S.Forcing) (far : Certified S.toGround S.certs)
include count forcing far

omit small plans total in
theorem isSoundWith : (S.service H W batches queries).IsSoundWith (S.extractor (S.serviceTypes H) id) (Errors.compiled ⟨up round, up all, 0⟩ (S.queries + 35)) where
  claimsAVariant _ _ _ _ := ⟨rfl, rfl, List.mem_singleton_self _, fun ⟨_, m, h⟩ => List.mem_singleton.1 m ▸ h⟩
  sound provider mode := let ⟨s⟩ := serviceSound (H := H) (W := W) batches queries yes one forcing far mode
    Iop.compile_sound (T := S.serviceTypes H) _ _ _ _ _ provider s (S.regular (S.serviceTypes H) id mode count) fun _ _ _ _ =>
      QueryBound.mono' _ (Nat.le_add_right _ _) (fewChecks batches queries yes ..)
  soundAtEachVariant provider mode := let ⟨s⟩ := serviceSound (H := H) (W := W) batches queries yes one forcing far mode
    Iop.compile_soundAtEach (T := S.serviceTypes H) _ _ _ _ _ provider s (S.regular (S.serviceTypes H) id mode count) (fewChecks batches queries yes mode)
      (S.sizes yes).2.le _ 1 fun _ => le_rfl
  binds provider mode a b State committer few opener few' :=
    (S.binds (S.serviceTypes H) id (S.serviceProvers H W) (S.draws H) _ (S.claims H W batches queries) (S.otherFiles H W) provider mode yes a b State committer few opener few').trans
      (le_add_left (by beta_reduce; unfold Compiler.collisionError; gcongr <;> omega))
end
end KL.System
