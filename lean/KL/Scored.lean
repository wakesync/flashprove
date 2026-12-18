-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Scored.lean: the service whose clients send prompts without a class and try all classes; the provider claims the least class in the relation. -/
import KL.Zk
import Face.LookAlikeAcross
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

/-- The request with a class in front of its prompt. -/
def withClass (c : ℕ) (request : ClientRequest) : ClientRequest := { request with prompt := c :: request.prompt }
/-- A simulator that writes the classes that it is told into the requests, and tells the given one which requests have a class. -/
def toldClasses {I : Interface} {Rest Later : Type} (simulator : ServiceSimulator I (List Bool × Rest) Later) : ServiceSimulator I (List (Option ℕ) × Rest) Later :=
  { simulator with batch := fun state mode requests told => simulator.batch state mode (List.zipWith (fun c => withClass (c.getD 0)) told.1 requests) (told.1.map Option.isSome, told.2) }
theorem classesKeepHiding {I : Interface} {A Rest Later : Type} {service : Service I} {f : I.Published → A} {simulator leak error} {limits : Limits I.Mode} (score : I.Mode → ClientRequest → Option ℕ)
    (zk : ZeroKnowledgeBy simulator (service.showing f) leak limits error) {admits} (rest : Batch I.Mode → Rest) (later : Batch I.Mode → Later)
    (keeps : ∀ mode requests, admits mode requests → limits.admits mode (requests.map fun request => withClass ((score mode request).getD 0) request))
    (reads : ∀ b : Batch I.Mode, leak ⟨b.mode, b.members.map fun m => (withClass ((score b.mode m.1).getD 0) m.1, m.2)⟩ = PMF.pure (((b.corrupted.map (score b.mode)).map Option.isSome, rest b), later b)) :
    ZeroKnowledgeBy (toldClasses simulator) ((service.onRequests fun mode request => withClass ((score mode request).getD 0) request).showing f)
      (fun b => PMF.pure ((b.corrupted.map (score b.mode), rest b), later b)) { limits with admits } error := by
  let labels : Labels I.Mode (Option ℕ) :=
    { write := fun _ c => withClass (c.getD 0), unwrite := fun _ request => { request with prompt := request.prompt.tail }, Clean := fun _ _ => True
      unwrite_write := fun _ _ _ _ _ => rfl, label := score }
  have labelled := Grading.zeroKnowledge (I := { I with Published := A }) labels (limits := limits) (grading := { limits with admits }) ⟨rfl, rfl, rfl, keeps⟩ (fun _ _ _ _ _ => trivial) zk
  have key := Grading.zeroKnowledge_reading (I := { I with Published := A }) (leak' := fun b => PMF.pure ((b.corrupted.map (score b.mode), rest b), later b))
    (fun _ told => (told.1, told.1.map Option.isSome, told.2)) id (fun b _ => by rw [PMF.pure_map]; exact (congrArg (PMF.map _) (reads b)).trans (PMF.pure_map _ _)) labelled
  exact key

/-- Services that look alike where they tell the same look alike to watchers, if batches of one mode without colluding clients tell the same. -/
theorem watchers {I : Interface} {Leaked : Type} {service service' : Service I} {leak leak' : Batch I.Mode → PMF Leaked} {limits error} (h : LookAlike service service' leak leak' limits error)
    (silent : ∀ b b', b.corrupted = [] → b'.corrupted = [] → leak b = leak' b') : AlikeToWatchers service service' limits limits error := fun run run' a n none none' same =>
  h run run' a n fun view => by
    have := same view
    cases e : run.scheduler view <;> cases e' : run'.scheduler view <;> simp only [e, e', Option.map_none, Option.map_some, reduceCtorEq] at this ⊢
    rw [Option.some.inj this, none _ _ e, none' _ _ e', silent _ _ (none _ _ e) (none' _ _ e')]
theorem nobody {Mode : Type} {b : Batch Mode} (h : b.corrupted = []) : b.members.zipIdx.filter (·.1.2) = [] := by
  rwa [Final.Proof.corrupted_eq, List.map_eq_nil_iff] at h
theorem hides_ruled {S : ProofService} {provider weights simulator limits ζ} {leak : _ → PMF (S.ClientLeak × Unit)} (hides : ZeroKnowledgeBy simulator ((S.service provider weights).showing S.posted) leak limits ζ) :
    ZeroKnowledgeBy simulator (((ruled S).service provider weights).showing S.posted) leak limits (ζ + 1 / 2 ^ 250) := by
  have e : ((S.service provider weights).underRule endRule).showing S.posted = ((S.service provider weights).showing S.posted).underRule endRule := by
    simp only [Service.showing, Service.underRule, underRule_bind]; rfl
  exact e ▸ hides.underRule endRule_rare
theorem sound_ruled {S : ProofService} {extractor ε} (sound : S.IsSoundWith extractor ε) : (ruled S).IsSoundWith extractor fun q => ε q + 1 / 2 ^ 250 :=
  ⟨sound.claimsAVariant, fun provider mode => (sound.sound provider mode).underRule endRule_rare, fun provider mode => soundAtEach_ruled endRule_rare (sound.soundAtEachVariant provider mode),
    fun provider mode => (sound.binds provider mode).underRule endRule_rare⟩
end KL
