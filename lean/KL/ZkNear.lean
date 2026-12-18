-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ZkNear.lean: a compiled service with plain files is the compiled files with packages and receipts, and hides if they do. -/
import KL.Service
import FaceProof.OneRequestCore
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference CodeToy.Argument
open scoped ENNReal Classical

/-- Without asks the values leaked at a part are not read. -/
theorem withoutParts {I : Interface} {Now Later : Type} {simulator : ServiceSimulator I Now Later} {service : Service I} {leak : Batch I.Mode → PMF (Now × Later)}
    {limits : Limits I.Mode} {error} (none : limits.parts = 0) (blank : Later) (h : ZeroKnowledgeBy simulator service leak limits error) :
    ZeroKnowledgeBy (simulator.toldThrough (fun _ => id) fun _ => blank) service (fun batch => (leak batch).map fun told => (told.1, ())) limits error := by
  intro run
  have steps : ∀ (adversary : Adversary I) q k n u (σ : simulator.State) (kept : List Unit) (kept' : List Later), adversary.Bounded q 0 k →
      ((simulator.toldThrough (fun _ => id) fun _ => blank).world (fun batch => (leak batch).map fun told => (told.1, ())) run.batchCount).steps run.scheduler adversary n u (σ, kept) =
        (simulator.world leak run.batchCount).steps run.scheduler adversary n u (σ, kept') := by
    intro adversary
    induction adversary with
    | «stop» => exact fun _ _ _ _ _ _ _ _ => rfl
    | query x next ih =>
      intro q k n u σ kept kept' b
      refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
      exact congrArg (PMF.bind _) (funext fun r => ih _ _ _ _ _ _ _ _ (b.2 r.1))
    | sample bound next ih => exact fun q k n u σ kept kept' b => congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ _ _ _ (b d))
    | askPart i a next ih => exact fun _ _ _ _ _ _ _ b => absurd b.1 (lt_irrefl 0)
    | nextBatch next ih =>
      intro q k n u σ kept kept' b
      cases n with
      | zero => rfl
      | succ n =>
        simp only [World.steps]
        cases run.scheduler u with
        | none => rfl
        | some batch =>
          refine (PMF.bind_bind _ _ _).trans ((PMF.bind_map _ _ _).trans (Eq.trans (congrArg (PMF.bind _) (funext fun told => ?_)) (PMF.bind_bind _ _ _).symm))
          refine (PMF.bind_bind _ _ _).trans (Eq.trans (congrArg (PMF.bind _) (funext fun made => ?_)) (PMF.bind_bind _ _ _).symm)
          refine (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
          exact ih _ _ _ _ _ _ _ _ (b _)
  have same : ((simulator.toldThrough (fun _ => id) fun _ => blank).world (fun batch => (leak batch).map fun told => (told.1, ())) run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      (simulator.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount := by
    refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    exact congrArg (PMF.bind _) (funext fun r => steps _ _ _ _ _ _ _ _ (none ▸ run.bounded _ _))
  dsimp only
  rw [same]
  exact h run

variable {Mode Weights Randomness Safeguard Verdict Secrets Report : Type} {Tape : Mode → Type}
  {family : Protocols (plainTypes Mode Weights Randomness) Safeguard Verdict} {provers : Provers family Secrets Tape} (laws : Hiding provers Report)
  (claims : ServiceClaims (plainTypes Mode Weights Randomness)) {back}

theorem alike (sample : laws.sample = provers.sample) (tape : laws.tape = provers.seededTape) (weights : Weights)
    (relation : laws.relation (provers.secrets () weights) = (claims.relation · weights)) {admits : Mode → List ClientRequest → Prop}
    (seated : ∀ mode requests, admits mode requests → ∀ tape : Tape mode, ∀ i < requests.length, provers.slot tape i < (family.protocol mode).slots) (h : Hash) :
    Drawn.Alike (((family.served provers claims (plainFiles family Tape back) () weights).showing id).world.at h)
      ((World.extend (I := proofsOnly Mode (List ProofFiles) Report) ((laws.honest.service (provers.secrets () weights)).showing id).world (packing Mode Report)).at h)
      (fun a b => a.1 = b.2.1) fun batch => admits batch.mode (batch.members.map (·.1)) where
  start F G next := by
    simp only [World.at, Service.world, Service.showing, World.extend, Compiler.Provers.service, Compiler.Honest.service, bind, pure,
      ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind, Compiler.Proof.publish_shared _ laws.first]
    rw [← sample]
    refine congrArg _ (funext fun t => ?_)
    exact (PMF.pure_bind _ _).trans (Eq.symm ((PMF.pure_bind _ _).trans (next _ _ (t, [], ()) ((), t, []) rfl).symm))
  draw _ := rfl
  query a b x F G r next := (PMF.pure_bind _ _).trans (Eq.trans (next _ _ _ r) (PMF.pure_bind _ _).symm)
  part _ _ _ ask := ask.elim
  batch a b batch F G ok r next := by
    obtain ⟨t, bitChecks, ⟨⟩⟩ := a
    obtain ⟨⟨⟩, t', bitChecks'⟩ := b
    obtain rfl : t = t' := r
    simp only [World.at, Service.world, Service.showing, World.extend, Compiler.Provers.service, Compiler.Honest.service, bind, pure, packing, plainFiles,
      ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind]
    rw [← tape]
    refine congrArg _ (funext fun τ => ?_)
    have key : ∀ s s' a b, s = s' → a.1 = b.2.1 → F (s, a) = G (s', b) := fun s _ a b e r => e ▸ next s a b r
    refine key _ _ _ _ (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    rw [Final.Proof.corrupted_eq]
    simp only [List.map_map]
    refine Eq.trans ?_ (Final.Proof.relabel _ _ _ _).symm
    refine List.map_congr_left fun m mem => Prod.ext rfl (congrArg bare ?_)
    have lt := seated _ _ ok τ m.2 (by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mem).1)).1)
    have shared := Protocol.proved_shared _ (provers.committers batch.mode (provers.secrets () weights) t) (provers.strategy batch.mode (provers.secrets () weights) t τ
      (batch.members.map ((fun request => (request.prompt, request.output)) ∘ (·.1)))) (fun _ => littleEndian 32 0) h (provers.slot τ m.2)
    have name := Protocol.proved_name _ (provers.committers batch.mode (provers.secrets () weights) t) (provers.strategy batch.mode (provers.secrets () weights) t τ
      (batch.members.map ((fun request => (request.prompt, request.output)) ∘ (·.1)))) (fun _ => littleEndian 32 0) h lt
    have e : laws.honest.relation (provers.secrets () weights) = (claims.relation · weights) := relation
    simp only [e, id]
    split
    · exact shared
    · refine congrArg (fun client => ({ noFiles with client } : ProofFiles)) ?_
      refine congrArg₂ (· ++ ·) (congrArg (fun f : Bytes => _ ++ (f.drop 2).take 32) (congrArg (·.batch) shared :)) (name.trans ?_)
      rw [if_pos (show laws.honest.slot τ m.2 < _ from lt)]
      rfl

theorem handedOn (back : ∀ mode files, (family.protocol mode).files (family.proof mode (bare files)) = if family.offline.safeguard.isSome then files else bare files) :
    family.HandedOn (announced := ()) (Posted := List ProofFiles) (packing Mode Report) (fun _ file => file) fun _ => none := fun named =>
  { proofs := fun _ shown _ => ⟨rfl, fun entry mem => by
      have twice (files : ProofFiles) : family.read (if family.offline.safeguard.isSome then files else bare files) = family.read files := by
        unfold Protocols.read bare
        split <;> simp only [*]
      have at' := List.mem_zipIdx_iff_getElem?.1 mem
      dsimp only
      rw [List.getD, List.getElem?_map, at', Option.map_some, Option.getD_some]
      refine (congrArg family.read (back named _)).trans ((twice _).trans ?_)
      rcases entry with ⟨⟨_, _, _ | _⟩, _⟩ <;> rfl⟩
    bitChecks := fun _ _ ask => ask.elim
    noOther := fun _ _ ask => ask.elim }

theorem plainHides {leak bounds sizes} (limits : Limits Mode) (none : limits.parts = 0) (hides : laws.honest.Hides leak limits.admits bounds) (form : laws.honest.Form limits.admits sizes)
    (sample : laws.sample = provers.sample) (tape : laws.tape = provers.seededTape) (valid : ∀ provider weights, laws.Valid (provers.secrets provider weights)) (weights : Weights)
    (relation : laws.relation (provers.secrets () weights) = (claims.relation · weights))
    (seated : ∀ mode requests, limits.admits mode requests → ∀ tape : Tape mode, ∀ i < requests.length, provers.slot tape i < (family.protocol mode).slots) :
    ZeroKnowledgeBy ((ServiceSimulator.extend (I := proofsOnly Mode (List ProofFiles) Report) (laws.honest.simulator.showing id) (packing Mode Report)).toldThrough (fun _ => id) fun _ => [])
      ((family.served provers claims (plainFiles family Tape back) () weights).showing id) (fun batch => (leak (provers.secrets () weights) batch).map fun told => (told.1, ())) limits
      (hidingError bounds sizes (family.protocol laws.first).model.copies limits.batches (limits.queries + (1 + limits.batches))) := by
  obtain ⟨_, steadily⟩ := (packing Mode Report).steadies_passOn (fun _ _ => rfl) _ _ _ _ (Iop.Proof.Solo.steady laws.honest)
  have := compile_zeroKnowledge family provers claims (plainFiles family Tape back) () laws limits hides form (.inl none) valid id id (packing Mode Report) rfl (handedOn back)
    (bound := 1) (each := 0) ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ ask => ask.elim⟩ (fun _ _ ask => ask.elim) (distance := 0) () rfl weights
    (Drawn.near_of_alike (fun h => ⟨_, alike laws claims sample tape weights relation seated h⟩) 0) (steadily.answersConsistently _ _)
  simp only [Nat.mul_zero, add_zero, Nat.mul_one] at this
  exact withoutParts none [] this
end KL
