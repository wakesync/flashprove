-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardNear.lean: a compiled service with plain files and bit checks answers every ask, and hides if the compiled files do. -/
import KL.GuardService
import KL.ZkNear
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference CodeToy.Argument Compiler.Proof
open scoped ENNReal Classical

/-- A service that counts its batches and answers on each answers every ask. -/
theorem answers_all {I : Interface} (S : Service I) (limits : Limits I.Mode) (count : S.State → ℕ)
    (batch : ∀ hash state mode requests, ∀ made ∈ ((S.batch state mode requests).run hash).support, count state < count made.2.2)
    (part : ∀ hash state index ask, index < count state → ∀ made ∈ ((S.part state index ask).run hash).support, made.1.isSome ∧ count state ≤ count made.2) :
    HoldsInEveryRun S limits fun _ view => ∀ asked ∈ view.parts, asked.2.2.isSome := by
  intro run hash
  have steps : ∀ (adversary : Adversary I) (n q a k : ℕ) (view : ServiceView I) state, adversary.Bounded q a k → k ≤ count state → (∀ asked ∈ view.parts, asked.2.2.isSome) →
      ∀ last ∈ ((S.world.steps run.scheduler adversary n view state).run hash).support, ∀ asked ∈ last.parts, asked.2.2.isSome := by
    intro adversary
    induction adversary with
    | «stop» => exact fun n _ _ _ view state _ _ inv last mem => by rw [World.steps] at mem; exact mem_done mem ▸ inv
    | query input next ih =>
      intro n q a k view state b le inv last mem
      rw [World.steps] at mem
      exact ih _ _ _ _ _ _ _ (b.2 _) le (by exact inv) last mem
    | sample bound next ih =>
      intro n q a k view state b le inv last mem
      rw [World.steps] at mem
      obtain ⟨draw, -, mem⟩ := mem_bind mem
      exact ih _ _ _ _ _ _ _ (b _) le (by exact inv) last mem
    | askPart index ask next ih =>
      intro n q a k view state b le inv last mem
      rw [World.steps] at mem
      obtain ⟨made, source, mem⟩ := mem_bind mem
      have := part _ _ _ _ (b.2.1.trans_le le) made source
      exact ih _ _ _ _ _ _ _ (b.2.2 _) (le.trans this.2) (by exact List.forall_mem_append.2 ⟨inv, List.forall_mem_singleton.2 this.1⟩) last mem
    | nextBatch next ih =>
      intro n q a k view state b le inv last mem
      cases n with
      | zero => rw [World.steps] at mem; exact mem_done mem ▸ inv
      | succ n =>
        rw [World.steps] at mem
        split at mem
        · exact mem_done mem ▸ inv
        · obtain ⟨shown, source, mem⟩ := mem_bind mem
          obtain ⟨made, inner, same⟩ := mem_bind source
          obtain rfl := mem_done same
          exact ih _ _ _ _ _ _ _ (b _) (le.trans_lt (batch _ _ _ _ made inner)) (by exact inv) last mem
  intro view mem
  obtain ⟨started, source, mem⟩ := mem_bind mem
  exact steps _ _ _ _ _ _ _ (run.bounded _ _) (Nat.zero_le _) (by exact List.forall_mem_nil _) view mem

variable {Mode Weights Randomness Provider Safeguard Verdict Secrets Report : Type} {Tape : Mode → Type}
  {family : Protocols (bitCheckTypes Mode Weights Randomness Provider) Safeguard Verdict} {provers : Provers family Secrets Tape} (laws : Hiding provers Report)
  (claims : ServiceClaims (bitCheckTypes Mode Weights Randomness Provider)) {guarded back}

theorem bitChecks_given (nextToken provider weights) : HoldsInEveryRun ((family.compile provers nextToken claims (bitCheckFiles family Tape guarded back)).service provider weights)
    claims.limits fun _ view => ∀ asked ∈ view.parts, asked.2.2.isSome := by
  refine answers_all _ _ (·.2.1.length) ?_ ?_
  · rintro hash ⟨randomness, bitChecks, state⟩ mode requests made mem
    obtain ⟨tape, -, mem⟩ := mem_bind mem
    obtain ⟨⟨names, file, package, state'⟩, -, mem⟩ := mem_bind mem
    replace mem := mem_step mem
    replace mem := mem_step mem
    obtain rfl := mem_done mem
    simp
  · rintro hash ⟨randomness, bitChecks, state⟩ index ask lt made mem
    obtain rfl := mem_done mem
    exact ⟨by rw [List.getElem?_eq_getElem lt]; rfl, le_rfl⟩

theorem alikeBitChecked (sample : laws.sample = provers.sample) (tape : laws.tape = provers.seededTape) (provider : Provider) (weights : Weights)
    (relation : laws.relation (provers.secrets provider weights) = (claims.relation · weights)) {admits : Mode → List ClientRequest → Prop}
    (seated : ∀ mode requests, admits mode requests → ∀ tape : Tape mode, ∀ i < requests.length, provers.slot tape i < (family.protocol mode).slots) (h : Hash) :
    Drawn.Alike (((family.served provers claims (bitCheckFiles family Tape guarded back) provider weights).showing id).world.at h)
      ((World.extend (I := proofsOnly Mode (List ProofFiles) Report) ((laws.honest.service (provers.secrets provider weights)).showing id).world (reporting Mode Report)).at h)
      (fun a b => a.1 = b.2.1 ∧ a.2.1 = b.2.2.map fun x => (x.1, x.2.1)) fun batch => admits batch.mode (batch.members.map (·.1)) where
  start F G next := by
    simp only [World.at, Service.world, Service.showing, World.extend, Compiler.Provers.service, Compiler.Honest.service, bind, pure,
      ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind, Compiler.Proof.publish_shared _ laws.first]
    rw [← sample]
    refine congrArg _ (funext fun t => ?_)
    exact (PMF.pure_bind _ _).trans (Eq.symm ((PMF.pure_bind _ _).trans (next _ _ (t, [], ()) ((), t, []) ⟨rfl, rfl⟩).symm))
  draw _ := rfl
  query a b x F G r next := (PMF.pure_bind _ _).trans (Eq.trans (next _ _ _ r) (PMF.pure_bind _ _).symm)
  part a b i ask F G r next := by
    obtain ⟨t, bitChecks, ⟨⟩⟩ := a
    obtain ⟨⟨⟩, t', bitChecks'⟩ := b
    obtain ⟨rfl, rfl⟩ : t = t' ∧ bitChecks = _ := r
    refine (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
    refine Eq.trans ?_ (next _ (t, _, ()) ((), t, bitChecks') ⟨rfl, rfl⟩)
    refine congrArg F (Prod.ext ?_ rfl)
    show (List.map _ bitChecks')[i]?.bind _ = Option.map _ bitChecks'[i]?
    rw [List.getElem?_map]
    cases bitChecks'[i]? <;> rfl
  batch a b batch F G ok r next := by
    obtain ⟨t, bitChecks, ⟨⟩⟩ := a
    obtain ⟨⟨⟩, t', bitChecks'⟩ := b
    obtain ⟨rfl, rfl⟩ : t = t' ∧ bitChecks = _ := r
    simp only [World.at, Service.world, Service.showing, World.extend, Compiler.Provers.service, Compiler.Honest.service, bind, pure, reporting, bitCheckFiles,
      ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind]
    rw [← tape]
    refine congrArg _ (funext fun τ => ?_)
    have key : ∀ s s' a b, s = s' → (a.1 = b.2.1 ∧ a.2.1 = b.2.2.map fun x => (x.1, x.2.1)) → F (s, a) = G (s', b) := fun s _ a b e r => e ▸ next s a b r
    refine key _ _ _ _ (Prod.ext rfl (Prod.ext rfl ?_)) ⟨rfl, by rw [List.map_append]; rfl⟩
    rw [Final.Proof.corrupted_eq]
    simp only [List.map_map]
    refine Eq.trans ?_ (Final.Proof.relabel _ _ _ _).symm
    refine List.map_congr_left fun m mem => Prod.ext rfl ?_
    have lt := seated _ _ ok τ m.2 (by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 mem).1)).1)
    have shared := Protocol.proved_shared _ (provers.committers batch.mode (provers.secrets provider weights) t) (provers.strategy batch.mode (provers.secrets provider weights) t τ
      (batch.members.map ((fun request => (request.prompt, request.output)) ∘ (·.1)))) (fun _ => littleEndian 32 0) h (provers.slot τ m.2)
    have name := Protocol.proved_name _ (provers.committers batch.mode (provers.secrets provider weights) t) (provers.strategy batch.mode (provers.secrets provider weights) t τ
      (batch.members.map ((fun request => (request.prompt, request.output)) ∘ (·.1)))) (fun _ => littleEndian 32 0) h lt
    have e : laws.honest.relation (provers.secrets provider weights) = (claims.relation · weights) := relation
    rw [Function.comp_apply]
    simp only [e, id]
    split
    · exact shared
    · refine congrArg (fun client => ({ noFiles with client } : ProofFiles)) ?_
      refine congrArg₂ (· ++ ·) (congrArg (fun f : Bytes => _ ++ (f.drop 2).take 32) (congrArg (·.batch) shared :)) (name.trans ?_)
      rw [if_pos (show laws.honest.slot τ m.2 < _ from lt)]
      rfl

theorem handedOnBitChecked (back : ∀ mode files, (family.protocol mode).files (family.proof mode files) = files) :
    family.HandedOn (announced := ()) (Posted := List ProofFiles) (reporting Mode Report) (fun _ file => file) bitCheckOf := fun named =>
  { proofs := fun _ shown _ => ⟨rfl, fun entry mem => by
      have at' := List.mem_zipIdx_iff_getElem?.1 mem
      dsimp only
      rw [List.getD, List.getElem?_map, at', Option.map_some, Option.getD_some]
      refine (congrArg family.read (back named _)).trans ?_
      rcases entry with ⟨⟨_, _, _ | _⟩, _⟩ <;> rfl⟩
    bitChecks := fun _ _ _ _ _ => id
    noOther := fun _ _ _ => nofun }

theorem bitCheckedHides {leak bounds sizes} (limits : Limits Mode) (hides : laws.honest.Hides leak limits.admits bounds) (form : laws.honest.Form limits.admits sizes)
    (bitChecks : (family.protocol laws.first).safeguard.isSome)
    (sample : laws.sample = provers.sample) (tape : laws.tape = provers.seededTape) (valid : ∀ provider weights, laws.Valid (provers.secrets provider weights))
    (provider : Provider) (weights : Weights) (relation : laws.relation (provers.secrets provider weights) = (claims.relation · weights))
    (seated : ∀ mode requests, limits.admits mode requests → ∀ tape : Tape mode, ∀ i < requests.length, provers.slot tape i < (family.protocol mode).slots) :
    ZeroKnowledgeBy (ServiceSimulator.extend (I := proofsOnly Mode (List ProofFiles) Report) (laws.honest.simulator.showing id) (reporting Mode Report))
      ((family.served provers claims (bitCheckFiles family Tape guarded back) provider weights).showing id) (leak (provers.secrets provider weights)) limits
      (hidingError bounds sizes (family.protocol laws.first).model.copies limits.batches (limits.queries + (1 + limits.batches))) := by
  obtain ⟨_, steadily⟩ := (reporting Mode Report).steadies_passOn (fun _ _ => rfl) _ _ _ _ (Iop.Proof.Solo.steady laws.honest)
  have := compile_zeroKnowledge family provers claims (bitCheckFiles family Tape guarded back) () laws limits hides form (.inr bitChecks) valid id id (reporting Mode Report) rfl
    (handedOnBitChecked back) (bound := 1) (each := 0) ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (fun _ _ _ _ => trivial)
    (distance := 0) provider rfl weights (Drawn.near_of_alike (fun h => ⟨_, alikeBitChecked laws claims sample tape provider weights relation seated h⟩) 0) (steadily.answersConsistently _ _)
  simpa only [Nat.mul_zero, add_zero, Nat.mul_one] using this
end KL
