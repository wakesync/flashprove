-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Keys
import Proofs.Core.Slot
import Proofs.Goals.CoreComplete

open scoped Proofs.Conditions

/-! Specified providers are complete, under any labels. -/

noncomputable section
open scoped Classical
namespace Proofs.Core.Honest
open Statements Proofs.Steps Proofs.Serves Proofs.Prover Proofs.Own Proofs.Keys Proofs.Front DeterministicAlgorithm

/-- One proof after the commitments is accepted. -/
theorem one_proof {R} {A : FixedArgument R} {provider : A.Provider} {w g} (c : provider.Complete w g 1) {h s s' key r out}
    (m : s ∈ ((provider.commitModel w).run h).support) (m' : s' ∈ ((provider.commitSafeguard s.2 g).run h).support) (fair : R.Serves key r ∧ R.IsValid key w g r)
    (o : out ∈ ((provider.prove ((A.index.evaluate h).2 key).1 s'.2 r).run h).support) :
    (A.verify ((A.index.evaluate h).2 key).2 s.1.1 s'.1.1 r out.1).evaluate h = true := by
  refine (c h).2 ⟨fun _ => .requestProof fun _ _ => .stop, fun _ => some ((key, r), ()), by rintro _ _ _ ⟨⟩; exact fair⟩
    { key := (A.index.evaluate h, s.1, s'.1), proofs := [((key, r), out.1)] } ?_ key r out.1 (.head _)
  refine mem_bind.2 ⟨A.index.evaluate h, by rw [run_toRandomized]; exact (PMF.mem_support_pure_iff ..).2 rfl, mem_bind.2 ⟨s, m, mem_bind.2 ⟨s', m', ?_⟩⟩⟩
  exact mem_bind.2 ⟨out, o, mem_pure.2 rfl⟩

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verifyWithVerdict HolographicProtocol.verifyRequest in
theorem complete_of_older {I : KeyedIOP ProverDescription} {spec : SpecOnTensors} {test} {H : HonestProvers I.iop} {join secrets}
    (old : ∀ w g, (w, g) ∈ secrets → (H.provider join).Complete w g 1)
    (valid : ∀ p w g r, spec.IsValid (I.weights w) (I.safeguard g) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p w g (r.score :: r.prompt) r.output) :
    (I.providerFor spec test H join secrets).Complete := by
  intro h keys mk
  obtain ⟨-, rfl⟩ := keys_eq mk
  have first {k w s} (m : s ∈ (((I.providerFor spec test H join secrets).commitModel k w).run h).support) : s.2.1 = w := by
    iterate 3 obtain ⟨_, -, m⟩ := mem_bind.1 m
    exact congrArg (·.2.1) (mem_pure.1 m)
  have second {k s g s'} (m : s' ∈ (((I.providerFor spec test H join secrets).commitConstraints k s g).run h).support) : s'.2.1.2 = g := by
    iterate 3 obtain ⟨_, -, m⟩ := mem_bind.1 m
    exact congrArg (·.2.1.2) (mem_pure.1 m)
  refine ⟨fun w g own C π s m C' π' s' m' => ?_, fun n k session view m => ?_⟩
  · have k := (old w g own h).1 C π s m C' π' s' m'
    rw [index_eval] at k
    simp only [List.forall_mem_cons] at k ⊢
    obtain ⟨_, _, _, _⟩ := s
    obtain ⟨⟨_, _⟩, _, _, _⟩ := s'
    obtain rfl : _ = w := first m
    obtain rfl : _ = g := second m'
    refine ⟨(evaluate_bind ..).trans ?_, (evaluate_bind ..).trans ?_, k.2.2⟩
    · exact Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, k.1⟩
    · exact Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, k.2.1⟩
  · obtain ⟨⟨⟨w, g⟩, held⟩, proofs, few, verifier, bounded, environment, fair⟩ := session
    obtain ⟨_, start, m⟩ := mem_bind.1 m
    obtain ⟨s, ms, start⟩ := mem_bind.1 start
    obtain ⟨s', ms', start⟩ := mem_bind.1 start
    obtain rfl := mem_pure.1 start
    have := steps_keep (hash := h) (Inv := (· = s'.2))
      (Good := fun (x : I.iop.BatchLayout × ProofRequest) π => (I.iop.verifyRequest x.1 (I.iop.indexer.evaluate (ruledHash h) x.1).key s.1.1 s'.1.1 x.2 π).evaluate h = true)
      ?_ _ _ { key := (s.1, s'.1) } _ rfl ⟨rfl, fun _ _ => (List.not_mem_nil · |>.elim)⟩ view m
    · obtain ⟨key, all⟩ := this
      rw [key]
      exact fun p r π mem => all (p, r) π mem
    rintro view ⟨p, r⟩ _ picked rfl out mo
    obtain ⟨serves, right⟩ := fair view _ _ picked
    obtain ⟨allowed, right⟩ := valid p _ _ r ⟨right, serves.1⟩
    have k := @one_proof _ _ _ _ _ (old _ _ held) h s s' (p, r.score) (older r) (olderProof out.1, out.2) ms ms'
      ⟨serves.2, right.1, fun v mv => (Option.some.inj mv).symm.trans right.2⟩
    rw [index_eval] at k
    obtain ⟨_, _, _, _, _⟩ := s'
    obtain ⟨τ, a, mo⟩ := mem_bind.1 mo
    obtain ⟨salts, b, mo⟩ := mem_bind.1 mo
    obtain ⟨batch, c, mo⟩ := mem_bind.1 mo
    obtain rfl := mem_pure.1 mo
    exact ⟨verifyRequest_iff.2 ⟨allowed, k (mem_bind.2 ⟨τ, a, mem_bind.2 ⟨salts, b, mem_bind.2 ⟨batch, c, mem_pure.2 rfl⟩⟩⟩)⟩, rfl⟩

variable {V : ParsedVerifierDescription} {secrets} (all : ProverSetup V secrets) (x : DomainSeparators)

theorem joins_labelled : Joins (all.provers.labelled x) fun ρ ρ' b => if b then ρ' b else ρ b :=
  ⟨(joins all).law, fun w a b => by simp only [HonestProvers.labelled, (joins all).model]⟩

theorem older_complete (w g) (own : (w, g) ∈ secrets) (N) :
    ((all.provers.labelled x).provider fun ρ ρ' b => if b then ρ' b else ρ b).Complete w g N := by
  let plans : ProverSetup V {(w, g)} := { all with areWitnesses := fun _ e => e ▸ all.areWitnesses _ own }
  have := plans.faithful
  have k := patched_at (Good := (· = (w, g))) (others plans).choose rfl (plans.areWitnesses _ rfl) plans.alone plans.scoresToTry
  have pass := pass_of_same (P := V.iopWith x) (H := plans.provers.labelled x) (c := ((total plans).provers.labelled x).both) (s := (w, g)) (by
      funext ρ ρ'
      have k := congrFun₂ k.1 ρ ρ'
      exact congrArg (fun c : Committer V.iop.weights × Committer V.iop.safeguard =>
        (({ c.1 with }, { c.2 with }) : Committer (V.iopWith x).weights × Committer (V.iopWith x).safeguard)) k) k.2
    (Under.framed_pass V.outputsAgree V.verdictsAgree x (total plans) (w, g)).1
  exact (joins_labelled plans x).complete (complete_of_pass Proofs.Steps.verifierInSteps (fun S g l d k C f h => verify_split_iff.2) pass (p₀ := plans.alone ([], [])) ⟨⟨Nat.zero_le _, nofun⟩, nofun⟩
    (some_slots ((Witnesses.accepted_of_plans (total plans)).sane _)) N)

attribute [local irreducible] drawSalts withWorkFallback in
theorem labelled_few (files spec test) :
    ((interp files V x).providerFor spec test (all.provers.labelled x) (fun ρ ρ' b => if b then ρ' b else ρ b) secrets).QueryBound (2 ^ 55) := by
  have c := Framing.cheap_framed all.tables (first := fun _ => false) all.accepted all.alone all.scoresToTry x
  have start := (modest_plans (first := fun _ => false) all.accepted 0).start false nofun
  have string : (V.iopWith x).randomString.length = (V.contents 0).schedules.index.counts.sum :=
    string_length (V.rooms.setup 0).toPublicFiles ⟨V.model, ⊤, ⊤⟩
  refine ⟨fun _ w => ?_, fun _ ⟨w, first, _, made⟩ g => ?_, fun ⟨p, index⟩ ⟨secrets, ρ, salts, made⟩ r => ?_⟩
  · refine bound_after c.tape fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string (V.iopWith x)) (by omega) fun s _ r e => ?_
    exact (costs_release (Framing.releases_reframed (releases_files V false false ..)) (by dsimp only [cond]; omega)).mono (by dsimp only [cond]; omega)
  · refine bound_after c.tape fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string (V.iopWith x)) (by omega) fun s _ r e => ?_
    exact (costs_release (Framing.releases_reframed (releases_files V true false ..)) (by dsimp only [cond]; omega)).mono (by dsimp only [cond]; omega)
  · refine bound_after (c.batchTape p) fun τ => bound_after (bound_salts _) fun s => bound_before ?_ fun _ => bound_pure ..
    exact bound_mono (c.batch ..) (by norm_num)

end Proofs.Core.Honest
