-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BatchNumbers
import Proofs.Family.Staged

/-! Providers of batches are complete and hide, for a description that is accepted. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family.Staged
open Statements Proofs.Pair Proofs.Core Proofs.Core.At Proofs.Front
variable [KL.Final.Intake] (pp : Proving) (l : List ℕ) (b : ProofBound) (u : ForBoth ℕ)

attribute [local irreducible] drawSalts withWorkFallback InstanceVerifier.steps HolographicProtocol.DisclosedPass in
theorem facts : let I := pp.translated; ¬I.iop.WellFormed [0] [] ∧ ∀ x ∈ I.provers pp.proverDescription .univ, let H := x.1; Steps.Joins H x.2 ∧
    (∀ x ρ ρ', (H.committers x ρ ρ').1.randomness = (H.committers x ρ none).1.randomness ∧ (H.committers x ρ ρ').2.randomness = (H.committers x ρ none).2.randomness) ∧ (∃ links : Prop, links ∧ Keys.Cheap H links) ∧
    ∀ bound hash, ∀ keys ∈ I.iop.generateKeys.evaluate hash, ∀ n k (session : (I.batchProver pp.onTensors.IsValid H bound .univ).Session n k), ∀ view ∈ ((session.real keys).run hash).support,
      I.iop.DisclosedPass session.secrets.val hash keys.commitKeys keys.indexKey view := by
  obtain ⟨V, chosen, tells⟩ := Core.reads pp.toSeparatedParameters
  have allows := renews chosen.is pp.proverPasses (Nat.zero_le _) (Nat.zero_le _)
  rw [show pp.translated = _ from chosen.interpret _]
  refine ⟨fun y => absurd y.2.2.2.1 (by decide), ?_⟩
  rintro _ ⟨s, d, rfl⟩
  have linked : KL.Klv.honestLinks (V.contents 0).schedules (s.description 0) := by rw [d]; exact allows.1
  refine ⟨Honest.joins_labelled s _, fun _ _ _ => ⟨rfl, rfl⟩, ⟨_, linked, Framing.cheap_framed s.tables (first := fun _ => false) s.accepted s.alone s.scoresToTry _⟩, fun bound hash keys made n k session view mv => ?_⟩
  obtain ⟨w, mw, rfl⟩ := Extra.Transport.real_support (Without.one_reads (test := pure true)) session mv
  exact Without.serves_up (Serve.service_serves (test := pure true) (I := interp pp.description V pp.separators) (H := s.provers.labelled pp.separators) (fun p w g r => (tells.valid p w g r).1)
    (fun p => (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le) (fun _ own => Serve.labelled_pass s pp.separators own linked) hash keys made n k _ w mw) rfl fun y m => let ⟨z, a, b⟩ := List.mem_map.1 m; ⟨z, a, b.symm⟩

theorem fit : let P := plain pp l b u; ∀ x ∈ P.provers, Fit (R := classRelation) pp.spec.resolvedText P.model P.constraints (encode pp.spec.resolvedText) x.1 x.2 P.IsValid (Tie.unwire pp.toPublicParameters) := fun x m =>
  have k := (facts pp).2 x m
  ⟨k.1, k.2.1, (facts pp).1, fun w g r v => ⟨⟨r, rfl, v⟩, (valid pp w g r v).2⟩, fun y _ ⟨r, e, v⟩ => e ▸ congrArg (encode _) (valid pp y.1 y.2 r v).2⟩

attribute [local irreducible] BatchArgument.Provider.Complete BatchArgument.Provider.QueryBound RandomizedAlgorithm.QueryBound drawSalts withWorkFallback InstanceVerifier.steps HolographicProtocol.DisclosedPass in
/-- **Completeness**, at any bound. -/
theorem serves : ∀ provider ∈ (plain pp l b u).batchProviders, provider.QueryBound (2 ^ 55) ∧ (∀ bound, provider.Complete bound) ∧
    ∀ hash key state batch proof part next, ((proof, part), next) ∈ ((provider.prove key state batch).run hash).support → ∀ slot < 2 ^ 32, let (client, _) := part slot; slotNumber client = slot := by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨-, -, ⟨_, links, cheap⟩, pass⟩ := (facts pp).2 x m
  obtain ⟨-, all⟩ := complete_of (R := classRelation) (read := reader pp.spec) (s := pp.spec.resolvedText) (sep := pure (some pp.separators)) pp (Tie.unwire pp.toPublicParameters) (valid pp)
  have old := providers_of pp.bare _ _ _ (l := l) (b := b) (u := u) (φ := fun P => P.QueryBound (2 ^ 55) ∧ P.Complete) (fun y m => ⟨few_plain (all _ y m).1, complete_plain (all _ y m).2⟩) _ ⟨x, m, rfl⟩
  refine ⟨few cheap old.1 links, fun bound => complete (fit pp l b u x m) old.2 ?_, fun _ _ _ _ _ _ _ y => slot _ y⟩
  rw [isValid_eq]; set_option smartUnfolding false in exact pass bound

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides in
/-- **Zero knowledge.** -/
theorem conceals (e : b = pp.bound) : let P := plain pp l b u; ∀ chosen, b.Covers chosen → ∃ simulator, ∀ provider ∈ P.batchProviders, ∀ steps,
    (provider.stateful chosen).Hides P.batchArgument.index simulator steps (Batched.sharp chosen.links) := by
  intro P chosen covered
  obtain ⟨S, each⟩ : ∃ S, ∀ y ∈ pp.translated.provers pp.proverDescription .univ, ∀ N, HidesAfter (pp.translated.batchProver pp.onTensors.IsValid y.1 chosen .univ) S 1 pp.translated.iop.generateKeys N (Hand.handAt (2 ^ 51) chosen.links) := by
    obtain ⟨V, chose, meant⟩ := Core.reads pp.toSeparatedParameters
    rw [show pp.translated = _ from chose.interpret _]
    obtain ⟨S, k⟩ := Hand.interp_hidesAt chose.is pp.proverPasses pp.separators (e ▸ covered) meant (pure true)
    exact ⟨_, fun y m N n q j session keys Q a c => (Extra.Transport.hides Without.one_reads (k _ y m N) n q j session keys Q a c).mono
      (add_le_add (Hand.handAt_mono ((Hand.most_le chose.is).trans (Hand.queries_le _)) le_rfl (min_le_left ..)) le_rfl)⟩
  refine ⟨Coupled.simulator (shown P.iop) (along (encode pp.spec.resolvedText)) answer S, ?_⟩
  rintro _ ⟨x, m, rfl⟩ N
  refine hides_one (picked 1 (ε := Hand.handAt (2 ^ 51) chosen.links) (fun _ => (keys_made pp.toSeparatedParameters none l b u).1) (fun _ => hides (fit pp l b u x m) ?_) fun _ _ _ => .inr (Batched.handAt_sharp ..))
  rw [isValid_eq]; erw [batch_eq]; exact each x m N
end Proofs.Family.Staged
