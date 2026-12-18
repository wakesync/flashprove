-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Protocols
import Proofs.Bridge.Stated.Core
import Proofs.Stated.Published
import Proofs.Stated.PublishedGames
import Proofs.Goals.CoreComplete
/-! The theorems at the head of the page say what their earlier forms say. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
/-- One draw or two give the same law, and few queries (Proofs/Bridge/OnceBoxes). -/
def Drawn : Prop := ∀ files n, ∀ x ∈ ((publishedProtocols files).protocol n).provers, Once x.provers
open Surface.ProtocolName
variable {claim : ProtocolClaim} {P : ExplicitProtocol claim} {s : KL.Dsl.Spec}
theorem nonempty_iff : P.argumentProvers.Nonempty ↔ P.slim.provers.Nonempty := ⟨fun ⟨_, x, m, _⟩ => ⟨_, x, m, rfl⟩, fun ⟨_, x, m, _⟩ => ⟨_, x, m, rfl⟩⟩
theorem supports_at (e : s = claim.spec) {n} : (∃ key, ∀ M B r, classRelation.Holds claim.spec M B r → r.text.length + B.addedTokens < n → P.batchArgument.Serves key [some r]) ↔
    ∃ key, ∀ M B r, (Surface.classRelation s).Holds M B r → r.text.length + B.addedTokens < n → P.slim.argument.Supports key [some r] := by
  subst e; exact exists_congr fun key => forall₅_congr fun _ _ _ _ _ => (keysOf_fits.supports ..).symm
attribute [local irreducible] drawSalts withWorkFallback in
theorem serve_iff (o : ∀ x ∈ P.provers, Once x.provers) (e : s = claim.spec) : (∀ prover ∈ P.argumentProvers, prover.QueryBound (2 ^ 55) ∧ (∀ bound, prover.Complete bound) ∧
      ∀ hash key state batch proof part next, ((proof, part), next) ∈ ((prover.prove key state batch).run hash).support → ∀ slot < 2 ^ 32, slotNumber (part slot).1 = slot) ↔
    ∀ H ∈ P.slim.provers, let prover := P.slim.argumentProver H
      prover.QueryBound (2 ^ 55) ∧ (∀ bound, prover.IsComplete bound) ∧
      ∀ hash p key state batch proof part next, ((proof, part), next) ∈ ((prover.prove p key state batch).run hash).support → ∀ slot < 2 ^ 32, slotNumber (part slot).1 = slot := by
  subst e
  refine provers_iff fun x m => ?_
  rw [argumentProver_eq]
  let c := same (R := classRelation) (H := x.provers) (j := x.join) claim.spec P.model P.constraints (encode claim.spec)
  refine and_congr ((prover_bound keysOf_fits).trans (once_bound _ _ _ _ (o x m))) (and_congr ⟨fun k b => c.complete.1 ((prover_complete keysOf_fits).1 (k _)), fun k b => (prover_complete keysOf_fits (b := b.new)).2 (c.complete.2 (k _))⟩
    (.trans (forall_congr' fun _ => ⟨fun k p key => k (p, key), fun k (p, key) => k p key⟩) (c.parts (old_onto _ _ _ _) (φ := fun part => ∀ slot < 2 ^ 32, slotNumber (part slot).1 = slot))))
theorem complete_iff (o : Drawn) : Stated.publishedArgumentsAreComplete ↔ ∀ files (name : Surface.ProtocolName), let P := Surface.publishedProtocols files name; let A := P.argument
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧ (∀ C C' r proof opening, (P.iop.checkAll C C' r proof opening).run.toRandomized.QueryBound (2 ^ 49)) ∧
      ∀ n size, (n, size) ∈ name.claim.lengthsAndBatchSizes → ∃ key, ∀ M B r, (Surface.classRelation P.spec).Holds M B r → r.text.length + B.addedTokens < n → A.Supports key [some r]) ∧
    (¬ name.IsRestricted → P.provers.Nonempty) ∧ ∀ H ∈ P.provers, let prover := P.argumentProver H
      prover.QueryBound (2 ^ 55) ∧ (∀ bound, prover.IsComplete bound) ∧
      ∀ hash p key state batch proof part next, ((proof, part), next) ∈ ((prover.prove p key state batch).run hash).support → ∀ slot < 2 ^ 32, slotNumber (part slot).1 = slot :=
  forall_congr' fun files => forall_old.trans (forall_congr' fun n => and_congr
    (and_congr (index_bound generateKeys_eq) (and_congr all_bound ⟨fun k l z m => (supports_at n.spec_eq).1 (k l (n.mem_lengths.2 ⟨z, m⟩)),
      fun k l m => let ⟨z, m⟩ := n.mem_lengths.1 m; (supports_at n.spec_eq).2 (k l z m)⟩))
    (and_congr (imp_congr n.restricted_iff.not nonempty_iff) (serve_iff (o files _) n.spec_eq)))
theorem hides_iff (o : ∀ x ∈ P.provers, Once x.provers) (e : s = claim.spec) {b : Surface.ProofBound} : (∃ S, ∀ prover ∈ P.argumentProvers, ∀ steps, (prover.stateful b.chosen).IsZeroKnowledge P.batchArgument.index S steps (zeroKnowledgeError b.links)) ↔
    ∃ S, ∀ H ∈ P.slim.provers, ((P.slim.argumentProver H).stateful b).IsZeroKnowledge P.slim.argument.index S (zeroKnowledgeError b.links) := by
  subst e
  have k := keysOf_fits (P := P)
  have c (x : JoiningProvers P.iop) (_ : x ∈ P.provers) := same (R := classRelation) (H := x.provers) (j := x.join) claim.spec P.model P.constraints (encode claim.spec)
  refine ⟨fun ⟨S, h⟩ => ⟨S.pull (keysOf P).old, ?_⟩, fun ⟨S, h⟩ => ⟨S.pull (keysOf P).new, ?_⟩⟩
  · rintro _ ⟨x, m, rfl⟩
    exact (c x m).zk.1 (stateful_eq k b ▸ zk_pull_all k.back k.index (h _ ⟨x, m, rfl⟩) :)
  · rintro _ ⟨x, m, rfl⟩ N t t' j A
    have := (c x m).zk.2 (h _ ⟨x, m, rfl⟩)
    refine (zk_push k.back k.index (stateful_eq k b ▸ this) N t t' j A).trans ?_
    have : ((min j N : ℕ) : ℝ≥0∞) ≤ j := by exact_mod_cast min_le_left ..
    unfold zeroKnowledgeError; dsimp only; gcongr
theorem zeroKnowledge_iff (o : Drawn) : Stated.publishedArgumentsAreZeroKnowledge ↔ Surface.New.publishedArgumentsAreZeroKnowledge :=
  forall_congr' fun files => forall_old.trans (forall_congr' fun n => ⟨fun k b c => (hides_iff (o files _) n.spec_eq).1 (k _ (n.covers_iff.1 c)),
    fun k b c => (hides_iff (o files _) n.spec_eq (b := b.new)).2 (k _ (n.covers_iff.2 c))⟩)
theorem keys_at {P : HolographicProtocol} {h} : (∀ keys ∈ P.generateKeys.evaluate h, ∀ p, ∀ check ∈ [P.keyPasses p (keys.indexKey p), P.weights.keyPasses keys.commitKeys.weights, P.safeguard.keyPasses keys.commitKeys.safeguard], check.evaluate h = true) ↔
    let keys := P.slim.generateKeys.evaluate h
    ∀ p, (P.slim.keyPasses p (keys.verifierKey p)).evaluate h = true ∧ (P.weights.keyPasses keys.modelKey).evaluate h = true ∧ (P.safeguard.keyPasses keys.constraintsKey).evaluate h = true := by
  simp only [keys_mem generateKeys_eq, forall_eq, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, keyPasses_eq]
theorem keys_new (c : Stated.publishedArgumentsAreComplete) (k : Stated.publishedKeysPass) : Surface.New.publishedKeysPass := fun files n h =>
  have ⟨l, m⟩ : ∃ l, l ∈ n.old.claim.lengths := by cases n <;> exact ⟨_, .head _⟩
  have ⟨p, _⟩ := (c files n.old).1.2.2 l m
  have k := keys_at.1 (k files n.old h)
  ⟨fun p => (k p).1, checkKey_as ▸ (k p).2.1, checkKey_as ▸ (k p).2.2⟩
theorem keys_old (k : Surface.New.publishedKeysPass) : Stated.publishedKeysPass := fun files => forall_old.2 fun n h => keys_at.2 fun p => ⟨(k files n h).1 p, by have := (k files n h).2; dsimp only [Surface.publishedProtocols] at this; simp only [checkKey_as] at this; exact this⟩
theorem evaluate_map' {α β} (f : α → β) (a : DeterministicAlgorithm α) (h) : (f <$> a).evaluate h = f (a.evaluate h) := DeterministicAlgorithm.evaluate_bind ..
theorem pass_iff {P : HolographicProtocol} {Secret} (S : Encoding Secret) (r : Surface.Role) (h C) (own : SecretStrings) :
    ((P.slim.acceptsCommitString (S.as r) C (own.key, own.commitString)).evaluate h = true ∧ ∀ link ∈ own.link,
      ((P.slim.commitmentScheme (S.as r) id).links own.key (S.split C own.commitString).1 (S.split C link).1 (S.split C link).2).evaluate h = true) ↔
    (S.keyPasses own.key).evaluate h = true ∧ (S.verify r.flag false P.drawString own.key (S.split C own.commitString).1 (S.split C own.commitString).2).evaluate h = true ∧
      ∀ link ∈ own.link, (S.verify r.flag true P.drawString own.key (S.split C link).1 (S.split C link).2).evaluate h = true := by
  rw [accepts_as, show (P.slim.commitmentScheme (S.as r) id).links = _ from congrArg (fun x => x.2.2) (calls_eq (P := P) S r id)]
  simp only [Encoding.passes, Encoding.split, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_true, true_and, and_assoc]
theorem inSteps_iff : Goal.checkAllInSteps ↔ Surface.New.checkAllInSteps := by
  refine ⟨fun k Q => ?_, fun k P h C C' r p key π o => ?_⟩
  · obtain ⟨P, rfl⟩ := slim_onto Q
    intro h C C' r p key π (s, o)
    have := k P h C C' r p key (π.old C' s) o
    simp only [bind_pure_comp, evaluate_map', true_and] at this
    dsimp only; rw [all_old, keyPasses_eq]
    exact this.trans (and_congr_right' (and_congr (pass_iff _ .weights ..).symm (and_congr_left' (pass_iff _ .safeguard ..).symm)))
  · have := k P.slim h C C' r p key π.new (π.slotString, o)
    dsimp only at this; rw [keyPasses_eq] at this
    simp only [bind_pure_comp, evaluate_map']; rw [all_new]
    exact (guard_passes ..).trans (and_congr_right' (this.trans (and_congr_right' (and_congr (pass_iff _ .weights ..) (and_congr_left' (pass_iff _ .safeguard ..))))))
end Statements.Bridge
