-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Argument
import Proofs.Earlier.Page.ArgumentGames
import Proofs.Bridge.Base
/-! The arguments of the page, from those that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

@[reducible] def Surface.ProofBound.chosen (b : Surface.ProofBound) : ChosenProofBound := { links := b.links, batches := b.batches }
@[reducible] def ChosenProofBound.new (b : ChosenProofBound) : Surface.ProofBound := { links := b.links, batches := b.batches }
@[reducible] def IndexedRelation.at (R : IndexedRelation) (s : R.Spec) : Surface.Relation :=
  { R with IsModel := R.IsModel s, AreConstraints := R.AreConstraints s, IsValid := R.IsValid s }
@[reducible] def CommitmentScheme.linked {S K C P} (A : CommitmentScheme S K C P) (links : K → C → C → P → DeterministicAlgorithm Bool) : Surface.CommitmentScheme S K C P := { A with links }
/-- The three algorithms of a scheme on the page. -/
abbrev CommitmentScheme.Calls {S K C P} (A : CommitmentScheme S K C P) := (K → C → S → A.Opening → DeterministicAlgorithm Bool) × (K → C → P → DeterministicAlgorithm Bool) × (K → C → C → P → DeterministicAlgorithm Bool)
@[reducible] def CommitmentScheme.called {S K C P} (A : CommitmentScheme S K C P) (c : A.Calls) : Surface.CommitmentScheme S K C P := ⟨A.Opening, c.1, c.2.1, c.2.2⟩
/-- Keys without their names, from an indexer that doesn't refuse. -/
structure BatchArgument.Keying {R} (A : BatchArgument R) where
  (PK VK : Type)
  pk : A.KeyName → PK → A.ProverKey
  vk : A.KeyName → VK → A.VerifierKey
  pk' : A.ProverKey → PK
  vk' : A.VerifierKey → VK
  index : DeterministicAlgorithm (Surface.KeySet A.KeyName A.CommitKey PK VK)
  Supports : A.KeyName → List (Option R.Request) → Prop
  ms : A.model.Calls
  cs : A.constraints.Calls
variable {R : IndexedRelation} {A : BatchArgument R}
@[reducible] def BatchArgument.Keying.old (y : A.Keying) (k : Surface.KeySet A.KeyName A.CommitKey y.PK y.VK) : A.Keys :=
  ((k.modelKey, k.constraintsKey), fun n => (y.pk n (k.proverKey n), y.vk n (k.verifierKey n)))
@[reducible] def BatchArgument.Keying.new (y : A.Keying) (k : A.Keys) : Surface.KeySet A.KeyName A.CommitKey y.PK y.VK :=
  ⟨k.modelKey, k.constraintsKey, fun n => y.pk' (k.proverKey n), fun n => y.vk' (k.verifierKey n)⟩
structure BatchArgument.Keying.Fits (y : A.Keying) : Prop where
  back : ∀ k, y.new (y.old k) = k
  onto : ∀ k, ∃ n k', y.pk n k' = k
  index : A.index = (some ∘ y.old) <$> y.index
  supports : ∀ p b, y.Supports p b ↔ A.Serves p b
  calls : y.ms = (A.model.opens, A.model.verify, A.linksModel) ∧ y.cs = (A.constraints.opens, A.constraints.verify, A.linksConstraints)
@[reducible] def BatchArgument.Keying.argument (y : A.Keying) : Surface.BatchArgument (R.at A.spec) :=
  { A with model := A.model.called y.ms, constraints := A.constraints.called y.cs, ProverKey := y.PK, VerifierKey := y.VK, index := y.index, Supports := y.Supports, verify n k := A.verify (y.vk n k) }
@[reducible] def BatchArgument.Prover.new (p : A.Prover) (y : A.Keying) : y.argument.Prover :=
  { p with prove n k := p.prove (y.pk n k) }

namespace Bridge
theorem admits_eq {α} (b : Surface.ProofBound) : b.Admits (α := α) = b.chosen.Admits := by
  funext earlier x; cases x <;> rfl
theorem prob_map {α β : Type} (a : RandomizedAlgorithm α) (f : α → β) (g : β → RandomizedAlgorithm Prop) (U) : Prob ((f <$> a) >>= g) U = Prob (a >>= fun x => g (f x)) U := by
  rw [bind_map_left]
section
variable {K K₀ : Type} {index : DeterministicAlgorithm K} {index₀ : DeterministicAlgorithm (Option K₀)} {f : K → K₀} {g : K₀ → K}
/-- A game behind the indexer, in both forms. -/
theorem game_old (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {α : Type} {t} {A : K → Bounded t α} {G₀ G U} (same : ∀ k x tr, G ((k, x), tr) = G₀ (some (f k, x), tr)) :
    Prob (α := Prop) ((Surface.afterIndexer index A).withTrace >>= G) U = Prob ((afterIndexer index₀ (A ∘ g)).withTrace >>= G₀) U := by
  rw [after_old gf e, prob_map]; exact congrArg (Prob · _) (bind_congr fun ((k, x), tr) => same ..)
theorem game_new (e : index₀ = (some ∘ f) <$> index) {α : Type} {t} {A : K₀ → Bounded t α} {G₀ G U} (same : ∀ k x tr, G₀ (some (f k, x), tr) = G ((k, x), tr)) :
    Prob (α := Prop) ((afterIndexer index₀ A).withTrace >>= G₀) U = Prob ((Surface.afterIndexer index (A ∘ f)).withTrace >>= G) U := by
  rw [after_new e, prob_map]; exact congrArg (Prob · _) (bind_congr fun ((k, x), tr) => same ..)
variable {Secret Key Cm Pf : Type} {S : CommitmentScheme Secret Key Cm Pf} {ck : K₀ → Key} {E ε l}
attribute [local irreducible] Prob in
theorem binding_iff (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) : S.Binding index₀ ck E ε ↔ (S.linked l).IsBinding index (fun k => ck (f k)) E ε :=
  forall₂_congr fun _ _ => ⟨fun h a => (game_old gf e fun _ (_, _) _ => rfl).trans_le (h ⟨_, a.firstStage ∘ _, a.secondStage⟩),
    fun h a => (game_new e fun _ (_, _) _ => rfl).trans_le (h ⟨_, a.committer ∘ _, a.prover⟩)⟩
attribute [local irreducible] Prob in
theorem proofs_iff (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {M} : S.ProofsKnowledgeSound index₀ ck M E ε ↔ (S.linked l).HasKnowledgeSoundProofs index (fun k => ck (f k)) M E ε :=
  forall₂_congr fun _ _ => ⟨fun h a => (game_old gf e fun _ (_, _) _ => rfl).trans_le (h ⟨_, a.firstStage ∘ _, a.secondStage⟩),
    fun h a => (game_new e fun _ (_, _) _ => rfl).trans_le (h ⟨_, a.committer ∘ _, a.prover⟩)⟩
theorem keys_mem (e : index₀ = (some ∘ f) <$> index) {h k} : k ∈ index₀.evaluate h ↔ k = f (index.evaluate h) := by
  rw [e, show (some ∘ f) <$> index = index >>= fun x => pure (some (f x)) from rfl, DeterministicAlgorithm.evaluate_bind]
  exact Option.mem_some_iff.trans eq_comm
theorem index_bound (e : index₀ = (some ∘ f) <$> index) {t} : index₀.toRandomized.QueryBound t ↔ index.toRandomized.QueryBound t := by
  subst e
  induction index generalizing t with
  | done => rfl
  | query i next ih => cases t; exacts [.rfl, forall_congr' fun a => ih a]
end
variable {y : A.Keying}
attribute [local irreducible] CommitmentScheme.Binding Surface.CommitmentScheme.IsBinding CommitmentScheme.ProofsKnowledgeSound Surface.CommitmentScheme.HasKnowledgeSoundProofs in
theorem argument_binding (k : y.Fits) {E E' ε} : A.Binding E E' ε ↔ y.argument.IsBinding E E' ε := by
  cases y; obtain ⟨⟨⟩, ⟨⟩⟩ := k.calls
  exact and_congr (and_congr (binding_iff k.back k.index) (binding_iff k.back k.index)) (and_congr (proofs_iff k.back k.index) (proofs_iff k.back k.index))
attribute [local irreducible] Prob in
theorem argument_sound (k : y.Fits) {E E' ε} : A.KnowledgeSound E E' ε ↔ y.argument.IsKnowledgeSound E E' ε := by
  cases y; obtain ⟨⟨⟩, ⟨⟩⟩ := k.calls
  exact forall₂_congr fun _ _ => ⟨fun h a => (game_old k.back k.index fun _ ((_, _), _) _ => rfl).trans_le (h ⟨_, a.firstStage ∘ _, a.secondStage⟩),
    fun h a => (game_new k.index fun _ ((_, _), _) _ => rfl).trans_le (h ⟨_, a.committer ∘ _, a.prover⟩)⟩
variable {p : A.Prover}
theorem prover_bound (k : y.Fits) {t} : p.QueryBound t ↔ (p.new y).QueryBound t :=
  and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h _ _ => h _, fun h key => let ⟨n, k', e⟩ := k.onto key; e ▸ h n k'⟩))
theorem stateful_eq (k : y.Fits) (b : Surface.ProofBound) : (p.new y).stateful b = (p.stateful b.chosen).pull y.old := by
  unfold Surface.BatchArgument.Prover.stateful BatchArgument.Prover.stateful
  dsimp only [StatefulProver.pull]
  congr 1
  · funext keys state step batch; rcases step with _ | ⟨_, _⟩ <;> rfl
  · funext ⟨(w, g), _⟩ earlier step batch
    dsimp only; rw [admits_eq]; simp only [← k.supports]
theorem latest_eq (first) (l) : y.argument.latest first l = A.latest first l := by
  induction l generalizing first with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_, _ | _⟩ <;> exact ih _
theorem prover_complete (k : y.Fits) {b : Surface.ProofBound} : p.Complete b.chosen ↔ (p.new y).IsComplete b := by
  cases y; obtain ⟨⟨⟩, ⟨⟩⟩ := k.calls
  refine forall_congr' fun h => ?_
  simp only [keys_mem k.index, forall_eq]
  refine and_congr_right' ⟨fun c secrets first earlier step response m => ?_, fun c t n session view v earlier step response pre => ?_⟩
  · revert secrets; rw [stateful_eq k]; intro secrets m
    obtain ⟨t, n, session, -, view, v, rfl, e⟩ := runs_pull.1 m
    have := c t n session view v earlier step response (e ▸ List.prefix_rfl)
    rw [latest_eq]; rcases step with _ | ⟨_, _⟩ <;> rcases response with _ | ⟨_, _⟩ <;> exact this
  · revert c; rw [stateful_eq k]; intro c
    have := c session.secrets view.key earlier step response (runs_prefix (runs_pull.2 ⟨t, n, session, rfl, view, v, rfl, rfl⟩) pre)
    rw [latest_eq] at this; rcases step with _ | ⟨_, _⟩ <;> rcases response with _ | ⟨_, _⟩ <;> exact this
end Bridge
end Statements
