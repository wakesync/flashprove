-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Boxes
import Statements.Surface.Refined
import Proofs.Bridge.Checks
import Proofs.Bridge.Names
import Proofs.Bridge.Once
/-! One protocol and the list of protocols, in both forms. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
@[reducible] def PublishedExtractors.new (X : PublishedExtractors) : Surface.PublishedExtractors := ⟨fun n => X.model n.old, fun n => X.constraints n.old⟩
@[reducible] def Surface.PublishedExtractors.old (X : Surface.PublishedExtractors) : Statements.PublishedExtractors := ⟨fun n => X.model n.new, fun n => X.constraints n.new⟩
theorem Surface.PublishedExtractors.new_old (X : Surface.PublishedExtractors) : X.old.new = X := by
  cases X; simp only [Statements.PublishedExtractors.new, Surface.ProtocolName.new_old]
@[reducible] def PublishedProtocols.new (S : PublishedProtocols) : Surface.PublishedProtocols := fun n => (S.protocol n.old).slim
namespace Bridge
theorem box_eq (files) : Surface.publishedProtocols files = (publishedProtocols files).new := rfl
theorem forall_old {φ : Published → Prop} : (∀ n, φ n) ↔ ∀ n : Surface.ProtocolName, φ n.old := ⟨fun k _ => k _, fun k n => n.old_new ▸ k n.new⟩
/-- A game without an indexer. -/
theorem alone_iff {C Q : Type} {t} {φ : ∀ St : Type, (Unit → Bounded t (C × St)) → (St → Q) → Prop} :
    (∀ a : StatefulAdversary Unit C t Q, φ _ a.committer a.prover) ↔ ∀ a : Surface.StatefulAdversary Unit C t Q, φ _ a.firstStage a.secondStage :=
  ⟨fun h a => h ⟨_, a.firstStage, a.secondStage⟩, fun h a => h ⟨_, a.committer, a.prover⟩⟩
attribute [local irreducible] Prob in
theorem bindsTo_iff {S Q V : Type} {commit : S → Q → DeterministicAlgorithm Commitment} {value : S → V} {E ε} : BindingToValues commit value E ε ↔ Surface.BindsToValues commit value E ε :=
  forall₂_congr fun _ _ => ⟨fun h a => h ⟨_, a.firstStage, a.secondStage⟩, fun h a => h ⟨_, a.committer, a.prover⟩⟩
attribute [local irreducible] Prob in
theorem strings_iff {P : HolographicProtocol} {Secret V : Type} {S : Encoding Secret} (o : Surface.Role) {M : V → Prop} {E ε} : P.StringsKnowledgeSound S o.flag M E ε ↔ P.slim.StringsAreKnowledgeSound (S.as o) M E ε := by
  unfold Surface.HolographicIOP.StringsAreKnowledgeSound; rw [accepts_as]
  exact forall₂_congr fun _ _ => ⟨fun h a => (game_old new_old generateKeys_eq fun _ (_, _) _ => rfl).trans_le (h ⟨_, a.firstStage ∘ _, a.secondStage⟩),
    fun h a => (game_new generateKeys_eq fun _ (_, _) _ => rfl).trans_le (h ⟨_, a.committer ∘ _, a.prover⟩)⟩
/-- A game with an adaptive second stage: messages go over by m and back by m'. -/
theorem adaptive_iff {C M M₀ Y : Type} {tC tP k} {ε : ℝ≥0∞} (m : M → M₀) (m' : M₀ → M) {v : C → M → DeterministicAlgorithm Y} {v₀ : C → M₀ → DeterministicAlgorithm Y}
    {W : C → Trace → M → Y → Prop} {W₀ : C → Trace → M₀ → Y → Prop} (a : ∀ c x, v₀ c (m x) = v c x) (a' : ∀ c x, v c (m' x) = v₀ c x)
    (b : ∀ c tr x y, W₀ c tr (m x) y ↔ W c tr x y) (b' : ∀ c tr x y, W c tr (m' x) y ↔ W₀ c tr x y) :
    (∀ A : StatefulAdversary Unit C tC (BoundedAdaptive tP k M₀ Y), Prob (do
        let ((c, state), tr) ← (A.committer ()).val.withTrace
        let l ← (A.prover state).val.run (v₀ c)
        pure (∃ x ∈ l, W₀ c tr x.1 x.2)) {won | won} ≤ ε) ↔
      ∀ A : Surface.StatefulAdversary Unit C tC (Surface.BoundedAdaptive tP k M Y), Prob (do
        let ((c, state), tr) ← (A.firstStage ()).val.withTrace
        let l ← (A.secondStage state).val.submissions (v c)
        pure (∃ x ∈ l, W c tr x.1 x.2)) {won | won} ≤ ε := by
  refine ⟨fun h A => le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun ((c, st), tr) => ?_)) (h ⟨_, A.firstStage, fun s => ⟨(A.secondStage s).1.old m, (bound_old m).2 (A.secondStage s).2⟩⟩),
    fun h A => le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun ((c, st), tr) => ?_)) (h ⟨_, A.committer, fun s => ⟨(A.prover s).1.new m', (bound_new m').2 (A.prover s).2⟩⟩)⟩
  · dsimp only; rw [run_old, bind_map_left, show v₀ c ∘ m = v c from funext (a c)]
    exact bind_congr fun l => congrArg pure (propext (by simp only [List.mem_map, exists_exists_and_eq_and, Prod.map, id, b]))
  · dsimp only; rw [submissions_new, bind_map_left, show v c ∘ m' = v₀ c from funext (a' c)]
    exact bind_congr fun l => congrArg pure (propext (by simp only [List.mem_map, exists_exists_and_eq_and, Prod.map, id, b']))
section
variable {claim : ProtocolClaim} {P : ExplicitProtocol claim} {s : KL.Dsl.Spec}
abbrev keysOf (P : ExplicitProtocol claim) : P.batchArgument.Keying := keying (R := classRelation) claim.spec P.model P.constraints (encode claim.spec)
theorem keysOf_fits : (keysOf P).Fits := fits (R := classRelation) claim.spec P.model P.constraints (encode claim.spec)
theorem argument_eq : P.slim.argument = (keysOf P).argument := rfl
abbrev stepsOf (x : JoiningProvers P.iop) := drawnOnce (R := classRelation) x.provers x.join claim.spec P.model P.constraints (encode claim.spec)
theorem argumentProver_eq (x : JoiningProvers P.iop) : P.slim.argumentProver (x.provers.slim x.join) = (stepsOf x).prover := rfl
theorem isValid_eq (e : s = claim.spec) : P.slim.IsValid = P.IsValid := by subst e; rfl
theorem provers_iff {φ : P.batchArgument.Prover → Prop} {ψ : P.slim.iop.Provers → Prop} (k : ∀ x ∈ P.provers, φ (P.iop.argumentProver x.provers x.join) ↔ ψ (x.provers.slim x.join)) :
    (∀ p ∈ P.argumentProvers, φ p) ↔ ∀ H ∈ P.slim.provers, ψ H :=
  ⟨fun h _ ⟨x, m, e⟩ => e ▸ (k x m).1 (h _ ⟨x, m, rfl⟩), fun h _ ⟨x, m, e⟩ => e ▸ (k x m).2 (h _ ⟨x, m, rfl⟩)⟩
theorem oneProof_iff (e : s = claim.spec) {E E' ε} : P.batchArgument.Binding E E' ε ∧ P.batchArgument.KnowledgeSound E E' ε ↔
    P.slim.argument.IsBinding E E' ε ∧ P.slim.argument.IsKnowledgeSound E E' ε := by
  subst e; exact and_congr (argument_binding keysOf_fits) (argument_sound keysOf_fits)
end
section
variable {S : PublishedProtocols} {X : PublishedExtractors}
def oldSubmission (x : S.new.Submission) : S.Submission := ⟨x.name.old, x.request, oldProof (x.proof.old x.safeguardCommitment x.part.1), x.part.2⟩
def newSubmission (x : S.Submission) : S.new.Submission := ⟨x.1.new, x.2.2.1.strings.safeguardCommitment, x.2.1, (newProof (P := (S.protocol x.1.new.old).iop) (x.1.old_new.symm ▸ x.2.2.1)).new, x.2.2.1.strings.slotString, x.2.2.2⟩
theorem old_newSubmission (x : S.Submission) : oldSubmission (newSubmission x) = x := by
  obtain ⟨n, r, π, o⟩ := x; cases n <;> rfl
theorem respond_eq (C) (x : S.new.Submission) : S.respond C (oldSubmission x) = S.new.respond C x := congrArg decides (all_old ..).symm
theorem succeeds_iff {l C} {named : Fin l → Commitment} {tr} (x : S.new.Submission) : S.ExtractionSucceeds X C named tr (oldSubmission x) ↔ S.new.ExtractionSucceeds X.new C named tr x := by
  have k (s) (e : s = x.name.old.claim.spec) : S.ExtractionSucceeds X C named tr (oldSubmission x) ↔ ∃ M ∈ X.new.model x.name C tr, KL.Eval.IsMember s M ∧ x.request.MeetsScore s M ∧
      (x.safeguardCommitment ∈ Set.range named → ∃ B ∈ X.new.constraints x.name x.safeguardCommitment tr, ∃ y, encode s y = x.request ∧ (Surface.classRelation s).Holds M B y) := by subst e; rfl
  exact k _ x.name.spec_eq
attribute [local irreducible] Prob in
theorem many_iff {ε} : S.KnowledgeSoundForMany X ε ↔ S.new.AreKnowledgeSoundForMany X.new ε := by
  refine forall₄_congr fun l tC tP k => ?_
  have := adaptive_iff (C := Commitment × (Fin l → Commitment)) (tC := tC) (tP := tP) (k := k) (ε := ε l tC tP k) oldSubmission newSubmission (v := fun c => S.new.respond c.1) (v₀ := fun c => S.respond c.1)
    (W := fun c tr x y => y = true ∧ ¬ S.new.ExtractionSucceeds X.new c.1 c.2 tr x) (W₀ := fun c tr x y => y = true ∧ ¬ S.ExtractionSucceeds X c.1 c.2 tr x)
    (fun _ => respond_eq _) (fun _ x => by rw [← respond_eq, old_newSubmission]) (fun _ _ x _ => by rw [succeeds_iff]) fun _ _ x _ => by rw [← succeeds_iff, old_newSubmission]
  have e {M : Type} (l : List (M × Bool)) (φ : M → Prop) : (∃ x ∈ l, x.2 = true ∧ φ x.1) = ∃ x, (x, true) ∈ l ∧ φ x := propext ⟨fun ⟨(x, _), m, rfl, u⟩ => ⟨x, m, u⟩, fun ⟨_, m, u⟩ => ⟨_, m, rfl, u⟩⟩
  refine .trans (forall_congr' fun _ => iff_of_eq (congrArg (Prob · _ ≤ _) ?_)) (this.trans (forall_congr' fun _ => iff_of_eq (congrArg (Prob · _ ≤ _) ?_)))
  · exact bind_congr fun (((_, _), _), _) => bind_congr fun l => congrArg pure (e l _).symm
  · exact bind_congr fun (((C, named), _), tr) => bind_congr fun l => congrArg pure (e l (¬ S.new.ExtractionSucceeds X.new C named tr ·))
theorem interoperable_iff : X.Interoperable ↔ X.new.AreInteroperable S.new := by
  unfold PublishedExtractors.Interoperable Surface.PublishedExtractors.AreInteroperable
  simp only [Surface.ProtocolName.definition_eq, Surface.ProtocolName.weights_iff, Surface.ProtocolName.safeguard_iff]
  exact forall_old.trans (forall_congr' fun _ => forall_old)
abbrev _root_.Statements.Surface.PublishedProtocols.AreRefinedKnowledgeSound (S : Surface.PublishedProtocols) (X : Surface.PublishedExtractors) : Prop :=
  X.AreInteroperable S ∧ S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name, (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)
theorem refined_iff : X.Interoperable ∧ S.AreKnowledgeSound X ↔ S.new.AreRefinedKnowledgeSound X.new := by
  unfold PublishedProtocols.AreKnowledgeSound Surface.PublishedProtocols.AreRefinedKnowledgeSound Surface.ExplicitProtocol.IsRefinedKnowledgeSound
  rw [← many_iff, ← interoperable_iff, forall_old]
  dsimp only
  simp only [oneProof_iff (Surface.ProtocolName.spec_eq _), strings_iff .weights, strings_iff .safeguard, bindsTo_iff, ← Surface.ProtocolName.spec_eq, forall_and]
  exact ⟨fun ⟨a, b, d⟩ => ⟨a, d, b⟩, fun ⟨a, d, b⟩ => ⟨a, b, d⟩⟩
end
end Bridge
end Statements
