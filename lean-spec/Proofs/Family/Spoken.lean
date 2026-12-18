-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.LinkedBoxes
import Statements.Code.RestrictedBoxes

/-! The provers of the published protocols. -/
open Statements Classical
/-- **The provers are those of Prover/Overview** on these rooms (Roster.Built.spoken, Roster.Built.twinPlans). -/
def Readable.Spoken (n : Published) (rooms : Σ last, Fin (last + 1) → Room) (files : AuxiliaryFiles) : Prop :=
  ∃ S : Roster, rooms = ⟨_, S.room⟩ ∧ ∃ b : S.Built files.circuits,
    (publishedProtocols files).protocol n = (b.expanded (n ∉ Published.restricted)).protocol n.claim ∧
    (restrictedProvers files n).pairs = {y | ∃ z ∈ b.closed.marked S.restricted, y ≍ z} ∧
    ∀ R ∈ (S.room 0).root, ∃ proofs, (PublishedSameWeights.claim n).proofs = proofs ∧ ∃ root : S.HasRoot R proofs, ∃ total, sameWeightsProtocols files n = (b.expandedTwin root (n ∈ Published.restricted) total).protocol n.claim
theorem Statements.Published.spoken (n : Published) [x : n.Expands] (files) : Readable.Spoken n n.rooms files :=
  ⟨_, n.rooms_eq, _, (dif_pos x).trans (n.protocol_eq files _), Set.ext fun _ => ⟨(·.2), (⟨x, ·⟩)⟩, fun _ m => by cases n.hasRoot.named.1.symm.trans m; exact ⟨_, congrArg (·.proofs) n.twin_eq', _, _, (dif_pos x).trans (n.twin_eq files _)⟩⟩
/-- **So are the joint and the linked provers**: they run the plans of these names. -/
def Readable.SpokenTogether (files : AuxiliaryFiles) : Prop := ∀ last (name : Fin (last + 1) → Published), let part i := name i ∈ Published.restricted
  ∃ S : Fin (last + 1) → Roster, ∃ b : ∀ i, (S i).Built files.circuits, ∃ R : _ → Rooted, ∃ proofs : _ → ℕ, (∀ i, (PublishedSameWeights.claim (name i)).proofs = proofs i) ∧ ∃ root : ∀ i, (S i).HasRoot (R i) (proofs i), ∃ total : ∀ i, ¬part i → (b i).closed.Whole,
    (∀ i, (name i).rooms = ⟨_, (S i).room⟩ ∧ (publishedProtocols files).protocol (name i) = ((b i).expanded (¬part i)).protocol (name i).claim ∧
      sameWeightsProtocols files (name i) = ((b i).expandedTwin (root i) (part i) (total i)).protocol (name i).claim) ∧
    (publishedProtocols files).jointProvers name ≍ jointAt (b · |>.closed) id ∧ ∃ plans : ∀ i, _, ∀ number, (linkedProvers files name number).on ≍
      Proofs.Linked.provers (fun i => ⟨(b i).closed, (b i).closedTwin (root i), (b i).own (root i) (part i) (total i), plans i, (S i).restricted⟩) number
theorem Proofs.Linked.moved_heq {n P T P' T'} (a b f) : @moved n P T P' T' a b f ≍ f := by subst a b; rfl
theorem Readable.spokenTogether (files) : SpokenTogether files := fun _ n => letI : Aux := ⟨files⟩; have x i := (n i).expands
  ⟨_, fun i => (n i).built files, _, _, fun i => congrArg (·.proofs) (n i).twin_eq', fun i => (n i).hasRoot, fun i => (n i).total files,
    fun i => ⟨(n i).rooms_eq, (dif_pos (x i)).trans ((n i).protocol_eq files _), (dif_pos (x i)).trans ((n i).twin_eq files _)⟩,
    (heq_of_eq (dif_pos x)).trans (jointOf_heq _ (fun i => (n i).iop_eq files) id), fun i => (Proofs.realizedTwins.seated (n i)).plans,
    fun _ => Proofs.Linked.moved_heq (funext (Proofs.realizedTwins.iop_eq <| n ·)) (funext (Proofs.realizedTwins.comparison_eq <| n ·)) _⟩
