-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRoot.lean: kits under one root as a preprocessing commit-and-prove argument with links, for the verifier under keys. -/
import KL.KeyedRootPlanned
import KL.KeyedRootTreeServes
import KL.KeyedRootHidden
import KL.KeyedRootSound
import KL.KeyedKitsSealed
noncomputable section
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open scoped ENNReal
variable [Lifetime] {T : Tree} {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (rule : T.Rule) (standIn : T.ring.circle.Secrets)
omit [Lifetime] in
theorem untagged (name : Key) (tag : Tag) : let names := (Beside.seals T.beside).names key
    (T.taggedRelation names).holds (name, tag) = (T.relation key).holds name ∧ (T.taggedRelation names).takes (name, tag) = (T.relation key).takes name := ⟨rfl, rfl⟩
end KL.Keyed.Tree
namespace KL.Keyed.UnderRoot
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme)
open SeveralKits (Par)
open scoped ENNReal Classical
variable [Lifetime] {copies : ℕ}
variable {pp : PublicParameters}
omit [Lifetime] in
theorem valid_eq (T : Tree) {rows w w'} (a : T.Of rows w) (b : T.Of rows w') {Key} (key : Key → _) (name) : (Beside.relation T.beside key).holds name w = (Beside.relation T.beside key).holds name w' := by
  have k := Tree.Proof.sameUnder (a (key name).1.1) (b _) (key name).1.2.1
  funext s request; simp only [Beside.relation, Keyed.relation, Beside.Valid, Beside.IsVerdict]; rw [k.1, k.2]
/-- Weights of the same rows give the same relation. -/
theorem holds_atWeights (are : pp.AreTwins) {rows weights} (of : pp.Of rows weights) (name safeguards request) : pp.relation.holds name rows safeguards request ↔ pp.kits.relation.holds name weights safeguards request := by
  refine ⟨(· weights of), fun right other of' => ?_⟩
  rw [SeveralKits.Proof.relation_eq are.toAreKits] at right ⊢
  exact (congrFun₂ (valid_eq (are.tree fun _ => Member.ownTables _) of of' pp.kits.key name) ..).mp right
/-- Each model has weights, and all weights have a model. -/
theorem rowsAndWeights (are : pp.AreTwins) : (∀ rows, ∃ weights, pp.Of rows weights) ∧ ∀ weights, ∃ rows, pp.Of rows weights := let T := are.tree fun _ => Member.ownTables _
  ⟨fun rows => rows.2.imp fun _ => Tree.of_ofEqual (T := T) (rows := rows), fun weights => (Tree.someRows (T := T) weights).imp fun _ => Tree.of_ofEqual (T := T)⟩
end KL.Keyed.UnderRoot
