-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedGamesBridge
import Proofs.Family.PublishedLinkedLater
import Proofs.Family.PublishedRestricted
import Proofs.Stated.PublishedGamesRestricted

/-! The theorems on restricted provers, from their earlier forms. -/

open Proofs.Games2 Statements

theorem Bridged.restrictedProversAreCompleteAndZeroKnowledge [∀ n : Published, n.Expands] : delta% Stated.restrictedProversAreCompleteAndZeroKnowledge := fun files n m =>
  let ⟨_, b, c, k⟩ := Bridged.restrictedProversAreCompleteAndHide files n m
  ⟨Proofs.narrowed files n m, b, c, fun chosen u => (k chosen u).imp fun _ z H Q y => ⟨(z H Q y).1, batchErrors (z H Q y).2 fun _ _ => zk_upTo⟩⟩
theorem Bridged.restrictedBoundEnforcingProversAreZeroKnowledge [∀ n : Published, n.Expands] : delta% Stated.restrictedBoundEnforcingProversAreZeroKnowledge := fun files n m chosen c =>
  (Bridged.restrictedBoundEnforcingProversAreCompleteAndHide files n m chosen c).imp fun _ k => ⟨k.1, fun H Q y => ⟨(k.2 H Q y).1, batchErrors (k.2 H Q y).2 fun _ _ u i => zk_upTo (u i)⟩⟩
theorem Proofs.unmarked (n : Published) (c) (u : n ∉ Published.restricted ∨ c < n.claim.lengths.length) : ¬n.family.restricted c := by
  by_cases m : n ∈ Published.restricted; swap; · simp [n.kind.1 m]
  replace u := u.resolve_left (· m); fin_cases m <;> exact fun a => u.not_ge (of_decide_eq_true a)
def Proofs.Linked.Able {n} (free : Fin (n + 1) → ℕ → Prop) (V : Fin (n + 1) → ParsedVerifierDescription) (P T : Fin (n + 1) → HolographicProtocol)
    (provers : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) : Prop :=
  (∀ secrets, ∀ J ∈ provers secrets, ∀ i x p l, free i ((P i).indexOf p) → J.Provable i x p l) ∧
  (∀ i own, ∃ z, z.1 i = own ∧ ∃ J ∈ provers {z}, ∀ j p l, narrowOn (V j) _ (z.1 j) p l → J.Provable j (z.1 j) p l) ∧ ∃ x m, ∃ J ∈ provers {(x, m)}, ∀ i p l, J.Provable i (x i) p l
open Proofs Linked in
attribute [local irreducible] publishedProtocols sameWeightsProtocols linkedProvers in
theorem Bridged.linkedProversFindBatchesProvable : delta% Stated.linkedProversFindBatchesProvable := fun files _ name chosen number k => by
  letI : Aux := ⟨files⟩
  let free i c := let n := (name i).claim.served; n ∉ Published.restricted ∨ c < n.claim.lengths.length
  let V i := ((name i).claim.served.built files).closed.V
  suffices Able free V _ (fun i => (sameWeightsProtocols files (name i)).iop) (linkedProvers files name number).on from
    this.imp_right (.imp_left fun a i own => (a i own).imp fun _ => .imp_right (.imp fun _ => .imp_right fun b j p l c => b j p l c.2))
  unfold linkedProvers linkedAt RealizedTwins.linked; dsimp only
  refine along_moved (fun P T _ => Able free V P T) (funext (validAt <| name ·)) ?_
  obtain ⟨f, x, h, top, -⟩ := quiet (facts k)
  refine ⟨?_, fun i own => ?_, x.1, x.2, _, ⟨f, rfl, ⟨_, rfl⟩, by rintro _ rfl; exact h⟩, fun _ _ _ _ => top ▸ trivial⟩
  · rintro _ _ ⟨f, rfl, -⟩ i x p l u; exact (absurd · (unmarked _ _ u))
  obtain ⟨x, m, f, ⟨h, a, b⟩, e, -⟩ := exist_with (facts k) (fun j => narrowOn (V j) _) i own.1 (by rintro j _ _ _ ⟨_, _, ⟨⟩, ⟨⟩, c⟩ u; exact .inr ⟨opened files _ _ u, c⟩)
    (Function.update (fun _ => none) i (some own.2)) fun j u j' u' _ => (by_contra fun n => by simp [n] at u : j = i).trans (by_contra fun n => by simp [n] at u' : j' = i).symm
  exact ⟨(x, m), Prod.ext a (b i _ (Function.update_self ..)), _, ⟨f, rfl, ⟨_, rfl⟩, by rintro _ rfl; exact h⟩, fun _ _ _ c _ => e ▸ c⟩
