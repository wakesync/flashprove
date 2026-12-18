-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.ClosedRunning
import Proofs.Family.PublishedGamesBridge
import Proofs.Family.PublishedLinkedLater
import Proofs.Stated.PublishedGamesJoint

/-! The theorems on joint, staggered and linked provers, from their earlier forms. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
set_option smartUnfolding false
open Proofs Proofs.Games2 Statements

theorem Proofs.Games2.step_then {n} {S : Fin n → Type} {β} (i j : Fin n) (s : S j) (f : S i → β) :
    (stepOf i ⟨j, s⟩ >>= fun x => pure (f x)) = if h : j = i then some (f (h ▸ s)) else none := by
  unfold stepOf; dsimp only; split <;> rfl
theorem Proofs.Games2.pass_congr {P : HolographicProtocol} {x h c k p α} {l : List α} {f g} (e : ∀ y, f y = g y)
    (u : P.DisclosedPass x h c k { key := p, proofs := l.filterMap g }) : P.DisclosedPass x h c k { key := p, proofs := l.filterMap f } := funext e ▸ u
theorem Proofs.Games2.list_congr {α β} {φ : List β → Prop} {l : List α} {f g} (e : ∀ y, f y = g y) (u : φ (l.filterMap g)) : φ (l.filterMap f) := funext e ▸ u

theorem Bridged.jointProversAreCompleteAndZeroKnowledge [∀ n : Published, n.Expands] : delta% Stated.jointProversAreCompleteAndZeroKnowledge := fun files _ n chosen r =>
  let ⟨a, b, S, k⟩ := Bridged.publishedBatchProversShareWeights files n chosen r
  ⟨a, b, S, fun x J u => ⟨fun h keys m t j s v o i => let ⟨c, d⟩ := (k x J u).1 h keys m t j s v o i
    ⟨c, pass_congr (fun (⟨_, _⟩, _) => by exact step_then ..) d⟩, fun t => zk_upTo ((k x J u).2 t)⟩⟩
theorem Bridged.staggeredProversAreCompleteAndZeroKnowledge : delta% Stated.staggeredProversAreCompleteAndZeroKnowledge := fun files _ n chosen r =>
  let ⟨S, k⟩ := Bridged.publishedStaggeredProversAreCompleteAndHide files n chosen r
  ⟨S, fun x J u => ⟨fun h keys m t j s v o => ((k x J u).1 h keys m t j s v o).imp fun _ z i => let ⟨a, b, c, d, e, f⟩ := z i
    ⟨a, b, c, d, e, pass_congr (fun | (.inl _, _, _) => by rfl | (.inr ⟨j, y⟩, _, a) => by exact step_then (S := fun j => DisclosedStep ((publishedProtocols files).protocol (n j)).iop) i j y (·, a)) f⟩, fun t => zk_upTo ((k x J u).2 t)⟩⟩
theorem Bridged.jointProversMayDiscloseLater : delta% Stated.jointProversMayDiscloseLater := fun files _ n chosen r =>
  (Bridged.publishedJointProversDiscloseLater files n chosen r).imp fun _ k => ⟨k.1, fun x J u t j => zk_upTo (k.2 x J u t j)⟩
theorem Bridged.jointProversMayOpenSlots : delta% Stated.jointProversMayOpenSlots := fun files _ n chosen r =>
  (Bridged.publishedJointProversOpenSlots files n chosen r).imp fun _ k x J u => ⟨fun h keys m t j s v o i => let ⟨c, d⟩ := (k x J u).1 h keys m t j s v o i
    ⟨c, list_congr (fun ((⟨_, _⟩, _), _) => by exact step_then ..) d⟩, fun t => zk_upTo ((k x J u).2 t)⟩
theorem Bridged.batchProversHaveQueryBounds [∀ n : Published, n.Expands] : delta% Stated.batchProversHaveQueryBounds := Bridged.publishedBatchProversMakeFewQueries
theorem Bridged.linkedProversAreCompleteAndZeroKnowledge : delta% Stated.linkedProversAreCompleteAndZeroKnowledge := fun files _ n chosen number r =>
  let ⟨a, b, c, S, k⟩ := Bridged.publishedLinkedProversAreCompleteAndHide files n chosen number r
  ⟨a, b, c, S, fun x J u => ⟨(k x J u).1, fun h keys m t j s v o _ _ w => by
    obtain ⟨p, C, C', ρ, z⟩ := (k x J u).2.1 h keys m t j s v o
    cases (Prod.ext_iff.1 w).1; cases (Prod.ext_iff.1 w).2
    exact ⟨p, C, C', ρ, fun i => let ⟨a, b, c, d, e, f, g⟩ := z i
      ⟨a, b, c, d, e, pass_congr (fun | (.inl (.inl _), _, _) => by rfl | (.inr _, _, _) => by rfl | (.inl (.inr ⟨j, y⟩), _, a) => by exact step_then (S := fun j => DisclosedStep ((publishedProtocols files).protocol (n j).claim.served).iop) i j y (·, a)) f, g⟩⟩,
    fun t => zk_upTo ((k x J u).2.2 t)⟩⟩
theorem Bridged.linkedProversMayDiscloseLater : delta% Stated.linkedProversMayDiscloseLater := fun files _ n chosen number r =>
  (Bridged.publishedLinkedProversDiscloseLater files n chosen number r).imp fun _ k => ⟨k.1, fun x H u t => ⟨fun h keys m a j s v o b slot bits common own w =>
    let ⟨i, p, shown, strings, opening, c, d⟩ := (k.2 x H u t).1 h keys m a j s v o b slot bits common own w
    ⟨i, p, shown, strings, opening, list_congr (φ := fun l => l[b]? = _) (fun | (.inl (_, _), _, _) => by rfl | (.inr _, _, _) => by rfl) c, d⟩,
    fun j => zk_upTo ((k.2 x H u t).2 j)⟩⟩
theorem Bridged.linkedProversHideUnderPublishedReference : delta% Stated.linkedProversHideUnderPublishedReference := fun files _ n chosen number coins r =>
  let ⟨a, k⟩ := Bridged.publishedReferenceWeightsMayBePublic files n chosen number coins r
  ⟨a, fun g H u m => (k g H u m).imp fun _ z own => ⟨(z own).1, fun J w t => zk_upTo ((z own).2 J w t)⟩⟩
