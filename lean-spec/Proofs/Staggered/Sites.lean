-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Sites.Asks
import Proofs.Sites.Below
import Proofs.Staggered.Carry

/-! The guarantees of staggered sites, from those of sites that all start at once. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Staggered
open Statements Proofs.Keys
attribute [local irreducible] drawSalts withWorkFallback

theorem quiet_inOrder : ∀ {n} {β : Fin n → Type} {f : ∀ i, RandomizedAlgorithm (β i)}, (∀ i, (f i).QueryBound 0) → (inOrder f).QueryBound 0
  | 0, _, _, _ => bound_pure _ _
  | _ + 1, _, _, k => bound_after (k 0) fun _ => bound_after (quiet_inOrder fun i => k i.succ) fun _ => bound_pure _ _

theorem quiet_draw (J : CoServices) : J.draw.QueryBound 0 :=
  quiet_inOrder fun _ => bound_after (a := RandomTape.sample _ _) (fun _ => trivial) fun _ => bound_after (bound_salts _) fun _ => bound_pure _ _

theorem bound_start {P : HolographicProtocol} {H : HonestProvers P} {links} (c : Cheap H links) (secrets f) :
    (H.startWith secrets f).QueryBound (2 ^ 50) := by
  unfold HonestProvers.startWith
  refine bound_after c.tape fun ρ => bound_after (bound_salts _) fun salts => ?_
  obtain ⟨ρ, salts⟩ := f (ρ, salts)
  exact bound_before (c.release _ _ none _ _ nofun) fun _ => bound_pure _ _

theorem asks {n} {P : Fin n → HolographicProtocol} {α : Type} {Z : ∀ i, Service (P i).interface.withRenewals} {draw : RandomizedAlgorithm α}
    {start : α → ∀ i, RandomizedAlgorithm (Commitment × ProofStrings × (Z i).State)} {a b c}
    (quiet : draw.QueryBound 0) (starts : ∀ x i, (start x i).QueryBound c) (each : ∀ i, Asks (Z i) a b) :
    Asks (Service.staggered Z draw start) 0 (c + b) := by
  have first (x i) : ∀ begun : Option _, (begun.elim (start x i) pure).QueryBound c
    | none => starts x i
    | some _ => bound_pure _ _
  refine ⟨bound_after quiet fun _ => bound_pure _ _, ?_, ?_⟩
  · rintro ⟨x, begun, turns⟩ (⟨i, mode⟩ | i) l
    · exact bound_bind (first x i _) fun _ => bound_before ((each i).batch _ _ _) fun _ => bound_pure _ _
    · exact bound_bind (first x i _) fun _ => bound_pure _ _
  · rintro ⟨x, begun, turns⟩ k what
    dsimp only [Service.staggered]
    repeat' split
    all_goals first | exact bound_pure _ _ | exact bound_before ((each _).bitCheck _ _ _) fun _ => bound_pure _ _

variable (J : CoServices)

theorem serves {t asks} (each : ∀ secrets c, HoldsInEveryRun (eager (J.each secrets c) J.draw (J.start secrets c)) { J.limits secrets t with asks } (J.ServesBelow secrets))
    (secrets keys) : HoldsInEveryRun (Service.drawn keys fun c => Service.staggered (J.each secrets c) J.draw (J.start secrets c))
      (limitsOf { J.limits secrets t with asks }) (J.ServesStaggeredBelow secrets) := by
  refine keys_holds (fun c run h u m => ?_) keys
  obtain ⟨pub, shows, served⟩ := holds (each secrets c) run h u m
  refine ⟨pub, shows, (congrArg (J.ServesBelow secrets h) ?_).mp served⟩
  simp only [ahead, ServiceView.mk.injEq, true_and, and_true]
  refine ⟨List.filterMap_congr ?_, List.filterMap_congr fun a _ => ?_⟩
  · rintro ⟨_ | _, _ | _, _⟩ _ <;> rfl
  · simp only [placed, kept]; split <;> rfl

theorem hidden {t : StepCount} {e} {S : Fin (J.last + 1) → _} (secrets) (each : ∀ c,
      ZeroKnowledgeBy (S c) (eager (J.each secrets c) J.draw (J.start secrets c)) (J.leak secrets) (J.limits secrets t) e) :
    ∀ keys, ZeroKnowledgeBy (drawnSimulator fun c => simulator (S c)) (Service.drawn keys fun c => Service.staggered (J.each secrets c) J.draw (J.start secrets c))
      (leakOf (J.leak secrets) ([], [])) (limitsOf (J.limits secrets t)) (e + if keys.isSome then (t.1 : ENNReal) / 2 ^ 162 else 0) := by
  have cheap secrets c i := cheap_tables (J.tables c i) (.inr (J.member i).proverDescription.accepted) (J.member i).alone (CoServices.Secrets.scoresToTry (J := J) secrets i)
  exact keys_hides (fun c => hides _ (each c))
    (fun c => asks (quiet_draw J) (fun _ i => bound_start (cheap secrets c i) _ _) fun i => (cheap secrets c i).renewing (J.member i).renews.1 _ _)
    (q := 2 ^ 64) (m := t) (Sites.price_sites t (a := 0) (b := 2 ^ 50 + 5 * 2 ^ 53) (r := 32 * (t + 64)) :) rfl rfl

end Proofs.Staggered
