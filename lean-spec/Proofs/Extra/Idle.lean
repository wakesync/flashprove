-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.SeedsNear
import Proofs.Goals.ExtraIdle

/-! Calls that are answered from the log. -/

open scoped Classical
namespace Proofs.Extra.Idle
open Statements

theorem lefts {α β : Type} : ∀ l : List (α ⊕ β), l.countP (· ∉ Set.range Sum.inr) = (l.filterMap Sum.getLeft?).length
  | [] => rfl
  | .inl _ :: l => by rw [List.countP_cons_of_pos (by simp), lefts l]; rfl
  | .inr _ :: l => by rw [List.countP_cons_of_neg (by simp), lefts l]; rfl

theorem works {K P A B Pf : Type} {Z : StatefulProver K P (A ⊕ B) Pf} {t : ℕ} (idle : ∀ keys s x u, (Z.prove keys s (.inr x) u).QueryBound 0)
    (few : ∀ x l y u, Z.Admits x l (.inl y) u → (l.filterMap Sum.getLeft?).length < t) : Z.WorksAtMost (.range .inr) t := by
  refine ⟨by rintro keys s _ ⟨x, rfl⟩ u; exact idle .., ?_⟩
  rintro x l (y | y) n u a
  · convert Nat.cast_lt (α := ℕ∞).2 ((lefts l).trans_lt (few _ _ _ _ a))
  · exact (n ⟨y, rfl⟩).elim

theorem _root_.Proved.disclosingNeedsNoQueries : delta% Statements.Goal.disclosingNeedsNoQueries := fun _ =>
  ⟨fun _ _ _ _ _ _ => works (fun _ _ _ _ => trivial) fun _ _ _ _ a => a.1, fun _ _ _ _ _ _ _ => works (fun _ _ _ _ => trivial) fun _ _ _ _ a => a.1.1,
    fun _ _ _ => works (fun _ _ _ _ => trivial) fun _ _ _ _ a => a.1,
    fun _ _ w => ⟨fun _ s _ i _ => Keys.bound_before ((w s.1).1 _ _ _ i _) fun _ => trivial, fun _ _ _ n _ a => (w 0).2 _ _ _ n _ (a 0)⟩⟩

end Proofs.Extra.Idle
