-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesSlots
import Statements.Surface.Slots
import Statements.Slots
import Proofs.Bridge.Compiler
/-! The page's checks on shared proofs, against those that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements.Bridge
variable {P : HolographicProtocol}
theorem all_old (C C' r) (π : P.slim.Proof) (s o) : P.slim.checkAll C C' r π (s, o) = P.checkAll C C' r (oldProof (π.old C' s)) o := by rw [← checkAll_eq, Surface.checkAll_old]
theorem all_new (C C' r) (π : P.Proof) (o) : P.checkAll C C' r π o = (do guard (π.strings.safeguardCommitment = C'); P.slim.checkAll C C' r (newProof π).new (π.strings.slotString, o)) :=
  (checkAll_eq C C' r (newProof π) o).symm
theorem bits_old (C C' x) (π : P.slim.Proof) (D s) : P.slim.checkWithoutMessages C C' x π = P.checkWithoutMessages C C' x (oldProof (π.old D s)) := by
  unfold HolographicProtocol.checkWithoutMessages; rw [show P.slim.checkWithoutMessages C C' x π = _ >>= _ from rfl, ← Surface.checkBatch_new C C' (π.old D s), checkBatch_eq]; rfl
theorem all_bound {t} : (∀ C C' r π o, (P.checkAll C C' r π o).run.toRandomized.QueryBound t) ↔ ∀ C C' r π part, (P.slim.checkAll C C' r π part).run.toRandomized.QueryBound t := by
  refine ⟨fun k C C' r π (s, o) => all_old C C' r π s o ▸ k .., fun k C C' r π o => ?_⟩
  rw [all_new]; unfold guard; split
  · exact k ..
  · cases t <;> trivial
theorem bits_bound {t} : (∀ C C' x π, (P.checkWithoutMessages C C' x π).run.toRandomized.QueryBound t) ↔ ∀ C C' x π, (P.slim.checkWithoutMessages C C' x π).run.toRandomized.QueryBound t :=
  ⟨fun k C C' x π => bits_old C C' x π C' [] ▸ k .., fun k C C' x π => bits_old C C' x (newProof π).new π.strings.safeguardCommitment π.strings.slotString ▸ k C C' x (newProof π).new⟩
theorem guard_passes {α} (p : Prop) [Decidable p] (c : Check α) (h) : (guard p >>= fun _ => c).Passes h ↔ p ∧ c.Passes h := by
  unfold guard; split
  · exact (and_iff_right ‹_›).symm
  · exact iff_of_false nofun fun k => ‹¬ p› k.1
theorem accepts_of {A} {S : Encoding A} (r : Surface.Role) {C x h} (k : (S.passes r.flag P.drawString C x).evaluate h = true) : (P.slim.acceptsCommitString (S.as r) C x).evaluate h = true := accepts_as (P := P) S r ▸ k
theorem label_iff {p} {b : Bytes} : (∃ label, P.describe p = (label, b)) ↔ P.slim.layoutBytes p = b := ⟨fun ⟨_, e⟩ => congrArg Prod.snd e, fun e => ⟨_, Prod.ext rfl e⟩⟩
end Statements.Bridge
