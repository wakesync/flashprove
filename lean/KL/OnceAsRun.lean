-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceAsRun.lean: what rooms serve, by any verifier under keys. After KL/FinalKeyedSealedRooms. -/
import KL.OnceStamp
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (provider : rooms.Provider) (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash)
  {W S : Type} {modes : Modes (rooms.Places × Tag) W S ℕ} (Y : Outer modes) (Opens : Commitment × Commitment → Prop)
/-- Both commitments open, each turn within the budget is served, a client's batch lies on the last copies, and all batches pass this verifier and its bit check at the rooms that ran. -/
def Provider.AsRunBy (view : ServiceView (keyedTurns rooms.Places)) : Prop :=
  ∃ first ∈ view.published.head?, Opens (view.commitment, first.safeguardCommitment) ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
  Y.Batches (fun places member => (rooms.setup (provider.standsFor places).1).WellFormed (0 :: member.prompt) member.output) (provider.score weights ·.1) (fun places => (rooms.files places.1).schedules.slots)
    (fun places => (rooms.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1)) hash first view.withoutLinks
variable {budget safeguard weights hash Y Opens}
open Rooms.Proof in
theorem Provider.asRunBy {view : ServiceView (keyedTurns rooms.Places)} {Opened} (opens : ∀ c c', Opened c c' → Opens (c, c'))
    (k : Y.Serves (provider.troupe.relation weights) (provider.troupe.right (weights, safeguard)) (fun m => (provider.troupe.room m.1).slots) (endRule.on hash) budget Opened (view.onRequests (Cards.Rooms.scores provider.troupe provider.firstClass weights).tag)) :
    provider.AsRunBy budget safeguard weights hash Y Opens view := by
  obtain ⟨first, m, a, b, c, d⟩ := k
  obtain ⟨u₁, u₂, u₃⟩ := Final.Proof.untagged (Cards.Rooms.scores provider.troupe provider.firstClass weights).tag view
  refine ⟨first, m, opens _ _ a, fun t x e => ?_, fun t p f own more e => u₃ ▸ c t p f _ _ (List.getElem?_map.trans (congrArg _ e)), ?_⟩
  · have := b t _ (List.getElem?_map.trans (congrArg _ e)); erw [u₁] at this; simp only [List.forall_mem_map] at this; exact this
  erw [u₂] at d
  refine Outer.batches (fun m r => congrFun (tag_eq provider.toStaff weights m.1 m.2) r) (fun ⟨room, y⟩ r => ?_) (fun ⟨room, y⟩ _ _ _ right => (Final.Proof.right_iff _ (weights.at room) (safeguard.at room) ..).1
    ((congrFun₃ (congrFun₂ (Rooms.Proof.same (Rooms.Proof.own provider.toStaff room) (m := y) (m' := y) .rfl (w := weights) (w' := weights.at room) rfl).2 weights.1 safeguard.1) ..).mp right)) d
  have z := claimed provider.toStaff weights room y r; rw [Rooms.Proof.formed]; exact z
end KL.Final.Rooms
