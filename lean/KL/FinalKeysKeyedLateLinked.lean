-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysKeyedLateLinked.lean: 4 and 5 of KL/FinalKeysLateLinked under keys. -/
import KL.KeysTaggedProof
import KL.FinalKeysLateLinked
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Keeper
abbrev joining := keeper.tagged.real fun _ _ _ => True
abbrev keyedJoined : Interface := (keeper.joining.joinFace.as (Places sets) Star.Posted (Star.Posted × (keyedAsRun sets).BatchFile)).withLinks keeper.joining.Some
/-- As Keys.Beside and Keys.Partly. -/
def Along (posts : Fin (last + 1) → Star.Posted) (a : Shown keeper.keyedJoined) (w : Shown (keyedTurnsAsRun sets)) : Prop := a.1 = w.1 ∧ a.2.2 = w.2.2 ∧ (∀ f, a.2.1 = some (.inl f) → w.2.1 = some (.inl f.2) ∧ ∀ m ∈ w.1, f.1 = posts m.1) ∧
  (∀ l, a.2.1 = some (.inr l) → ∃ l', w.2.1 = some (.inr l') ∧ l.1 = l'.1 ∧ ∀ k, ∀ p ∈ l.2 k, p = l'.2 k) ∧ (a.2.1 = none → w.2.1 = none ∨ w.1 = none)
def PartOf (v : ServiceView keeper.keyedJoined) (u : ServiceView (keyedTurnsAsRun sets)) : Prop := (v.commitment, v.published, v.parts) = (u.commitment, u.published.1, u.parts) ∧ List.Forall₂ (keeper.Along u.published.2) v.batches u.batches
instance : Inhabited keeper.joining.lateLinked.Package := ⟨none⟩
end Keeper
variable (formed : ∀ kit, (sets kit).Formed)
namespace Proof
include formed
omit formed
theorem wholeOf {tag} (v : ServiceView (naming keeper.keyedJoined)) {u} (k : keeper.PartOf ((asRun v).onRequests tag) u) : ∃ w : ServiceView (keyedLinked sets),
    ServiceView.onRequests (I := keyedTurnsAsRun sets) tag (asRun w) = u ∧ keeper.PartOf (asRun v) (asRun w) ∧ w.batches.map (fun s => (s.1, s.2.1.1)) = v.batches.map fun s => (s.1, s.2.1.1) := by
  obtain ⟨c, p, m, x, y, t⟩ := u; obtain ⟨_, _, l, _, _, _⟩ := v; obtain ⟨e, k⟩ := k
  suffices ∃ z : List (Shown (keyedLinked sets)), ((z.map (·.2)).map fun s => (s.1.1, s.1.2, s.2)).map (fun s => (s.1, s.2.1, s.2.2.map fun o => (tag s.1 o.1, o.2))) = m ∧
      List.Forall₂ (keeper.Along p.2) ((l.map (·.2)).map fun s => (s.1.1, s.1.2, s.2)) ((z.map (·.2)).map fun s => (s.1.1, s.1.2, s.2)) ∧ z.map (fun s => (s.1, s.2.1.1)) = l.map fun s => (s.1, s.2.1.1) from
    let ⟨z, a, b, d⟩ := this; ⟨⟨c, p, z, x, y, t⟩, congrArg (fun m => (⟨c, p, m, x, y, t⟩ : ServiceView (keyedTurnsAsRun sets))) a, ⟨e, b⟩, d⟩
  clear e; simp only [asRun, ServiceView.onRequests] at k
  induction l generalizing m with
  | nil => cases k; exact ⟨[], rfl, .nil, rfl⟩
  | cons a l ih =>
    obtain _ | ⟨⟨_, _, _⟩, m⟩ := m <;> obtain _ | ⟨⟨e, f, g⟩, k⟩ := k
    obtain ⟨z, rfl, b, d⟩ := ih _ k; cases e; cases f
    exact ⟨(a.1, (_, _), a.2.2) :: z, rfl, .cons ⟨rfl, rfl, g⟩ b, congrArg _ d⟩
end Proof
end KL.Final.Sets
