-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootPlanned.lean: the indexer's check for kits under one root and all keys. Inputs, planner, rules and relation are those of KL/KeyedRootPlanned. -/
import KL.KeyedOnceRootGrove
import KL.KeyedRootChecked
import KL.FinalOnceSetsRun
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
theorem Tree.ringFormed {T : Tree} (formed : Sets.AllFormedOnce T.beside.sets) : T.ring.FormedOnce := ⟨formed.2.1, fun i j g g' u v e =>
  have k := ((formed.2.2 i 0 j 0 g).2 u).2 g' v e
  have pt (s : Setup) g : (Guarded.stack s.kernel g).pt = Word.point := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := s <;> cases g <;> rfl
  ⟨by simp only [Programs.onceSizes, k.1], k.2, (pt ..).trans (pt ..).symm⟩⟩
/-- Twins that klo read have the form that keys ask, if the root has no index. -/
theorem Tree.twinsFormed {last} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Final.Rooms (kinds kit)} {under : Sets.UnderRoot sets} (formed : Sets.AllFormedOnce sets) (kept : under.Kept)
    (bare : ∀ kit, (under.root kit).papers.guard.part.near = none) : under.TwinsFormed := fun kit => by
  obtain ⟨_, _, read, -⟩ := kept
  exact Final.Proof.twinFormed ((formed.2.1 kit).2 _).1 (under.taken kit) ⟨bare kit, congrArg (·.made) ((of_decide_eq_true (Bool.and_eq_true_iff.1 (read kit).2.2.2).2).2.2.2 rfl)⟩
namespace UnderRoot.Once
variable [Lifetime] (copies : ℕ)
/-- **The indexer's check**: that of KL/KeyedRootPlanned, the form that keys ask of the one-time programs, no index for the root, and one digest less. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes copies where
  formedOnce : Sets.AllFormedOnce toAreKits.beside.sets
  bare : ∀ kit, (pp.twins.root (pp.twinOf kit)).papers.guard.part.near = none
  fewer : 2 * (pp.last + 1) + pp.guards ≤ 35
variable {copies} {pp : PublicParameters}
theorem Passes.shaped (passes : Passes copies pp) : passes.toPasses.tree.under.TwinsFormed := Tree.twinsFormed passes.formedOnce passes.twinsKept passes.bare
/-- What passes the check of KL/KeyedRootPlanned passes this one behind klv's seal of all indexes, short of a collision. -/
theorem passes_ofSealed (passes : pp.Passes copies) : let setup kit room := (passes.each kit).rooms.setup room
    (∀ kit room, ∃ build, (setup kit room).SealedAllAs build) → (∀ kit guard, (setup kit 0).kernel.hasIndex guard = (setup 0 0).kernel.hasIndex guard) → Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ (setup kit room).onceDigested} →
    (∀ kit, (pp.twins.root (pp.twinOf kit)).papers.guard.part.near = none) → 2 * (pp.last + 1) + pp.guards ≤ 35 → Passes copies pp :=
  fun sealed alike apart bare few => ⟨passes, passes.kept.formedOnce alike apart sealed, bare, few⟩
end UnderRoot.Once
end KL.Keyed
