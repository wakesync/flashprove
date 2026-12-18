-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSetsRun.lean: klv under all seals, at a room of a kit, is the verifier and the bit check of all kits; and kits that it kept and sealed have the form. -/
import KL.FinalOnceSets
import KL.FinalOnceMore
import KL.FinalOnceRun
import KL.FinalKeptFormed
import KL.FinalKeyedKept
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The bytes that name a setup's three indexes, and the files that those of the one-time programs read. -/
def Setup.onceDigested (setup : Setup) : List Bytes := let T := setup.schedules; indexBytes T :: [T.model, T.guard].flatMap fun h => onceBytes h :: (onceData h).map L
/-- **7b for one-time programs.** The frame of an index fixes its code and rows, and isn't that of a batch's; short of a collision. -/
theorem Once.frameFixesTheRows {setup other : Setup} (named : indexTied setup.schedules ∧ indexTied other.schedules) (formed : setup.FormedOnce ∧ other.FormedOnce) (noCollision : Set.InjOn hexDigest {x | x ∈ setup.onceDigested ∨ x ∈ other.onceDigested}) {guard} (has : setup.kernel.hasIndex guard) :
    setup.onceFrame guard ≠ other.indexFrame ∧ ∀ guard', other.kernel.hasIndex guard' → setup.onceFrame guard = other.onceFrame guard' →
      (Guarded.stack setup.kernel guard).once.near = (Guarded.stack other.kernel guard').once.near ∧ (Guarded.stack setup.kernel guard).onceRows = (Guarded.stack other.kernel guard').onceRows := by
  let half (s : Setup) (g : Bool) : Half := if g then s.schedules.guard else s.schedules.model
  have frame (s : Setup) g : s.onceFrame g = (half s g).indexFrame := by cases g <;> rfl
  have each (s : Setup) g : let S := Guarded.stack s.kernel g; (half s g).part = S.once ∧ (half s g).ties.1 = S.offline false ∧ S.onceData = (half s g).data.leaves (half s g).part ∧ S.accepts := by
    have k := Guarded.sides (Proof.checked s.accepted).1.passes
    obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := s <;> cases g <;> first | exact ⟨rfl, rfl, rfl, k.1⟩ | exact ⟨rfl, rfl, rfl, k.2⟩
  have near (s : Setup) g (h : s.kernel.hasIndex g) : (half s g).part.near.isSome := by rw [(each s g).1]; exact h
  have among (s : Setup) g : onceBytes (half s g) ∈ s.onceDigested ∧ ∀ a ∈ onceData (half s g), L a ∈ s.onceDigested := by
    have m : half s g ∈ [s.schedules.model, s.schedules.guard] := by cases g <;> simp [half]
    exact ⟨.tail _ (List.mem_flatMap.2 ⟨_, m, .head _⟩), fun a u => .tail _ (List.mem_flatMap.2 ⟨_, m, .tail _ (List.mem_map_of_mem u)⟩)⟩
  refine ⟨fun e => ?_, fun g has' e => ?_⟩
  · have a := (once_names (tied_once named.1 guard) (near _ _ has)).1; have b := tied_names named.2
    rw [show _ = other.schedules.indexFrame from (frame ..).symm.trans e, b] at a
    split at a; · cases a
    have k := code_inj (noCollision (.inr (.head _)) (.inl (among ..).1) (List.cons.inj a).1)
    simp only [Prod.mk.injEq, onceHead, kindsOf] at k
    have := congrArg List.length k.1.2.2; rw [k.1.2.1] at this; cases this
  have a := each setup guard; have b := each other g
  have k := once_same ⟨a.2.2.2, b.2.2.2⟩ ⟨formed.1.2.1.1 _ has, formed.2.2.1.1 _ has'⟩ ⟨a.1, b.1⟩ ⟨a.2.1, b.2.1⟩ ⟨a.2.2.1, b.2.2.1⟩
    (once_bytes (tied_once named.1 guard) (tied_once named.2 g) ⟨near _ _ has, near _ _ has'⟩ ((frame ..).symm.trans (e.trans (frame ..))) (noCollision (.inl (among ..).1) (.inr (among ..).1))) fun e => by
      have plain l : digests l = l.map fun a => L (Hash.blake false a) := by simp only [digests, List.map_map, Function.comp_def, Task.spawn]
      rw [plain, plain] at e
      refine List.ext_getElem (by simpa using congrArg List.length e) fun n u v => Quick.Run.L_inj (noCollision (.inl ((among ..).2 _ (List.getElem_mem u))) (.inr ((among ..).2 _ (List.getElem_mem v))) ?_)
      have := congrArg (·[n]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem u, List.getElem?_eq_getElem v, Option.map_some, Option.some.injEq] at this
      rw [hexDigest, hexDigest, Quick.Run.toByteArray_L, Quick.Run.toByteArray_L, this]
  exact ⟨k.1, k.2.2⟩
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kept : Kept sets)
  (alike : ∀ kit guard, ((sets kit).setup 0).kernel.hasIndex guard = ((sets 0).setup 0).kernel.hasIndex guard) (noCollision : Set.InjOn hexDigest {x | ∃ kit room, x ∈ ((sets kit).setup room).onceDigested})
include kept alike noCollision
/-- **Kept kits have the form** if each room has it and on each side all have an index or none, short of a collision. -/
theorem AllFormedOnce.ofKept (each : ∀ kit room, let setup := (sets kit).setup room; setup.FormedOnce ∧ setup.Unlisted ∧ setup.schedules.describe.length = 128) : AllFormedOnce sets := by
  have first kit room g : ((sets kit).setup room).kernel.hasIndex g = ((sets kit).setup 0).kernel.hasIndex g := by
    have one (s : Setup) : s.kernel.hasIndex g = (bif g then s.schedules.guard else s.schedules.model).part.near.isSome := by obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := s <;> cases g <;> rfl
    have k := ((sets kit).alike room).programs
    rw [one, one]; cases g; exacts [congrArg (·.part.near.isSome) k.1, congrArg (·.part.near.isSome) k.2.1]
  refine ⟨.ofKept kept fun kit room => ⟨(each ..).1.1, (each ..).2.1⟩, fun kit => ⟨(sets kit).formed_of (kept.named kit) (fun room => ⟨(each ..).1.1, (each ..).2.1, (each ..).2.2.trans (each ..).2.2.symm⟩) fun _ _ => kept.indexesApart .., fun room => ⟨(each ..).1, funext fun g => ?_⟩⟩,
    fun kit room kit' room' g => ⟨((first ..).trans (alike ..)).trans ((first ..).trans (alike ..)).symm,
      Once.frameFixesTheRows ⟨kept.named .., kept.named ..⟩ ⟨(each ..).1, (each ..).1⟩ (noCollision.mono fun _ m => m.elim (fun u => by exact ⟨kit, room, u⟩) fun u => by exact ⟨kit', room', u⟩)⟩⟩
  have k := ((sets kit).alike room).programs; cases g; exacts [congrArg Half.indexFrame k.1, congrArg Half.indexFrame k.2.1]
/-- **So the kits have the form after klv keep and klv seal on each room.** -/
theorem Kept.formedOnce (sealed : ∀ kit room, ∃ build, ((sets kit).setup room).SealedAllAs build) : AllFormedOnce sets := .ofKept kept alike noCollision fun kit room => (sealed kit room).choose_spec.formed
end Sets
end KL.Final
