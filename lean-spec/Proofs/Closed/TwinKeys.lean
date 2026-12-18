-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.TwinRun

/-! The program on a closed twin, with the keys as inputs. -/

set_option maxRecDepth 20000
namespace Proofs.ClosedTwin
open Statements Proofs.Core Proofs.Steps Proofs.MasterSound Proofs.Extra.Equal Proofs.Extra.EqualStamps Proofs.Core.Honest KL.Bond KL.Klv
open Quick.Run (L)
open scoped Proofs.Conditions

def blank (k : IndexKey) : Bool := k.identifier = [] ∧ k.commitment = []
/-- **The program**: it tests the form of request and keys, packs the stamp, and runs. -/
def runTwinKeyed (K : Kept) (log : Bool) (C M : Commitment) (r : ProofRequest) (π : ProofStrings) (opening : Bytes) : Bool :=
  let a := π.weights.key; let b := List.toByteArray
  decide ((r.bits = 0 ∧ List.ofFn π.safeguardCommitment = List.ofFn M) ∧ blank π.safeguard.key ∧ if K.papers.model.part.near.isSome then a.identifier.length = 32 ∧ 64 ≤ a.commitment.length else blank a) &&
    verifyClosed K (b (a.identifier ++ (a.commitment.drop 32).take 32 ++ a.commitment)) log M C ⟨π.shared, π.links, (r.score :: r.prompt, r.output, b π.slotString), [b opening]⟩

theorem blank_iff {k} : blank k ↔ k = {} := by cases k; simp [blank]

attribute [local irreducible] verifyClosed HolographicProtocol.checkAll in
/-- **Under any keys the program decides as the verifier does.** -/
theorem anyKeys {V} {t : ClosedTwin V} {K} (kept : let T := (V.contents 0).schedules; ∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), K = keptOf (t.contents.on T false) A)
    (form : K.formedOnce ∧ t.contents.papers.guard.part.near = none) (d log C M r π opening) :
    let I := (t.protocol d).toKeyed.under ((ownLabels V).withReference (ownThree t.contents))
    ∀ p, runTwinKeyed K log C M r π opening = (decides (I.iop.checkAll C M r (p, {}, π) opening)).evaluate blake2bHash := by
  intro I p
  have near : K.papers.model.part.near = (V.contents 0).schedules.model.part.near := by obtain ⟨_, -, rfl⟩ := kept; rfl
  unfold runTwinKeyed; dsimp only; rw [near]
  generalize test : @decide (_ ∧ _) (_) = ok; cases ok; swap
  · obtain ⟨⟨bits, names⟩, guard, key⟩ := of_decide_eq_true test
    obtain ⟨⟨_, _, _, ⟨id, c⟩⟩, ⟨_, _, _, _⟩, _, _, _⟩ := π; obtain ⟨_, _, _, _⟩ := r
    cases blank_iff.1 guard; cases bits
    let s := id ++ (c.drop 32).take 32 ++ c
    have back : L s.toByteArray = s := Quick.Run.L_toByteArray _
    have found : keyIn s.toByteArray = ⟨id, c⟩ ∧ s = if (V.contents 0).schedules.model.part.near.isSome then (IndexKey.src ⟨id, c⟩).1.1 ++ (IndexKey.src ⟨id, c⟩).2 else [] := by
      rw [keyIn, KL.Bridge.Tie.toList_eq, back]
      split at key
      · have long : (id ++ (c.drop 32).take 32).length = 64 := by dsimp only at key; rw [List.length_append, List.length_take, List.length_drop]; omega
        rw [if_pos ‹_›]
        exact ⟨congrArg₂ _ (by simp only [s, List.append_assoc]; exact List.take_left' key.1) (List.drop_left' long),
          congrArg₂ _ ((List.takeD_eq_take _ long.ge).trans (List.take_of_length_le long.le)).symm (if_pos key.1).symm⟩
      · cases blank_iff.1 key; rw [if_neg ‹_›]; exact ⟨rfl, rfl⟩
    have runs : Runs { t with indexCommitment := s.toByteArray } K := ⟨kept, form, by dsimp only; rw [found.1, back]; exact found.2⟩
    refine (runs.executable d log M C _ _ opening (List.ofFn_injective names)).trans ?_
    rw [← found.1]; rfl
  have all (P : HolographicProtocol) (u : P = t.E.iop) : ∀ p : P.BatchLayout, P.checkAll C M r (p, {}, π) opening = t.E.iop.checkAll C M r ((), {}, π) opening := by subst u; exact fun _ => rfl
  rw [all I.iop (Picked.withFrames_self _ rfl rfl rfl rfl (fun _ => rfl) nofun)]
  refine (Bool.eq_false_iff.2 fun y => of_decide_eq_false test ?_).symm
  obtain ⟨bits, e⟩ := (Extra.Equal.checkAll_iff (P := t.E.iop) (fun _ => trivial) t.slots fun s o i m b u => Nat.lt_one_iff.1 ((List.mem_range.1 (List.mem_of_find?_eq_some u)).trans_eq t.bits)).1 y
  have names : π.safeguardCommitment = M := by classical exact (of_decide_eq_true ((evaluate_checkEquality ..).symm.trans e)).1
  have suit : π.Suit t.E.iop := by
    rw [check_eq t.E (V.rooms.setup 0).kernel.bareKinds id] at e; exact @of_decide_eq_true _ (_) (Bool.and_eq_true_iff.1 e).1
  refine ⟨⟨bits, congrArg _ names⟩, blank_iff.2 (suit.2 (safeguard_both t.E (meaning t.E)).1.noIndex), ?_⟩
  split <;> rename_i has; swap
  · exact blank_iff.2 (suit.1 ((first_side t.E).index_eq.trans (if_neg has)))
  have taken := (checkAll_steps.1 (names ▸ y)).2.1.1
  rw [Encoding.keyPasses, decides_eq, ← (weights_side t.E (meaning t.E)).take _ _ suit.1] at taken
  replace taken := (congrArg _ (if_pos has)).symm.trans (Option.eq_some_of_isSome taken)
  simp only [KL.System.unsealsOnce, FlashProve.Compiler.Check.at_bind, FlashProve.Compiler.Check.at_guard, FlashProve.Compiler.Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at taken
  obtain ⟨_, -, _, -, ⟨sample, -⟩, -⟩ := taken
  change π.weights.key.src.1.1.drop 32 = (π.weights.key.srcSeal.drop 32).take 32 at sample
  replace sample := congrArg List.length sample
  rw [List.length_drop, π.weights.key.src.1.2, IndexKey.srcSeal] at sample
  split at sample <;> simp at sample; exact ⟨‹_›, by omega⟩
end Proofs.ClosedTwin
