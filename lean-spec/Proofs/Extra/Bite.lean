-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.BiteRead
import Proofs.Goals.CoreBite
import Proofs.Tie.Wire

open scoped Proofs.Conditions

/-! Matrices that are read as non-members. -/

noncomputable section
namespace Proofs.Extra.Bite
open Statements Proofs.Front Proofs.Setup

theorem matrix {m n t : ℕ} (w : Fin m → Fin n → Scalar) : ∃ M : ℕ → ℕ → Scalar, (fun (r : Fin m) (k : Fin n) => M r (t + k)) = w :=
  ⟨fun r k => if h : r < m ∧ k - t < n then w ⟨r, h.1⟩ ⟨k - t, h.2⟩ else 0, funext₂ fun r k => by simp⟩

theorem le_fold {a : ℕ} : ∀ {l : List ℕ} {b}, a ≤ b ∨ a ∈ l → a ≤ l.foldl max b
  | [], _, h => by simpa using h
  | c :: l, b, h => le_fold (l := l) (by rcases h with h | _ | ⟨_, h⟩; exacts [.inl (by omega), .inl (by omega), .inr h])

theorem _root_.Proved.nonMembersHaveMatrices [KL.Final.Intake] : delta% Statements.Goal.nonMembersHaveMatrices := by
  intro pp read text code code'
  obtain ⟨V, c⟩ := chosen_some (c := Is pp.description) (description_exists pp.passes)
  have is : Is pp.description V := chosen_spec c
  obtain ⟨x, pin, texts, own, e, r, tie⟩ := Tie.tie_at pp.passes is 0
  have z := sizes (V.rooms.setup 0)
  have one := Tie.one_set pp.passes
  rw [← e] at one
  unfold code code' matrixCode text; erw [← e, c]
  refine ⟨fun ⟨data, yes⟩ => ?_, fun G _ y my k => ?_⟩
  · have free : hasFreeTensor (V.variant 0).toPublicFiles := by
      obtain ⟨s, par, ⟨version, last, raw, data'⟩, passes⟩ := pp
      obtain rfl : V.last = last := is.1
      change (checkProverDescription _ _).isSome at yes; unfold checkProverDescription at yes
      split at yes; · cases yes
      rename_i idle; rw [not_not, parsed_eq is, Option.any_some] at idle; exact (Bool.and_eq_true_iff.1 idle).2
    obtain ⟨u, f, k⟩ := (Option.any_eq_true ..).1 free; obtain ⟨le, k⟩ := of_decide_eq_true k
    obtain ⟨w, a, big⟩ := holds (key := (spot (V.rooms.setup 0).layout.lineup).1) (top := (spot (V.rooms.setup 0).layout.lineup).2) f (by unfold spot; split <;> decide) le k
    obtain ⟨N, n, no⟩ := weights tie big
    let E := weightsEquivOf (V.contents 0).schedules z.rows z.tail fun _ => True
    obtain ⟨M, h⟩ := matrix (t := (V.format false).tails) (E.symm ⟨w, a, trivial⟩).1
    refine ⟨M, fun k => no ?_⟩
    have : arrayOf _ = w := (congrArg arrayOf h).trans (congrArg Subtype.val (E.apply_symm_apply _))
    change KL.Eval.IsMember _ ((x.read.opened (tensorsOf _ _)).getD _) at k
    erw [this, Check.tensors_eq, n] at k; exact k
  obtain ⟨w, a, no⟩ := guards _ r tie (G := G) ⟨_, one G ▸ .head _, _, my, by
    revert k; cases y <;> first | exact id | exact .imp_right fun ⟨f, a, b⟩ => b.trans_le (le_fold (.inr (List.mem_map_of_mem a)))⟩
  let E := safeguardEquivOf (V.contents 0).schedules z fun _ => True
  obtain ⟨M, h⟩ := matrix (t := (V.format true).tails) (E.symm ⟨w, a, trivial⟩).1
  obtain ⟨⟨_, _, _, _, sits⟩, -⟩ := Tie.seat pp.passes
  obtain ⟨block, b, -⟩ := KL.Eval.one_block sits
  rw [← e] at b
  refine ⟨M, block, b, fun k => no ?_⟩
  have : arrayOf _ = w := (congrArg arrayOf h).trans (congrArg Subtype.val (E.apply_symm_apply _))
  change (tensorReaders.constraints x.read (safeguardTensorsOf _ _)).IsMember _ _ at k
  erw [this, Tie.guard_tensors, List.headD_eq_getD] at k
  rw [one, b]; exact .cons k .nil
end Proofs.Extra.Bite
