-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.ExtraPieces

/-! Pieces of a long text. -/
open Statements KL
namespace Proofs.Extra.Pieces
theorem starts_eq (s : ℕ) (h : 0 < s) (b : ℕ) : (List.range b).filter (s ∣ ·) ++ [b] = Chat.starts b s := by
  unfold Chat.starts; congr 1
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _) (List.pairwise_map.2 (List.pairwise_lt_range.imp fun l => Nat.mul_lt_mul_of_pos_right l h)) fun a => ?_
  have k (j) : j < (b + s - 1) / s ↔ j * s < b := by rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h, Nat.add_mul]; omega
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, k]
  exact ⟨fun ⟨l, j, e⟩ => ⟨j, by rw [Nat.mul_comm, ← e]; exact ⟨l, rfl⟩⟩, fun ⟨j, l, e⟩ => ⟨e ▸ l, j, by rw [← e, Nat.mul_comm]⟩⟩
theorem pieces_eq (first w) (wide : 2 ≤ w) (r : Eval.Request) : requestPieces first w r = (Chat.cut first (w + 1) r.prompt r.reply).map fun p =>
    ⟨p.1, p.2, if 1 < (Chat.cut first (w + 1) r.prompt r.reply).length then 2 ^ 256 - 1 else 0, 0, r.score⟩ := by
  have s : 0 < 3 * w / 4 := by omega
  unfold requestPieces Chat.cut
  simp only [Nat.add_sub_cancel, List.length_map, Chat.starts_one s, List.map_map, starts_eq _ s]
  rfl
theorem cover (first w) (wide : 2 ≤ w) (x y l : List ℕ) (short : l.length ≤ (w + 3) / 4) :
    (l <:+: x → ∃ p ∈ Chat.cut first (w + 1) x y, l <:+: p.1) ∧ (l <:+: y → ∃ p ∈ Chat.cut first (w + 1) x y, l <:+: p.2) := by
  obtain ⟨a, b⟩ := Chat.cut_covers (start := first) (most := w + 1) (prompt := x) (reply := y) (l := l) (by omega) (by unfold Chat.overlap; omega)
  refine ⟨fun h => ?_, b⟩
  by_cases k : l <:+: Chat.bare first x
  · obtain ⟨p, m, i⟩ := a k; exact ⟨p, m, i.trans (List.tail_suffix _).isInfix⟩
  unfold Chat.bare at k; split_ifs at k with e; swap; exact (k h).elim
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 e
  obtain rfl | ⟨u, rfl, v, rfl⟩ := List.prefix_cons_iff.1 ((List.infix_cons_iff.1 h).resolve_right k); exact (k List.nil_infix).elim
  obtain ⟨z, m, z0, -⟩ := Chat.starts_near (last := (Chat.bare first (first :: (u ++ v)) ++ if y = [] then [0] else y).length - (w + 1 - 1)) (step := 3 * (w + 1 - 1) / 4) (by omega) 0
  obtain rfl : z = 0 := by omega
  refine ⟨_, List.mem_map_of_mem m, List.IsPrefix.isInfix ?_⟩
  simp only [Chat.window, Chat.bare, List.head?_cons, if_true, List.tail_cons, List.drop_zero, List.cons_prefix_cons, true_and, List.prefix_take_iff, List.append_assoc, List.prefix_append, List.length_append, List.length_cons] at short ⊢
  omega
theorem _root_.Proved.piecesCoverTexts : delta% Statements.Goal.piecesCoverTexts := by
  intro first w wide r
  simp only [pieces_eq _ _ wide, List.forall_mem_map, List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨cover first w wide _ _, fun R added room known ⟨p, o⟩ m => ?_, fun k => ?_⟩
  · have is := Entry.is_piece (P := 1 < (Chat.cut first (w + 1) r.prompt r.reply).length) 0 p o
    have v := Chat.cut_valid (Z := { rows := w + 2, question := 1, vocabulary := R.vocab, start := some first }) (most := w + 1) (by omega) le_rfl (by simp) nofun (absurd rfl)
      (List.forall_mem_cons.2 ⟨(Nat.zero_le _).trans_lt (known first (by simp)), known⟩) m is
    have t := is.1; have n := is.2.1
    simp only [Ends.Request.Valid, Ends.Request.length, Ends.Request.token, t, n] at v
    obtain ⟨q, rfl⟩ : ∃ q, p = first :: q := let ⟨_, _, e⟩ := List.mem_map.1 m; ⟨_, (congrArg Prod.fst e).symm⟩
    clear is t n known
    simp [Eval.Request.WellFormed, Eval.Request.text] at v ⊢
    grind
  · rw [List.getElem?_map, cutRequest, Entry.Own.piece, Option.map_map, Option.map_map]
    refine congrArg (Option.map · _) (funext fun x => Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
    refine (congrArg (Nat.ofDigits _) (Entry.seed_words rfl)).trans ?_
    dsimp only [Function.comp]; split <;> decide +kernel
end Proofs.Extra.Pieces
