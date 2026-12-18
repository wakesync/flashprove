-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Key.lean: what the check of a key's plainest weights gives for all lawful numbers. -/
import KL.MemberBf16Format
import KL.MemberLaid
import KL.BridgeKlvOnto
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv
variable {T : Papers} {L : Setup} {X : Bf16.Whole} {N n k used row}
theorem ready_of {m shape laid word d zeros first door} (f : turnFaults m shape laid word d zeros first X door = []) (ok : X.Z.ok X.B) (bound : X.Z.bound → X.Z.fixes ≠ []) (some : ∃ b, X.Format b) : X.Ready := by
  obtain ⟨a, f⟩ := List.append_eq_nil_iff.1 f; obtain ⟨⟨r, b, c⟩, -⟩ := of_decide_eq_true (need_nil.1 a); have u := (of_decide_eq_true r).2.2.2
  refine ⟨ok, ⟨c, b, u.1.trans_le u.2⟩, ?_, bound, some⟩; split at f
  exacts [decide_eq_true fun z => absurd (‹_ ∧ _›).1 z, (of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 f).1)).2]
/-- Small tensors in the format, such that all that are equal on the sets' axes have the numbers. -/
def Displays (T : Papers) (L : Setup) (X : Bf16.Whole) (N : ℕ → Bf16.Layer) (row : ℕ → ℕ) (P : Player) : Prop := ∃ w, ((∀ i key l, 2 * |w i key l| < prime) ∧ P.branch.Format w) ∧
  ∀ w' : Tensors, (∀ q ∈ Shapes.of P.branch.once (setsOf T L), ∀ l, List.Forall₂ (· ≤ ·) l q.2.2 → w' q.1 q.2.1 l = w q.1 q.2.1 l) → X.Shows N row (setsOf T L) w'
variable (c : pairBlank T L = []) (bound : X.Z.bound → X.Z.fixes ≠ [])
include c
theorem some_format {P} (one : pair T L = [P]) : ∃ b, P.branch.Format b := by
  obtain ⟨x, e⟩ := pair_blank T L c 0 Lineup.length_members.1; obtain ⟨b, m, f⟩ := x.1.2.2.1.1
  rw [e, one] at m; cases m; exact ⟨_, f⟩
include bound
/-- **Keys of the exact and of the far function.** -/
theorem framed (j : X ∈ framing T L) : X.Ready ∧ setsOf T L = X.sets ∧ ∀ P ∈ pair T L, P.branch.Format = X.Format ∧ (X.Lawful N n k used row → Displays T L X N row P) := by
  obtain ⟨ok, s, P, one, e⟩ : X.Z.ok X.B ∧ setsOf T L = X.sets ∧ ∃ P, pair T L = [P] ∧ P.branch.Format = X.Format := by
    have s := need_nil.1 (List.append_eq_nil_iff.1 c).1; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s
    unfold framing at j; unfold setsOf pair pairAt Setup.members; revert j s; cases L.lineup <;> rintro ⟨⟩ s
    exacts [⟨(s.1.2 _ (.head _)).2.1, rfl, _, rfl, rfl⟩, ⟨(s.2 _ (.head _)).2.1.1, rfl, _, rfl, rfl⟩]
  have r := ready_of (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).2).1).1 X (Option.mem_toList.2 j)) ok bound (e ▸ some_format c one)
  refine ⟨r, s, one ▸ List.forall_mem_singleton.2 ⟨e, fun h => ?_⟩⟩
  obtain ⟨w, a, b, d⟩ := h.format r
  exact ⟨w, ⟨a, e ▸ b⟩, s ▸ fun _ u => d.congr (.refl _) fun q m => u _ (List.mem_append_right _ (List.mem_map_of_mem m))⟩
/-- **Keys with further kinds.** The tensors have all kinds, and copies are equal where the key has names. -/
theorem blended {Z S a b u top C} (e : L.lineup = .hybrid Z S a b u) (j : ⟨X, C⟩ ∈ L.lineup.blend (unshared T L) T.terms.toManner) : (X.Ready ∧ X.Z = Z ∧ S.ok Z X.B) ∧ setsOf T L = (S.laid Z).present X ++ (S.laid Z).sets ∧
    ∀ P ∈ pair T L, P.branch.Format = (S.laid Z).Format X ∧ (X.Lawful N n k used row → S.Lawful Z N n top → ∃ w, ((∀ i key l, 2 * |w i key l| < prime) ∧ P.branch.Format w) ∧ X.Shows N row (X.sets ++ (S.core Z).sets) w) := by
  obtain ⟨y, f⟩ := List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).2).1).2 _ (Option.mem_toList.2 j))
  replace y := of_decide_eq_true (need_nil.1 y)
  have one : pair T L = [_] := (Lineup.blend_is j).2.2.2.1
  have s : setsOf T L = C.present X ++ C.sets := by rw [setsOf, (Lineup.blend_is (three := false) j).2.2.1]; rfl
  obtain ⟨rfl, rfl, ok, whole⟩ : X.Z = Z ∧ C = S.laid Z ∧ S.ok Z X.B ∧ ∀ w, C.Format X w → X.Format (S.filled Z w) := by
    rw [e] at j y; cases j; have ok := (Bool.and_eq_true_iff.1 y.1).2; exact ⟨rfl, rfl, ok, fun _ F => (Bf16.Mix.Sizes.whole (fun _ => ok) F).frame⟩
  obtain ⟨v, f⟩ := List.append_eq_nil_iff.1 f; obtain ⟨⟨r, b, d⟩, -⟩ := of_decide_eq_true (need_nil.1 v); have x := (of_decide_eq_true r).2.2.2
  have r : X.Ready := ⟨y.2.2.1, ⟨d, b, x.1.trans_le x.2⟩, (of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 f).1)).2, bound, let ⟨_, F⟩ := some_format c one; ⟨_, whole _ F⟩⟩
  refine ⟨⟨r, rfl, ok⟩, s, one ▸ List.forall_mem_singleton.2 ⟨rfl, fun h M => ?_⟩⟩
  obtain ⟨w, a, b, d⟩ := M.format h r (of_decide_eq_true ok).1.2.2
  exact ⟨w, ⟨a, (Bf16.Mix.Sizes.thin b).1⟩, d⟩
end KL.Bridge
