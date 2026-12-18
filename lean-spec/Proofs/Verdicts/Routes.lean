-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.PlacementEq

/-! What accepted files guarantee about the sizes on which verdicts depend. -/

namespace Proofs.Verdicts
open KL KL.Klv KL.Bridge KL.Ends KL.Final KL.Final.Proof

/-- The implementation's `sized`, without the count of verdicts, which differs between routes. -/
def Sizes (Z : Terms) (L : Bridge.Setup) (B : Spec.Batch) : Prop := L.lineup.suits B ∧
  (∀ P ∈ L.members B Z.toManner, P.ends.toTerms = Z ∧ (if B.packed then P.ends.shares else P.ends.ok) ∧ (P.ends.clamps → P.ends.ticks ≠ 0)) ∧
  (∀ X ∈ L.lineup.whole B Z.toManner, X.ok) ∧ ∀ X ∈ L.lineup.distant B Z.toManner, X.ok

theorem sizes_of {T L B} (z : sized T L B) : Sizes T.terms L B :=
  ⟨z.1, fun P m => ⟨(z.2.1 P m).1, (z.2.1 P m).2.2, (z.2.2.2.2 P m).1.1⟩, z.2.2.1.1, z.2.2.2.1⟩

/-- Whole slots, a classifier, or shared slots. -/
inductive Route (S : Final.Setup) : Prop
  | whole (sh : S.shared = false) (plain : S.schedules.terms.prompted = none) (z : Sizes S.schedules.terms S.layout (unshared S.schedules S.layout))
  | behind (sh : S.shared = true) (spans : S.schedules.spans = 0) (z : Sizes S.schedules.terms S.layout (unshared S.schedules S.layout))
      (further : S.further.isSome) (slots : S.layout.lineup.cards * (S.schedules.slots / S.layout.lineup.cards) = S.schedules.slots)
      (ok : S.schedules.terms.prompted.any (Says.Further.behindOk S.schedules S.layout))
      (near : S.layout.lineup.distant (unshared S.schedules S.layout) S.schedules.terms.toManner = none)
  | packed (sh : S.shared = true) (spans : 32 ≤ S.schedules.spans) (plain : S.schedules.terms.prompted = none)
      (z : Sizes S.schedules.terms S.layout (packedBatch S.schedules)) (long : (packedBatch S.schedules).longest = reach S.schedules S.layout)

theorem packed_long {T L} (r : packedSizes T L = []) : 32 ≤ T.spans ∧ Sizes T.terms L (packedBatch T) ∧ (packedBatch T).longest = reach T L := by
  obtain ⟨⟨s, -, -, -, z, -⟩, -⟩ := packed_sizes _ _ r
  have near : L.lineup.spread = false := z.near
  refine ⟨by omega, sizes_of z, ?_⟩
  show (if 48 < T.spans ∧ ¬(true = true ∧ T.spans = 64) then T.spans else min T.spans 32) = _
  rw [Bridge.reach, near]
  cases h : L.lineup.lengthy <;> simp only [h, Bool.false_eq_true, and_false, false_and, or_false, false_or, and_true, true_and] at s ⊢ <;> split_ifs <;> first | contradiction | omega

theorem route (S : Final.Setup) : Route S := by
  have plain {T L B X once batch Q} (c : ruleFaults T L B X once batch Q = []) : T.terms.prompted = none :=
    (of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)).1
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, _ | _⟩, yes, _⟩ := S <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  all_goals have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  · obtain ⟨a, b, -⟩ := pair_parts T.thin.unfed L r
    exact .whole rfl (plain b :) (sizes_of (flat_facts _ _ a).1.2.1 :)
  · obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1
    obtain ⟨x, y, z⟩ := packed_long (T := T.thin.unfed) a
    exact .packed rfl x (plain (T := T.thin.unfed) b) y z
  · obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1
    exact .whole rfl (of_decide_eq_true (KL.Even.need_nil.1 b) :) (sizes_of (flat_facts (Says.Further.full T.thin.unfed) L a).1.2.1 :)
  replace r : X.sharedFaults T.thin.unfed L once batch = [] := r; unfold Says.Further.sharedFaults at r; split at r
  · rename_i z; obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1
    have f := (flat_facts (Says.Further.full T.thin.unfed) L a).1; have b := of_decide_eq_true (KL.Even.need_nil.1 b)
    exact .behind rfl z (sizes_of f.2.1 :) rfl f.1 b.2.2.2 b.2.1.1
  obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1
  obtain ⟨x, y, z⟩ := packed_long b
  exact .packed rfl x (of_decide_eq_true (KL.Even.need_nil.1 a) :) y z

theorem guarded {F : PublicFiles} (g : F.Safeguard) : guards F.schedules F.layout g.1 := by
  obtain ⟨_, _ | _, _⟩ := F; exacts [g.2.2, g.2.2.1]

/-- With one function, all weights are in its format. -/
theorem one_function {F : PublicFiles} {P} (one : F.functions = [P]) (w : F.Weights) :
    F.layout.branch w.1 = 0 ∧ w.function = some P ∧ P.branch.Format w.tensors := by
  obtain ⟨_, n, f⟩ := w.plain.2.2.1.1
  obtain ⟨Q, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n)
  have k : F.functions[F.layout.branch w.1]? = some Q := m
  rw [one, List.getElem?_singleton] at k; split at k <;> cases k
  exact ⟨‹_›, m, f⟩

theorem shaped {F : PublicFiles} {P Q} (one : F.functions = [P]) (small : pairAt F.schedules F.layout oneSlot = [Q]) (w : F.Weights) (g : F.Safeguard) :
    Q.ends.Shaped (g.tensors w) := by
  have := (guarded g).2 0 (by omega) Q.ends (by rw [small]; rfl)
  rwa [PublicFiles.Safeguard.tensors, Layout.at, (one_function one w).1]

/-- A classifier's prompt is made of tokens, and leaves room for a request. -/
theorem ahead (S : Final.Setup) {P} (one : S.functions = [P]) (same : P.ends.prompted = S.schedules.terms.prompted) (w : S.Weights) (g : S.Safeguard) :
    Says.Facts.Ahead P.ends (g.tensors w) := by
  have b := (one_function one w).1
  obtain ⟨-, h, -⟩ | ⟨-, -, -, f, -⟩ | ⟨-, -, h, -⟩ := route S
  · intro n m; rw [same, h] at m; cases m
  swap; · intro n m; rw [same, h] at m; cases m
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, shared⟩, yes, _⟩ := S; · cases f
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  have t := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).1).2
  unfold Says.Further.takes at t; split_ifs at t
  · intro n m; rw [same, (of_decide_eq_true t).2.2.2.2.1.2.2.2.2.1] at m; cases m
  exact Says.Further.prompt_fits (of_decide_eq_true t).2.2.1.1.1.le g.2.2.2.1 _ P (one_function one w).2.1

end Proofs.Verdicts
