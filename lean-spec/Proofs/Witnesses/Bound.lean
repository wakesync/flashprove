-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Witnesses.Room

/-! A room that is tried first shows only verdicts that its bit check can read. -/

namespace Proofs.Witnesses
open KL KL.Final KL.Klv KL.Bridge KL.Ends

theorem far_verdict_lt {T L Y} (k : L.lineup.distant (unshared T L) T.terms.toManner = some Y) (d : ℕ) (w g text) :
    ((honests T L)[d]?).elim 0 (·.verdict w g text) < 2 ^ Y.ends.flags := by
  obtain ⟨e, -, hon, -⟩ := Lineup.late_distant k
  rw [honests, honesty, honesty_nil T L e, e, hon]
  cases d
  · exact Far.Whole.verdict_lt ..
  · exact Nat.two_pow_pos _

theorem first_verdict_lt (s : KL.Final.Setup) {X most}
    (ok : Cards.Rooms.passing s.schedules s.certificates s.layout s.oneTimeNames s.batchNames X most s.shared true (s.further.map (·.1)))
    (m w g texts slot) : s.shownAt slot (s.wholeVerdict m w g texts slot) < s.schedules.verdicts := by
  have plain := Final.Proof.unclassified s
  replace ok := (of_decide_eq_true ok).2
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨F, text⟩, shared⟩, yes, listed⟩ := s <;>
    obtain ⟨-, -, whole, c⟩ := of_decide_eq_true ok <;> obtain rfl : shared = false := Bool.eq_false_iff.2 whole <;>
    rw [PublicFiles.shownAt_eq _ (plain whole)]
  · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
    have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
    have z := (flat_facts T.unfed L (pair_parts _ _ r).1).1.2.1
    unfold hushBack hushAt at c; dsimp only at c; split at c; · cases c
    rename_i Y k
    exact (far_verdict_lt (T := T) k ..).trans_eq (distant_sized T.unfed L z k).2.2.2.1
  · unfold Says.Further.hushBack at c; dsimp only at c; split at c; · cases c
    simp only [List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at c
    refine (Says.number_lt _).trans_le (le_of_eq_of_le ?_ c.2.1.2.2.2.2)
    simp [Says.Telling.bits]

end Proofs.Witnesses
