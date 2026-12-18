-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the closing of a late claim. -/
import Prover.FloatsClose
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Polynomial
variable [Setting] {ω : World}
local notation "c" => cardCount
omit [Setting] in
theorem wp_adviceWeights [Judge] {x : LeafV} {s : State} (fine : s.Fine) (box : ∀ l, x l ≠ 0 → InBox l x.shape) :
    wp (V.adviceWeights x) s fun w s' => w.shape = x.shape ∧ Gains s s' fun _ => -overAll x.shape fun l => w l * x l :=
  fun _ _ a => Judge.any fun _ => a _ _ ⟨rfl, fine, fun _ => id, rfl, fun _ => by simp only [State.worth, if_pos box]; ring⟩
attribute [den] den_leafDigits
@[den] theorem den_primeDigits {x y} : den ω x y → den ω (primeDigits x) (pure (digitsBy [] (fun _ => oddPart (y [0])) 32 4 false)) := den_oddDigits
twin Section.spelling Section.advise
theorem makes_advise {s : Section.V} {q} (laid : s.Laid q) (low : q ≤ 15 * 2 ^ 122) (cards : 0 < c) :
    Makes (Section.advise.V s) fun t => t = { s with spelled := t.spelled } ∧ (0 < s.size → t.Advised) := by
  refine .pure ⟨rfl, fun pos => congrArg (ArrV.mk _) (funext fun l => ?_)⟩
  have : 0 < Section.chunks.V s * chunk := by simp only [Section.chunks.V, ceilDiv, chunk]; omega
  refine if_ctx_congr (List.forall₂_map_right_iff.trans ⟨?_, .imp fun _ _ => Nat.le_sub_one_of_lt⟩) (fun m => ?_) fun _ => rfl
  · rintro (_ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩); exact .cons (by unfold cardCount at *; omega) (.cons (by show _ < Section.chunks.V s * chunk; omega) .nil)
  obtain _ | @⟨card, _, _, _, a, _ | @⟨j, _, _, _, b, ⟨⟩⟩⟩ := m
  have lt := Section.V.Laid.res_lt (q := q + 1) ⟨laid.kind, fun r m => (laid.runs r m).imp_left fun u l => (u l).trans q.lt_succ_self, laid.apart⟩
    q.succ_pos card j
  have e : Section.residue.V s c card j = (s.res card j : ℤ) := by
    unfold Section.V.res; split; · simp
    exact (List.sum_eq_zero (List.forall_mem_map.2 fun r m => at_off fun y a z b e => by
      have := place_lt a b; have := (laid.runs r m).2; omega)).trans (by simp)
  have o : 0 ≤ byteOffset ∧ byteOffset < 2 ^ 120 := by decide
  show ∑ d ∈ range s.digits, _ - _ = s.spell (s.res card j)
  simp only [Section.V.spell, digitAt, Int.cast_sub, mul_sub, sum_sub_distrib]
  refine congrArg₂ _ (sum_congr rfl fun d m => congrArg _ ?_) ?_
  · change _ < Section.chunks.V s * chunk at b
    have a : card < Setting.parameters.cards := a
    simp only [digitsBy, List.cons_append, List.nil_append, tops_cons, tops_nil, clip_cons a, clip_cons b, clip_cons (mem_range.1 m), clip_nil,
      List.dropLast, onFirst_cons, onNone_nil, e, ← Int.cast_add]
    rw [RulesKit.least_cast (by split <;> omega) (by split <;> omega)]; simp [digitOf, digitBase, digitOff]
  · cases h : s.signed; · simp
    rw [laid.kind.resolve_left (by simp [h]), sum_range_succ _ 15]
    simpa using sum_congr rfl fun d m => by simp [mem_range.1 m, mul_comm]
twin Section.take Section.parts Page.point Page.over digitForm Page.claim Page.join Page.claimSpelled
twin Number.wait Number.wake lateRows Rider.rest Rider.frame joinRider restAll claimTable claimWeights layIn LateSum.tableRides LateSum.weightRides LateSum.lay LateSum.onNumbers LateSum.spell
twin LateSum.room LateSum.atPoint LateSum.identity LateSum.advise LateSum.close joinPages hurry
end Readable.Direct
