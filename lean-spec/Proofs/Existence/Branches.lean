-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.CardsJudge
import KL.FinalProof

/-! Accepted files with one function have one branch of rules for the weights and one for the safeguard.
So the implementation's witnesses are on branch 0, which is the branch that the page's rules state. -/

namespace Proofs.Existence
open KL KL.Final KL.Klv KL.Bridge KL.Ends

/-- Both one-time parts have at most one branch of rules. -/
def OneBranch (T : Papers) : Prop := T.model.part.rules.length ≤ 1 ∧ T.guard.part.rules.length ≤ 1

theorem left {a b : List String} (h : a ++ b = []) : a = [] := (List.append_eq_nil_iff.1 h).1
theorem right {a b : List String} (h : a ++ b = []) : b = [] := (List.append_eq_nil_iff.1 h).2

theorem partFaults_le {G m L part pub H free own owns bs} (h : partFaults G m L part pub H free own owns bs = []) :
    part.rules.length ≤ bs.length := by
  by_contra! lt
  have k := right (left h)
  simp only [Even.parIdx_eq] at k
  have := List.flatten_eq_nil_iff.1 k _ (List.mem_mapIdx.2 ⟨bs.length, lt, rfl⟩)
  rw [List.getElem?_eq_none (by simp)] at this
  cases this

theorem faults_le {G X Z bs a b c} (h : Bridge.faults G X Z bs a b c = []) : X.once.rules.length ≤ bs.length :=
  (partFaults_le (tag_nil.1 (right (left (left h))))).trans_eq (List.length_map _)

theorem guardFaults_le {G X g n H} (h : guardFaults G X g n H = []) : X.guard.once.rules.length ≤ 1 :=
  partFaults_le (part := { X.guard.once with laws := [] }) (left (tag_nil.1 h))

theorem members_length (U : Lineup) (three B q B' q') : (U.members three B q).length = (U.members three B' q').length := by
  simp only [Lineup.members, List.length_append, List.length_map]
  congr 1
  cases U <;> rfl

section
variable {T : Papers} {L : Bridge.Setup} (one : ∀ B, (pairAt T L B).length ≤ 1)

theorem sideFaults_le {once} (h : sideFaults T L once = []) : T.guard.part.rules.length ≤ 1 :=
  (Door.spares_nil.1 (right h)).elim (·.2) fun h => guardFaults_le (X := files T L) (right h.2)

include one

theorem ruleFaults_le {B X once batch Q} (h : ruleFaults T L B X once batch Q = []) : X.once.rules.length ≤ 1 := by
  obtain ⟨-, k⟩ | ⟨-, k⟩ := Door.spares_nil.1 (right h); · exact k.2
  unfold lineFaults at k; split at k
  · exact (faults_le k).trans ((List.length_map _).trans_le (one B))
  · exact faults_le (X := X.lawful ordinary) (left k)

theorem furtherFaults_le {Y : Says.Further} {B X once batch Q} (h : Y.ruleFaults T L once batch B X Q = []) :
    X.once.rules.length ≤ 1 ∧ T.guard.part.rules.length ≤ 1 := by
  refine ⟨?_, sideFaults_le (right (left h))⟩
  obtain ⟨-, k⟩ | ⟨-, k⟩ := Door.spares_nil.1 (left (left (left h))); · exact k.2
  split at k
  · split at k
    · exact faults_le (X := X.lawful ordinary) (left (right k))
    split at k
    · exact faults_le (X := X.lawful ordinary) (left (right k))
    · exact (faults_le (right k)).trans (List.length_mapIdx.trans_le (one B))
  · exact faults_le (X := X.lawful ordinary) (left (right k))
end

theorem OneBranch.of_thin {T : Papers} (h : OneBranch T.thin.unfed) : OneBranch T :=
  ⟨h.1, (List.length_map _).symm.trans_le h.2⟩

theorem oneBranch (S : KL.Final.Setup) (one : S.functions.length = 1) : OneBranch S.schedules := by
  replace one (B) : (pairAt S.schedules.thin.unfed S.layout B).length ≤ 1 := ((members_length ..).trans one).le
  refine .of_thin ?_
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, _ | _⟩, yes, _⟩ := S <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes <;>
    have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1 <;> dsimp only at one r ⊢
  · exact ⟨ruleFaults_le one (right (left r)), sideFaults_le (right r)⟩
  · exact ⟨ruleFaults_le one (right (left r)), sideFaults_le (right r)⟩
  · exact furtherFaults_le one (right r)
  · replace r : X.sharedFaults T.thin.unfed L once batch = [] := r
    unfold Says.Further.sharedFaults at r; split at r <;> exact furtherFaults_le one (right r)

theorem judgeFaults_le {J : Says.Judging} {T L once batch} (r : J.allFaults T L once batch = []) (one : (pair T L).length = 1) :
    OneBranch T := by
  unfold Says.Judging.allFaults at r; dsimp only at r
  have b := right r
  unfold Says.Judging.guardSide at b; dsimp only at b
  have c := sideFaults_le (right (left b))
  obtain ⟨-, a⟩ | ⟨-, a⟩ := Door.spares_nil.1 (right (left r)); · exact ⟨a.2, c⟩
  replace a := faults_le a
  rw [Says.Judging.branches, List.length_map, one] at a
  exact ⟨a, c⟩

theorem oneBranch_of_judge {J : Says.Judging} {T L once batch text proofs} (yes : (J.ahead T L once batch text proofs ()).isSome)
    (one : (pair T L).length = 1) : OneBranch T := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  exact .of_thin (judgeFaults_le r ((members_length ..).trans one))

end Proofs.Existence
