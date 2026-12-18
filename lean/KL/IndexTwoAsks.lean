-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexTwoAsks.lean: the hash queries of the service with several programs on one index and links. -/
import KL.IndexTwoLink
import KL.IndexLinkRuns
set_option linter.unusedSectionVars false
namespace KL.Troupe
open FlashProve FlashProve.Compiler VerifiableInference Spun Counted
variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} (first : C.Mode) (one : C.S.Mode) (trees : ℕ) (yes : C.S.passes) (each : ∀ i, (C.room i).passes) {e : ℕ}
  (few : ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ e)
include each in
theorem few_batch {blank V} (mode : C.Mode) (x r tape texts retry s d d' label statement held) : Few (Attempts.write (Name := ℕ) (((C.dressed first blank V trees).strategy mode x r tape texts).attempts s d d') retry label statement held)
    (2 + effort ((C.room mode.1).online false) + effort ((C.room mode.1).online true)) Any := by
  have runs (second) : Runs (((C.dressed first blank V trees).strategy mode x r tape texts).attempts s d d' second).2 (effort ((C.room mode.1).online second)) := by
    refine ((((C.crew s x).at mode.1).both_follows (C.plan mode.1) ((C.crew s x).wit mode.1) (each mode.1) mode.2 (C.W.load s x) r.1 tape.1 texts d.1 d'.1 second).runs' fun x => ?_).salted _
    rw [Nat.zero_add]; cases second <;> rfl
  exact few_write (runs false) (runs true) ..
include first one yes each few
theorem asksWithLinks {L blank V} (yes' : (Spun.atLink C.S).passes) (x budget) : (((C.dressed first blank V trees).linkingService (C.later L first blank V trees) x).within budget).AsksAtMost
    C.S.toPair.sizes.start (C.S.toPair.sizes.start + e + (Spun.atLink C.S).toPair.sizes.start) 0 := by
  have none {α : Type} [Fintype α] [Nonempty α] n : (withSalts (CodeToy.uniform α) trees (2 ^ 35) n).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  have last {α β : Type} {a : RandomizedOracleAlgorithm α} {f : α → β} {n} (h : a.QueryBound n) : (a.bind fun y => .done (f y)).QueryBound n := Nat.zero_add n ▸ QueryBound.bind' (n := 0) (fun _ => by exact trivial) _ h
  have drawn {α β γ : Type} {a : RandomizedOracleAlgorithm α} {d : α → DeterministicOracleAlgorithm β} {f : α → β → γ} {n m} (h : a.QueryBound 0) (k : ∀ y, Few (d y) n Any) (le : n ≤ m) :
      (a.bind fun y => (d y).asExperimentStep.bind fun z => .done (f y z)).QueryBound m := QueryBound.bind' (fun y => last (few_le (k y) le).queryBound) _ h
  have start mode r : Few ((C.firstAt mode).release ((C.dressed first blank V trees).committers mode x r)) _ _ := few_start (H := C.H) (W := C.W) one trees yes one x r
  have anew mode r n f : Few (((C.later' L first blank V trees).after mode).release (((C.dressed first blank V trees).afterLink (C.later' L first blank V trees) n f).committers mode x r)) _ _ :=
    few_renewed (H := C.H) (W := C.W) (L := L) one trees yes yes' one x r n f
  rw [later_eq]
  refine ⟨fun _ => True, last (last (drawn (none _) (fun r => Counted.step (start first r) (fun _ _ => done trivial) le_rfl) le_rfl)), always_true _,
    fun ⟨turns, now, r, bitChecks⟩ _ => ⟨fun move requests => ⟨?_, always_true _⟩, fun turn ask => ⟨?_, always_true _⟩⟩⟩
  · show RandomizedOracleAlgorithm.QueryBound (if budget.Allows turns move then _ else _) _
    split; swap; exact trivial
    rcases move with _ | mode
    · exact last (last (drawn (none _) (fun f => Counted.step (anew first r _ f) (fun _ _ => done trivial) le_rfl) (Nat.le_add_left _ _)))
    have := few mode.1; have slots : (C.room mode.1).slots < 2 ^ 32 := (of_decide_eq_true (each mode.1)).2.1
    rcases now with _ | ⟨n, f⟩
    · exact last (last (drawn (none _) (fun tape => few_proving (start mode r) slots rfl rfl ((show Spun p from C.S).few_string yes) (few_batch first trees each mode x r tape _ _)) (show _ + 37 * (C.room mode.1).slots + _ + C.S.index.counts.sum + _ ≤ _ by omega)))
    · exact last (last (drawn (none _) (fun tape => few_proving (anew mode r n f) slots rfl rfl ((show Spun p from C.S).few_string yes) (few_batch first trees each mode x (C.S.renewBoth C.H r.1 f.1, r.2) tape _ _))
        (show _ + 37 * (C.room mode.1).slots + _ + C.S.index.counts.sum + _ ≤ _ by omega)))
  · show RandomizedOracleAlgorithm.QueryBound ((batchAt turns turn).elim _ _) _
    cases batchAt turns turn <;> exact trivial
end KL.Troupe
