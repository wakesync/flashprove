-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexAsks.lean: the simulators run programs over a table of answers, and these ask no more than the honest service does. -/
import KL.IndexLinkRuns
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Counted
/-- At most so many queries at the start and for a batch, and none for a bit check. -/
def Asks {M P O V R : Type} {f} (d : Drafter M P O V R f) (start turn : ℕ) : Prop := d.start.QueryBound start ∧ (∀ kept mode, (d.draft kept mode).QueryBound turn) ∧ ∀ draft, (d.salts draft).QueryBound 0
theorem bound_values {α : Type} (v) : ∀ {x : RandomizedOracleAlgorithm α} {n}, x.QueryBound n → (x.withValues v).QueryBound n
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query i k, n + 1, h => by
    unfold RandomizedOracleAlgorithm.withValues; split
    exacts [QueryBound.mono' _ n.le_succ (bound_values v (h _)), fun d => bound_values v (h d)]
  | .sample _ _, _, h => fun d => bound_values v (h d)
theorem bound_list (count length) : (drawList count length).QueryBound 0 := by
  refine noQuery_bind (fun _ => by exact trivial) _ ?_
  induction List.range count with
  | nil => exact trivial
  | cons _ _ ih => rw [List.mapM_cons]; exact fun _ => noQuery_bind (fun _ => by exact trivial) (List.mapM _ _) ih
theorem few_writing {W G V : Type} {P : Protocol W G V} {c : P.Committers} {q : P.Prover} {seals retry a e n Q} (made : Few (P.release c) a fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any)
    (slots : P.slots < 2 ^ 32) (long : seals.length = P.slots) (files : P.model.publicFiles = []) (string : Few (drawString P.randomString) n Q)
    (write : ∀ s d d' label statement trees, Few ((q.attempts s d d').write retry label statement trees) e Any) : Few (P.writeBatch c q seals retry) (a + 33 * P.slots + e + n + 6) Any := by
  have high := Nat.mul_le_mul_left P.slots ((Nat.clog_le_iff_le_pow one_lt_two).2 slots.le)
  refine Counted.step made ?_ (by omega)
  rintro ⟨model, guard⟩ ⟨few, few'⟩
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := P.slots) _ _ (by simp [long', long])) (fun _ _ =>
    Counted.step (few_files _ (by simp [files])) (fun _ _ => Counted.step (few _) (fun _ _ =>
      Counted.step (few' _) (fun _ _ => Counted.step string (fun _ _ => ?_) ?_) ?_) ?_) ?_) ?_) ?_
  refine Counted.step (write ..) (fun _ _ => done trivial) ?_
  all_goals simp only [*]; omega
theorem asks_of {T : ServiceTypes} {G V X R : Type} {Tape} {protocol : T.Mode → Protocol T.Weights G V} {honest : Honest protocol X Tape R} {a b Q} (free : honest.sample.QueryBound 0 ∧ ∀ mode, (honest.seededTape mode).QueryBound 0)
    (start : ∀ r, Few ((protocol honest.first).release (honest.committers honest.first honest.blank r)) a Q)
    (turn : ∀ mode r tape seals, seals.length = (protocol mode).slots → Few ((protocol mode).writeBatch (honest.committers mode honest.blank r) (honest.strategy mode honest.blank r tape []) seals false) b Any) :
    Asks honest.drafter a b :=
  ⟨bound_values _ (QueryBound.bind' (fun r => FewAlg.then (m := 0) (Counted.step (m := DeterministicOracleAlgorithm) (start r) (fun _ _ => done trivial) le_rfl) fun _ => by exact trivial) _ free.1),
    fun r mode => bound_values _ (QueryBound.bind' (fun tape => QueryBound.bind' (fun _ => FewAlg.then (m := 0) (turn mode r tape _ (by simp)) fun _ => by exact trivial) _ (bound_list ..)) _ (free.2 mode)),
    fun _ => noQuery_bind (fun _ => noQuery_bind (fun _ => by exact trivial) _ (bound_list ..)) _ (bound_list ..)⟩
namespace Spun
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W : S.Witnesses} {L : PairLinks} (first : S.Mode) (trees : ℕ) (yes : S.passes)
include yes
/-- **The simulator's programs** (Honest.simulator, and reporting, which asks once a batch). -/
theorem kernel_asks : Asks ((S.kernel H W first).drafter) S.toPair.sizes.start S.toPair.batchEffort ∧ (reporting S.Mode ℕ).AsksAtMost 1 := by
  have none {α : Type} [Fintype α] [Nonempty α] n : (withSalts (CodeToy.uniform α) S.forest (2 ^ 35) n).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  have e : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  refine ⟨asks_of ⟨none _, fun _ => none _⟩ (fun r => (few_both (W := W) yes first _ r)) fun mode r tape seals long => ?_,
    fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  have runs (s d d' second) : Runs (((S.laidStaff H W).strategy mode (W.model.blank, W.blank) r tape []).attempts s d d' second).2 (effort (S.online second)) := by
    refine (((S.at s).both_follows H (W.at s _) yes mode (W.load s _) r.1 tape.1 [] d.1 d'.1 second).runs' fun x => ?_).salted _
    rw [Nat.zero_add]; cases second <;> rfl
  exact few_le (few_writing (few_both (W := W) yes mode _ r) (of_decide_eq_true yes).2.1 long rfl (S.few_string yes) fun s d d' _ _ _ => few_write (runs s d d' false) (runs s d d' true) _ _ _ _)
    (show _ + 33 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)
/-- **The same with links**; a link takes as many as a start. -/
theorem linking_asks (yes' : S.atLink.passes) : let d := (S.dressed H W first trees).linkingDrafter (S.later H W L first trees)
    Asks d.toDrafter S.toPair.sizes.start (S.toPair.batchEffort + S.atLink.toPair.sizes.start) ∧ ∀ kept n, (d.link kept n).QueryBound S.atLink.toPair.sizes.start := by
  have none {α : Type} [Fintype α] [Nonempty α] n : (withSalts (CodeToy.uniform α) trees (2 ^ 35) n).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  have last {α β : Type} {a : RandomizedOracleAlgorithm α} {f : α → β} {n} (h : a.QueryBound n) : (a.bind fun y => .done (f y)).QueryBound n := Nat.zero_add n ▸ QueryBound.bind' (n := 0) (fun _ => by exact trivial) _ h
  have e : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  have few : S.slots < 2 ^ 32 := (of_decide_eq_true yes).2.1
  rw [later_eq]
  have a : Asks ((S.dressed H W first trees).drafter) S.toPair.sizes.start (S.toPair.batchEffort + S.atLink.toPair.sizes.start) :=
    asks_of ⟨none _, fun _ => none _⟩ (fun r => (few_start first trees yes first _ r)) fun mode r tape seals long =>
      few_le (few_writing (few_start first trees yes mode _ r) few long rfl (S.few_string yes) (few_batch first trees yes mode _ r tape _ _)) (show _ + 33 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)
  have b n f : Asks (((S.dressed H W first trees).afterLink (S.later' H W L first trees) n f).drafter) S.atLink.toPair.sizes.start (S.toPair.batchEffort + S.atLink.toPair.sizes.start) :=
    asks_of ⟨none _, fun _ => none _⟩ (fun r => (few_renewed first trees yes yes' first _ r n f)) fun mode r tape seals long =>
      few_le (few_writing (few_renewed first trees yes yes' mode _ r n f) few long rfl (S.few_string yes) (few_batch first trees yes mode _ (S.renewBoth H r.1 f.1, r.2) tape _ _)) (show _ + 33 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)
  refine ⟨⟨last a.1, fun ⟨now, r⟩ mode => ?_, a.2.2⟩, fun ⟨_, r⟩ n => last (bound_values _ (QueryBound.bind' (fun f => FewAlg.then (m := 0)
    (Counted.step (m := DeterministicOracleAlgorithm) (few_renewed first trees yes yes' first _ r n f) (fun _ _ => done trivial) le_rfl) fun _ => by exact trivial) _ (none _)))⟩
  rcases now with _ | ⟨n, f⟩
  exacts [a.2.1 r mode, (b n f).2.1 r mode]
end Spun
end KL
