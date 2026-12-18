-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Core.Unfolded
import Proofs.Front.Queries
import Proofs.Goals.CoreComplete
import Proofs.Picked.Files

/-! The indexer and all checks of a request make few queries, under any labels. -/

noncomputable section
open scoped Classical
namespace Proofs.Core.Honest
open Statements Proofs.Front Proofs.Keys

theorem db_of {α} {a : DeterministicAlgorithm α} {n} (h : a.toRandomized.QueryBound n) : DB a n Any := by
  induction a generalizing n with
  | done => trivial
  | query _ _ ih => obtain _ | n := n; exacts [h.elim, fun d => ih d (h d)]

theorem db_allM {α} {f : α → DeterministicAlgorithm Bool} {n} (h : ∀ x, DB (f x) n Any) : ∀ l : List α, DB (l.allM f) (n * l.length) Any
  | [] => trivial
  | x :: l => by
    rw [List.allM]
    refine (h x).bind (by simp [Nat.mul_succ]) fun b _ => ?_
    cases b; · trivial
    exact (db_allM h l).mono (by simp [Nat.mul_succ]) fun _ => id

theorem hashes_few (S : KL.Final.Setup) {texts statement} (read : ∃ pin tokens, S.Read pin texts statement tokens) (x : DomainSeparators) :
    DB (checkHashes S.toFiles texts x (statement.map (partTitle S.toFiles false)) (statement.map (partTitle S.toFiles true)) statement) 138 Any := by
  refine db_of ((RandomizedAlgorithm.queryBound_toSrc ..).1 ?_)
  let y : KL.Final.Picked := ⟨S, texts, statement, read, x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel 0, x.specDigest 0, x.indexLabel 0, x.commitIndexLabels⟩
  have e : (checkHashes S.toFiles texts x (statement.map (partTitle S.toFiles false)) (statement.map (partTitle S.toFiles true)) statement).toSrc = KL.Final.Once.tie y := by
    obtain ⟨_, _, r⟩ := id read
    rw [← Picked.part_eq r, ← Picked.modelPart_eq r]
    obtain ⟨_, _, _, _, _, _, _, _ | _⟩ := x <;> exact Picked.run_toSrc _
  rw [DeterministicAlgorithm.toSrc_toRandomized, e]
  exact FlashProve.Compiler.FewAlg.queryBound (KL.Final.Once.Brought.tie_few y)

theorem checkLabels_few [s : KL.Final.Intake] (files x i) : DB (checkSeparators files x i) 138 Any := by
  obtain o | rfl := s.either; · rw [checkSeparators, o]; trivial
  unfold checkSeparators; rw [KL.Final.shut_cond]
  split
  swap; · trivial
  rename_i V e
  split
  swap; · trivial
  have is : Is files V := chosen_spec e
  obtain ⟨version, last, raw⟩ := files
  obtain rfl : V.last = last := is.1
  exact hashes_few (V.variant (.ofNat _ i)) ⟨_, _, (Is.read is _).1⟩ _

theorem labelsPass_few [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) : DB pp.separatorsPass (2 ^ 13) Any := by
  obtain ⟨V, -, told⟩ := reads pp
  refine (db_allM (checkLabels_few _ _) _).mono ?_ fun _ => id
  have := V.few
  rw [List.length_range, told.variants]; omega

section
variable (V : ParsedVerifierDescription) (x : DomainSeparators)

theorem light_with : ((V.iopWith x).indices.length ≤ 32 ∧ ∀ I ∈ (V.iopWith x).indices, Light I) ∧
    (∀ I ∈ (V.iopWith x).weights.index, Light I) ∧ ∀ I ∈ (V.iopWith x).safeguard.index, Light I :=
  ⟨⟨List.length_mapIdx.trans_le (light_files V).1, fun _ m => by
      obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; exact ((light_files V).2 _ (List.getElem_mem lt) :)⟩,
    fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact (light_side (V.weightsSide 0) I e :),
    fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact (light_side (V.safeguardSide 0) I e :)⟩

theorem string_short : V.iop.randomString.length ≤ 2 ^ 48 := by
  obtain ⟨-, calls, -⟩ := KL.Final.Proof.checked (V.rooms.setup 0).accepted
  have string : V.iop.randomString.length = (V.contents 0).schedules.index.counts.sum := string_length (V.rooms.setup 0).toPublicFiles ⟨V.model, ⊤, ⊤⟩
  let T := (V.contents 0).schedules
  have all : T.pair.queries + T.pair.guard.queries + 2 * T.index.counts.sum ≤ 2 ^ 48 := calls
  rw [string]
  change T.index.counts.sum ≤ _
  omega

theorem side_with {Secret} {S : Encoding Secret} {a b label proofLabel} {new : PublicIndex → Bytes} (k : Side S a b) :
    Side { S with label, proofLabel, index := S.index.map fun I => { I with label := new I } } a b :=
  ⟨k.word, k.copy, fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact (k.index I e :), k.offline, k.link⟩

theorem batch_with (p key files C) : CB ((V.iopWith x).checkBatch p key C files) (2 ^ 49 - 2 ^ 40) := by
  obtain ⟨-, calls, -⟩ := KL.Final.Proof.checked (V.rooms.setup 0).accepted
  have string : V.iop.randomString.length = (V.contents 0).schedules.index.counts.sum := string_length (V.rooms.setup 0).toPublicFiles ⟨V.model, ⊤, ⊤⟩
  refine cb_batch (c := 2 ^ 47) (side_with (side_format (V.kernel_passes 0) false _ (V.weightsSide 0))) (side_with (side_format (V.kernel_passes 0) true _ (V.safeguardSide 0)))
    (fun I m => have k := (light_with V x).1.2 I (List.mem_of_getElem? m); ⟨k.1, k.2.1⟩) (fun s t a b c => ?_) ?_
  · have B := V.sameIndexed p
    obtain ⟨o, e, u, v, -⟩ := B.formed.steps 0 s
    show Asks ((V.parameters p.1).verifier p.2 s t a b c) _
    rw [Parameters.verifier, if_pos (by rfl)]
    exact asks_under rfl (B.beside s) e u v ..
  · let T := (V.contents 0).schedules
    have a : 2 * (KL.queriesOf ((T.pair.side false).offline · |>.moves) + KL.queriesOf ((T.pair.side false).link · |>.moves) + KL.queriesOf T.pair.online) + 328 ≤ T.pair.queries := le_max_left _ _
    have b : 2 * (KL.queriesOf ((T.pair.side true).offline · |>.moves) + KL.queriesOf ((T.pair.side true).link · |>.moves) + KL.queriesOf T.pair.guard.online) + 328 ≤ T.pair.guard.queries := le_max_left _ _
    have all : T.pair.queries + T.pair.guard.queries + 2 * T.index.counts.sum ≤ 2 ^ 48 := calls
    rw [show (V.iopWith x).randomString = V.iop.randomString from rfl, string]
    change 3 * (2 ^ 45 + KL.queriesOf ((T.pair.side false).offline · |>.moves) + KL.queriesOf ((T.pair.side false).link · |>.moves) + (2 ^ 45 + KL.queriesOf ((T.pair.side true).offline · |>.moves)) +
      KL.queriesOf ((T.pair.side true).link · |>.moves) + 2 ^ 47 + T.index.counts.sum) + 2 ^ 42 ≤ 2 ^ 50
    omega
end

local macro "pay " t:term : tactic => `(tactic| refine RB.bind $t (by omega) fun _ _ => ?_)

theorem cb_opening {P : HolographicProtocol} {p} (slots : P.maxBatchSize p ≤ 2 ^ 35) {root second outcome opening} : CB (P.readOpening p root second outcome opening) 37 := by
  refine RB.whole ?_
  pay RB.read; pay RB.read; pay RB.read; pay RB.read; pay RB.lift db_hash; pay RB.lift db_hash
  pay rb_paths (n := 1) slots le_rfl
  split; exacts [.pure trivial, .fail]

theorem cb_slot {P : HolographicProtocol} {p} (slots : P.maxBatchSize p ≤ 2 ^ 35) {root second outcome r client opening} :
    CB (P.checkSlot p root second outcome r client opening) 75 := by
  refine CB.bind .guard (by omega) fun _ _ => CB.bind (m := 38) (P := Any) (RB.whole ?_) (by omega) fun _ _ => CB.bind (cb_opening slots) (by omega) fun _ _ => CB.guard.mono (by omega) fun _ _ => trivial
  pay RB.read; pay RB.read; pay RB.read; pay RB.read; pay RB.read; pay RB.guard; pay RB.read; pay RB.read
  pay RB.lift db_hash; pay RB.lift db_hash; pay RB.lift db_hash
  pay rb_paths (n := 1) slots le_rfl; exact RB.guard.le (by omega)

theorem index_few {I : KeyedIOP ProverDescription} {spec test} (few : DB test (2 ^ 13) Any) (string : I.iop.randomString.length ≤ 2 ^ 48)
    (light : (I.iop.indices.length ≤ 32 ∧ ∀ J ∈ I.iop.indices, Light J) ∧ (∀ J ∈ I.iop.weights.index, Light J) ∧ ∀ J ∈ I.iop.safeguard.index, Light J) :
    DB (I.forSpec spec test).index (2 ^ 54) Any := by
  have one {Secret} {S : Encoding Secret} (k : ∀ J ∈ S.index, Light J) : Costs S.indexer (2 ^ 39) := by
    unfold Encoding.indexer; cases e : S.index; exacts [.pure trivial, costs_index (k _ e) _]
  rw [index_unfolded]
  refine few.bind (by norm_num) fun b _ => ?_
  cases b; · trivial
  refine (db_of (Costs.bound (n := 2 ^ 52 + 2 ^ 40) (Q := fun _ => True) ?_)).mono (by norm_num) fun _ => id
  exact Costs.step ⟨few_indexer string light.1.1 light.1.2⟩ (by omega) fun _ _ _ _ => (one light.2.1).step (by omega) fun _ _ _ _ =>
    (one light.2.2).step (by omega) fun _ _ _ _ => .pure trivial

theorem generate_few [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) : DB (pp.translated.forSpec pp.onTensors (pure true)).index (2 ^ 54) Any := by
  obtain ⟨V, is, -⟩ := reads pp
  refine index_few trivial ?_ ?_ <;> rw [SeparatedParameters.translated, is.tools]
  exacts [string_short V, light_with V _]

theorem indexer_few [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) : DB (oldArgument pp).index (2 ^ 54) Any := by
  obtain ⟨V, is, -⟩ := reads pp
  refine index_few (labelsPass_few pp) ?_ ?_ <;> rw [SeparatedParameters.translated, is.tools]
  exacts [string_short V, light_with V _]

theorem checkAll_few [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∀ C C' r proof opening x, CB (pp.iop.checkAll C C' r proof opening) (2 ^ 49) ∧ CB (pp.iop.checkWithoutMessages C C' x proof) (2 ^ 49) := by
  obtain ⟨V, is, -⟩ := reads pp
  rw [SeparatedParameters.iop, SeparatedParameters.translated, is.tools]
  rintro C C' r ⟨p, key, files⟩ opening x
  have slots : (V.iopWith pp.separators).maxBatchSize p ≤ 2 ^ 32 := (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le
  refine ⟨?_, CB.bind (batch_with V pp.separators ..) (by omega) fun ⟨_, _, _, _⟩ _ => CB.bind (cb_opening (slots.trans (by norm_num))) (by omega) fun _ _ => CB.guard.mono (by omega) fun _ _ => trivial⟩
  exact CB.bind .guard (by omega) fun _ _ => CB.bind (batch_with V pp.separators ..) (by omega) fun ⟨_, _, _, _⟩ _ =>
    (cb_slot (slots.trans (by norm_num))).mono (by omega) fun _ => id

end Proofs.Core.Honest

open Proofs.Core.Honest in
theorem Opened.fewQueries [KL.Final.Intake] : delta% Statements.Was.fewQueries := fun pp =>
  ⟨(indexer_few pp).bound, fun C C' r π o x => have k := checkAll_few pp C C' r π o x
    List.forall_mem_cons.2 ⟨Proofs.Front.DB.bound k.1, List.forall_mem_singleton.2 (Proofs.Front.DB.bound k.2)⟩⟩
