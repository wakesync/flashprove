-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundEach.lean: one proof checked at several prompts, compiled: the batch is checked once, the rest of the client's check at
each prompt, so that soundness at every variant has the error of one check (the collision term counts the extra queries).
The rest's count and silence are FaceProof/RestQuiet's.
-/
import FaceProof.RoundVerdict
import FaceProof.ScoreSoundKit
import FaceProof.ScoredVerdicts
import FaceProof.RestQuiet

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors}

/-- The client's check of one proof at several prompts: the batch once, then the rest of the client's check at each prompt. -/
def Protocol.checkEach (protocol : Protocol Weights Safeguard Verdict) (textOnly : Bool) (c : Commitment)
    (prompts : List (List Token)) (output : List Token) (files : ProofFiles) :
    DeterministicOracleAlgorithm (List (List Token × List Token × Bool)) :=
  (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)).run >>= fun batch =>
    match batch with
    | none => pure (prompts.map fun prompt => (prompt, output, false))
    | some batch => prompts.mapM fun prompt =>
      (protocol.clientRest textOnly prompt output files batch).run >>= fun r => pure (prompt, output, r.isSome)

theorem verify_evaluate (h : Hash) (c : Commitment) (p o : List Token) (π : protocol.Proof) :
    (protocol.verify c p o π).evaluate h = ((Check.at h (protocol.checkBatch (c, (protocol.files π).safeguardCommitment)
      (protocol.files π) (none, none))).bind fun b => Check.at h (protocol.clientRest false p o (protocol.files π) b)).isSome := by
  rw [← Check.at_bind, ← checkClient_split]
  simp only [Protocol.verify, evaluate_bind, evaluate_pure]
  rfl

theorem checkEach_evaluate (h : Hash) (c : Commitment) (ps : List (List Token)) (o : List Token) (π : protocol.Proof) :
    (protocol.checkEach false c ps o (protocol.files π)).evaluate h = ps.map fun p => (p, o, (protocol.verify c p o π).evaluate h) := by
  simp only [verify_evaluate]
  unfold Protocol.checkEach
  rw [evaluate_bind]
  show DeterministicOracleAlgorithm.evaluate h (match Check.at h (protocol.checkBatch (c, (protocol.files π).safeguardCommitment)
    (protocol.files π) (none, none)) with | none => _ | some batch => _) = _
  cases Check.at h (protocol.checkBatch (c, (protocol.files π).safeguardCommitment) (protocol.files π) (none, none)) with
  | none => simp
  | some b =>
    simp only [evaluate_mapM, evaluate_bind, evaluate_pure, Option.bind_some]
    rfl

open Counted in
theorem checkEach_bound {queries n : ℕ} (small : protocol.slots ≤ 2 ^ 32) {c : Commitment} {p o : List Token} {π : protocol.Proof}
    {ps : List (List Token)} (fewPs : ps.length ≤ n) (few : (protocol.verify c p o π).asExperimentStep.QueryBound queries) :
    (protocol.checkEach false c ps o (protocol.files π)).asExperimentStep.QueryBound (queries + n * 35) := by
  have := Nat.clog_le_of_le_pow small
  rw [Protocol.verify, checkClient_split, OptionT.run_bind, Option.elimM, bind_assoc] at few
  unfold Protocol.checkEach
  refine bound_swap (fun batch m _ => ?_) _ _ few
  cases batch with
  | none => trivial
  | some batch =>
    refine FewAlg.queryBound (few_le (few_mapM (m := DeterministicOracleAlgorithm) (c := 35) fun p _ =>
      step (show FewAlg _ _ _ from few_le (few_rest protocol false p o (protocol.files π) batch) (by omega))
        (fun _ _ => done trivial) le_rfl) ?_)
    have := Nat.mul_le_mul_right 35 fewPs
    omega

open FlashProve.Proof in
/-- **The compiler keeps soundness at every variant**, at the error of one check: one proof, checked at every variant of its prompt,
accepted at some variant whose claim fails, has chance at most the compiled error, whose verifier's queries are those of one check and
the rest of the client's check once more for each variant (at most 3 + 32 queries each). No variant needs to share a seal with
another: the batch enforces the goal at every slot at once. -/
theorem Proof.compile_soundAtEach {claim : Weights → List Token → List Token → Prop} {nextToken sample prove} {queries n : ℕ}
    {S : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (K : S.Regular)
    (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith (compile protocol nextToken sample prove) (protocol.model.extractor extract) claim variants
      (error.compiled (queries + n * 35)) := by
  intro cq pq State committer hc prover hp
  refine le_trans ?_ (K.game id id (second := prover)
    (third := fun c v => protocol.checkEach false c (variants v.1) v.2.1 (protocol.files v.2.2))
    (res := fun c log _ r => (protocol.model.extractor extract c log, r))
    (E := {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧
      ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output})
    hc hp (fun c v => checkEach_bound small (fewVariants _) (few c v.1 v.2.1 v.2.2))
    fun h c log v H good of logged fine first _ ⟨p, o, mem, no⟩ => ?_)
  · refine prob_two_stages committer.withQueryLog (fun x => prover x.1.2) _ _ _ _
      (fun h x y => run_verifyEach_bind _ _ h _ _) (fun h x y => run_step h _ _) _ _ ?_
    rintro h x y ⟨p, o, mem, no⟩
    refine ⟨p, o, ?_, no⟩
    show (p, o, true) ∈ (protocol.checkEach false x.1.1 (variants y.1) y.2.1 (protocol.files y.2.2)).evaluate h
    rw [checkEach_evaluate]
    simp only [List.map_map, List.mem_map, Function.comp, Prod.mk.injEq] at mem ⊢
    exact mem
  · simp only [checkEach_evaluate, List.mem_map, Prod.mk.injEq] at mem
    obtain ⟨w, wm, rfl, rfl, yes⟩ := mem
    rw [verify_evaluate] at yes
    obtain ⟨⟨⟩, yes⟩ := Option.isSome_iff_exists.1 yes
    obtain ⟨b, e1, e2⟩ := Option.bind_eq_some_iff.1 yes
    have r1 := Check.does_of_at e1
    have r2 := Check.does_of_at e2
    have qs : asks h (protocol.checkEach false c (variants v.1) v.2.1 (protocol.files v.2.2)) =
        asks h (protocol.checkBatch (c, (protocol.files v.2.2).safeguardCommitment) (protocol.files v.2.2) (none, none)).run ++
          (variants v.1).flatMap fun p => asks h (protocol.clientRest false p v.2.1 (protocol.files v.2.2) b).run := by
      unfold Protocol.checkEach
      rw [asks_bind, show DeterministicOracleAlgorithm.evaluate h (OptionT.run (protocol.checkBatch
        (c, (protocol.files v.2.2).safeguardCommitment) (protocol.files v.2.2) (none, none))) = some b from e1]
      simp only [asks_mapM, asks_bind, asks_pure, List.append_nil]
    rw [qs] at logged ⊢
    obtain ⟨l1, l2⟩ := logged_append.1 logged
    have l2' : Logged h H (asks h (protocol.clientRest false w v.2.1 (protocol.files v.2.2) b).run) :=
      fun y m => l2 y (List.mem_flatMap.2 ⟨w, wm, m⟩)
    obtain ⟨cost, sound⟩ := K.batch_sound good of fine r1 l1
    obtain ⟨-, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed good r2 l2'
    have quiet : Silent ((variants v.1).flatMap fun p => asks h (protocol.clientRest false p v.2.1 (protocol.files v.2.2) b).run) :=
      fun y m => by
        obtain ⟨p, -, m⟩ := List.mem_flatMap.1 m
        exact rest_silent protocol false p v.2.1 (protocol.files v.2.2) b h y m
    refine ⟨by rwa [List.map_append, List.sum_append, K.family.weight_silent _ H quiet, add_zero], fun nb => ?_⟩
    obtain ⟨w', found, options, under, -, m, all⟩ := sound nb
    exact no ⟨w', first _ under, all _ lt _ (m ▸ sealed (words_sealed K holds)) _ rfl (full rfl ▸ holds)⟩

/-- After the batch, the rest of the client's check at each prompt in turn, to the first that passes: that prompt, if any. -/
def Protocol.restFirst (protocol : Protocol Weights Safeguard Verdict) (textOnly : Bool) (output : List Token) (files : ProofFiles)
    (batch : Bytes × protocol.Outcome) : List (List Token) → DeterministicOracleAlgorithm (Option (List Token))
  | [] => pure none
  | prompt :: rest => (protocol.clientRest textOnly prompt output files batch).run >>= fun r =>
    if r.isSome then pure (some prompt) else protocol.restFirst textOnly output files batch rest

/-- The client's check at several prompts, tried in turn after one check of the batch, then the bit check's reading of that slot alone. -/
def Protocol.tryThenRead (protocol : Protocol Weights Safeguard Verdict) (textOnly : Bool) (c : Commitment) (prompts : List (List Token))
    (output : List Token) (files : ProofFiles) (file : Bytes) : Check (List Token × ℕ × Verdict) :=
  protocol.checkBatch (c, files.safeguardCommitment) files (none, none) >>= fun batch =>
    (OptionT.mk (protocol.restFirst textOnly output files batch prompts) : Check (List Token)) >>= fun prompt =>
      protocol.slotRead batch file >>= fun read => pure (prompt, read)

attribute [local irreducible] Protocol.clientRest

theorem restFirst_at {h : Hash} {textOnly : Bool} {output : List Token} {files : ProofFiles} {batch : Bytes × protocol.Outcome} :
    ∀ {ps : List (List Token)} {p : List Token}, p ∈ ps → Check.at h (protocol.clientRest textOnly p output files batch) = some () →
      ∃ q, (protocol.restFirst textOnly output files batch ps).evaluate h = some q
  | [], _, m, _ => nomatch m
  | p' :: ps, p, m, e => by
    rw [Protocol.restFirst, evaluate_bind]
    have hc : DeterministicOracleAlgorithm.evaluate h (OptionT.run (protocol.clientRest textOnly p' output files batch)) =
      Check.at h (protocol.clientRest textOnly p' output files batch) := rfl
    rw [hc]
    cases hx : Check.at h (protocol.clientRest textOnly p' output files batch) with
    | some u => exact ⟨p', rfl⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      rcases List.mem_cons.1 m with rfl | m
      · rw [e] at hx; cases hx
      · exact restFirst_at m e

theorem restFirst_does {h : Hash} {textOnly : Bool} {output : List Token} {files : ProofFiles} {batch : Bytes × protocol.Outcome} :
    ∀ {ps : List (List Token)} {q : List Token}, (protocol.restFirst textOnly output files batch ps).evaluate h = some q →
      q ∈ ps ∧ ∃ qa qb, asks h (protocol.restFirst textOnly output files batch ps) = qa ++ qb ∧ Silent qa ∧
        Check.Does h (protocol.clientRest textOnly q output files batch) () qb
  | [], _, e => nomatch e
  | p :: ps, q, e => by
    rw [Protocol.restFirst, evaluate_bind] at e
    rw [Protocol.restFirst, asks_bind]
    have hc : DeterministicOracleAlgorithm.evaluate h (OptionT.run (protocol.clientRest textOnly p output files batch)) =
      Check.at h (protocol.clientRest textOnly p output files batch) := rfl
    rw [hc] at e ⊢
    cases hx : Check.at h (protocol.clientRest textOnly p output files batch) with
    | some u =>
      rw [hx] at e
      cases e
      exact ⟨List.mem_cons_self, [], _, by simp, silent_nil, by rw [hx], rfl⟩
    | none =>
      rw [hx] at e
      simp only [Option.isSome_none, Bool.false_eq_true, if_false] at e ⊢
      obtain ⟨m, qa, qb, e', s, d⟩ := restFirst_does e
      exact ⟨List.mem_cons_of_mem _ m, _ ++ qa, qb, by rw [e', List.append_assoc],
        silent_append.2 ⟨rest_silent protocol textOnly p output files batch h, s⟩, d⟩

open Counted in
theorem few_restFirst (textOnly : Bool) (output : List Token) (files : ProofFiles) (batch : Bytes × protocol.Outcome)
    (small : protocol.slots ≤ 2 ^ 32) : ∀ ps : List (List Token), FewAlg (protocol.restFirst textOnly output files batch ps) (ps.length * 35) Any
  | [] => trivial
  | p :: ps => by
    have := Nat.clog_le_of_le_pow small
    rw [Protocol.restFirst, List.length_cons, Nat.succ_mul]
    refine step (m := DeterministicOracleAlgorithm) (show FewAlg _ _ _ from few_rest protocol textOnly p output files batch) (fun _ _ => ?_) (by omega)
    split
    · exact done trivial
    · exact few_le (few_restFirst textOnly output files batch small ps) (by omega)

theorem tryThenRead_sound {textOnly IsRight} {S : protocol.RoundByRound extract extract' (protocol.verdictGoal textOnly IsRight) error}
    (K : S.Regular) {h : Hash} {H : Log} (good : Good K.places H) (of : Of (fn h) H)
    (fine : S.Good (stringAt (short (fn h)) protocol.randomString)) {c prompts output files file q v qs}
    (run : Check.Does h (protocol.tryThenRead textOnly c prompts output files file) (q, number ((files.client.drop 1).take 4), v) qs)
    (logged : Logged h H qs) :
    q ∈ prompts ∧ (qs.map (K.family.weight (short (fn h)) H)).sum ≤ error.total ∧ ((∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ) →
      ∃ w g, protocol.model.Under H c extract (some w) ∧
        (∀ part ∈ protocol.safeguard, part.Under H files.safeguardCommitment extract' (some g)) ∧ IsRight w g q output v) := by
  simp only [Protocol.tryThenRead, Check.does_bind, Check.does_pure] at run
  obtain ⟨⟨root, outcome⟩, q1, _, r1, ⟨q', q2, _, ⟨e2, a2⟩, ⟨sv, q3, _, r3, ⟨e4, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  obtain ⟨m, qa, qb, eq, sa, r2⟩ := restFirst_does e2
  have a2 : asks h (protocol.restFirst textOnly output files (root, outcome) prompts) = q2 := a2
  rw [← a2, eq] at logged ⊢
  simp only [logged_append, List.append_nil] at logged
  obtain ⟨cost, sound⟩ := K.batch_sound good of fine r1 logged.1
  obtain ⟨quiet, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed good r2 logged.2.1.2
  obtain ⟨quiet', told⟩ := (slot_read r3).2 _ H good logged.2.2
  refine ⟨m, by rwa [List.append_nil, List.map_append, List.sum_append, K.family.weight_silent _ H
    (silent_append.2 ⟨silent_append.2 ⟨sa, quiet⟩, quiet'⟩), add_zero], fun nb => ?_⟩
  obtain ⟨w, found, options, under, under', m', all⟩ := sound nb
  have s := sealed (words_sealed K holds)
  obtain ⟨g, rfl, right⟩ := all _ lt _ (m' ▸ s) _ mask rfl holds _ (told _ _ s)
  exact ⟨w, g, under, under', right⟩

open FlashProve.Proof in
/-- **The compiler keeps the soundness of verdicts for a client that tries variants**, at the error of one check: if the client's
check passes at some variant and the bit check reads a verdict off the client's slot, it is right of the prompt, given that a verdict
right of a variant is right of the prompt. Of the bit check's queries up to 34 count, and of the client's the rest of its check once
more for each variant. -/
theorem Proof.bitCheck_soundTrying {textOnly IsRight} {queries n : ℕ}
    {S : protocol.RoundByRound extract extract' (protocol.verdictGoal textOnly IsRight) error} (K : S.Regular)
    (few : ∀ commitments prompt output proof,
      ((compileBitCheck protocol textOnly).check commitments prompt output proof).asExperimentStep.QueryBound queries)
    (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (bridge : ∀ w g prompt output r, ∀ v ∈ variants prompt, IsRight w g v output r → IsRight w g prompt output r)
    {part} (m : part ∈ protocol.safeguard) :
    VerdictsSound ((compileBitCheck protocol textOnly).trying variants) (protocol.model.extractor extract) (part.extractor extract')
      IsRight (error.compiled (queries + n * 35 + 34)) := by
  intro cq pq State committer hc prover hp
  let slot (proof : protocol.Proof) := number (((protocol.files proof).client.drop 1).take 4)
  refine le_trans ?_ (K.game Prod.fst Prod.snd (second := prover)
    (third := fun c v => if protocol.slots ≤ 2 ^ 32 then (protocol.tryThenRead textOnly c.1 (variants v.1) v.2.1 (protocol.files v.2.2.1)
      (fileFor v.2.2.2 (slot v.2.2.1))).run else pure none)
    (res := fun c log v r => (protocol.files v.2.2.1).safeguardCommitment = c.2 ∧ ∃ q u, r = some (q, slot v.2.2.1, u) ∧
      ¬ ∃ w ∈ protocol.model.extractor extract c.1 log, ∃ g ∈ part.extractor extract' c.2 log, IsRight w g v.1 v.2.1 u)
    (E := {p | p}) hc hp (fun c v => ?_) fun h c log v H good of logged fine first second ⟨same, q, u, yes, no⟩ => ?_)
  · refine prob_two_stages committer.withQueryLog (fun x => prover x.1.2) _ _ _ _
      (fun h x y => (run_step h _ _).trans (run_step h _ _)) (fun h x y => run_step h _ _) _ _ ?_
    rintro h ⟨⟨c, st⟩, log⟩ ⟨p, o, proof, evidence⟩ ⟨yes, u, told, no⟩
    simp only [BitCheck.trying, evaluate_anyAccepts, List.any_map, List.any_eq_true, Function.comp_apply] at yes told
    obtain ⟨v, vm, yes⟩ := yes
    simp only [compileBitCheck, evaluate_bind, evaluate_pure, decide_eq_true_eq] at yes told
    obtain ⟨small, batch, e1, e2⟩ := read_bitCheck told
    refine ⟨yes.2, ?_⟩
    obtain ⟨_, e3⟩ := Option.isSome_iff_exists.1 yes.1
    have e1 : Check.at h (protocol.checkBatch (c.1, (protocol.files proof).safeguardCommitment) (protocol.files proof) (none, none)) =
      some batch := yes.2 ▸ e1
    have e3 : Check.at h _ = _ := e3
    rw [checkClient_split, Check.at_bind, e1, Option.bind_some] at e3
    obtain ⟨q, eq⟩ := restFirst_at vm e3
    refine ⟨q, u, ?_, no⟩
    show DeterministicOracleAlgorithm.evaluate h (ite ..) = _
    rw [if_pos small]
    show Check.at h (protocol.tryThenRead ..) = _
    rw [Protocol.tryThenRead, Check.at_bind, e1, Option.bind_some, Check.at_bind]
    rw [show Check.at h (OptionT.mk (protocol.restFirst textOnly o (protocol.files proof) batch (variants p)) : Check (List Token)) =
      some q from eq, Option.bind_some, Check.at_bind, e2]
    rfl
  · split
    · next small =>
      have := few c v.1 v.2.1 v.2.2.1
      simp only [compileBitCheck] at this
      rw [checkClient_split, OptionT.run_bind, Option.elimM, bind_assoc] at this
      rw [Protocol.tryThenRead, OptionT.run_bind, Option.elimM, add_assoc]
      refine bound_swap (fun batch m _ => ?_) _ _ this
      cases batch with
      | none => trivial
      | some batch =>
        have := Nat.clog_le_of_le_pow small
        have := Nat.mul_le_mul_right 35 (fewVariants v.1)
        refine FewAlg.queryBound (few_le (Counted.step (m := Check) (P := Any) (Q := Any) (a := (variants v.1).length * 35)
          (n := (variants v.1).length * 35 + 34)
          (show FewAlg _ _ _ from FewAlg.mono (fun _ _ _ _ => trivial) (few_restFirst textOnly v.2.1 _ batch small (variants v.1)) le_rfl)
          (fun _ _ => Counted.step (P := Any) (Q := Any) (a := 34) (few_le (few_slotRead batch _) (by omega))
            (fun _ _ => Counted.done (Q := Any) trivial) (by omega)) (by omega)) (by omega))
    · trivial
  · split at yes
    swap
    · cases yes
    next small =>
    rw [if_pos small] at logged ⊢
    obtain ⟨mq, cost, sound⟩ := tryThenRead_sound K good of fine (Check.does_of_at yes) logged
    refine ⟨cost, fun nb => ?_⟩
    obtain ⟨w, g, under, under', right⟩ := sound nb
    exact no ⟨w, first _ under, g, second part m _ (same ▸ under' part m), bridge w g _ _ _ q mq right⟩

end FlashProve.Compiler
