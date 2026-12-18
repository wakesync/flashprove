-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundManyVerdicts.lean: verdicts of many answers under one pair of commitments, each decision and reading seen, compiled. One program checks the batch under
the pair once, the client's rest at each variant and the file of every slot; its value gives all decisions and readings. Nothing here names a protocol.
-/
import FaceProof.RoundMany

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors}

open Counted in
theorem eachThenAll_bound_of_read {textOnly : Bool} {queries n : ℕ} (small : protocol.slots ≤ 2 ^ 32) {c : Commitment × Commitment}
    {o : List Token} {files : ProofFiles} {ps : List (List Token)} (fewPs : ps.length ≤ n)
    (few : ((compileBitCheck protocol textOnly).read c { files with client := [] } []).asExperimentStep.QueryBound queries) (evidence : List Bytes) :
    (protocol.eachThenAll textOnly c.1 ps o (files.under c.2) evidence).asExperimentStep.QueryBound (queries + n * 35 + protocol.slots * 34) := by
  have := Nat.clog_le_of_le_pow small
  simp only [compileBitCheck] at few
  rw [bitCheck_split, OptionT.run_bind, Option.elimM, bind_assoc] at few
  unfold Protocol.eachThenAll
  rw [add_assoc]
  refine bound_swap (fun batch m _ => ?_) _ _ few
  cases batch with
  | none => trivial
  | some batch =>
    have := Nat.mul_le_mul_right 35 fewPs
    have reads : ∀ file, FewAlg (protocol.slotRead batch file).run 34 Any := fun file => by
      have := few_slotRead (protocol := protocol) batch file
      exact FewAlg.mono (a := 2 + Nat.clog 2 protocol.slots) (fun _ _ => trivial) (show FewAlg _ _ _ from this) (by omega)
    by_cases z : evidence.length = protocol.slots
    · simp only [if_pos z]
      refine FewAlg.queryBound (Q := Any) (few_le (step (m := DeterministicOracleAlgorithm) (a := ps.length * 35) (n := ps.length * 35 + protocol.slots * 34)
        (few_mapM (m := DeterministicOracleAlgorithm) (c := 35) fun p _ =>
          step (show FewAlg _ _ _ from few_le (few_rest protocol textOnly p o (files.under c.2) batch) (by omega)) (fun _ _ => done trivial) le_rfl)
        (fun _ _ => step (m := DeterministicOracleAlgorithm) (a := evidence.length * 34)
          (few_mapM (m := DeterministicOracleAlgorithm) (c := 34) fun file _ => reads file)
          (fun _ _ => done trivial) (by rw [z]; omega)) (by omega)) (by omega))
    · simp only [if_neg z]
      refine FewAlg.queryBound (Q := Any) (few_le (step (m := DeterministicOracleAlgorithm) (a := ps.length * 35) (n := ps.length * 35 + protocol.slots * 34)
        (few_mapM (m := DeterministicOracleAlgorithm) (c := 35) fun p _ =>
          step (show FewAlg _ _ _ from few_le (few_rest protocol textOnly p o (files.under c.2) batch) (by omega)) (fun _ _ => done trivial) le_rfl)
        (fun _ _ => few_le (done trivial) (Nat.zero_le _)) (by omega)) (by omega))

theorem mem_of_lookup_nat {β : Type} {k : ℕ} {u : β} : ∀ {l : List (ℕ × β)}, l.lookup k = some u → (k, u) ∈ l
  | [], e => nomatch e
  | a :: t, e => by
    rw [List.lookup_cons] at e
    split at e
    · next z =>
      obtain rfl := Option.some.inj e
      rw [show k = a.1 from eq_of_beq z]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_nat e)

open FlashProve.Proof in
/-- **The compiler keeps the soundness of verdicts for many answers** against a provider that sees each decision and each reading. -/
theorem Proof.bitCheck_soundAdaptive {textOnly IsRight} {queries n : ℕ}
    {S : protocol.RoundByRound extract extract' (protocol.verdictGoal textOnly IsRight) error} (K : S.Regular)
    (few : ∀ commitments shared, ((compileBitCheck protocol textOnly).read commitments shared []).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    {part} (m : part ∈ protocol.safeguard) :
    VerdictsSoundAdaptiveAtEach (compileBitCheck protocol textOnly) variants (protocol.model.extractor extract) (part.extractor extract') IsRight
      (error.compiledForMany (queries + n * 35 + protocol.slots * 34)) := by
  intro cq pq N State committer hc provider hp
  let bitCheck := compileBitCheck protocol textOnly
  let slot (proof : protocol.Proof) := number (((protocol.files proof).client.drop 1).take 4)
  let once (c : Commitment × Commitment) (v : List Token × List Token × protocol.Proof × List Bytes) :
      DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × Verdict))) :=
    protocol.eachThenAll textOnly c.1 (variants v.1) v.2.1 ((protocol.files v.2.2.1).under c.2) v.2.2.2
  let told (c : Commitment × Commitment) (v : List Token × List Token × protocol.Proof × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × Verdict))) :
      List (List Token × Bool) × (ℕ → Option Verdict) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1 ∧ (protocol.files v.2.2.1).safeguardCommitment = c.2)), fun slot => (protocol.together r.2).bind (·.lookup slot))
  have same : ∀ h (c : Commitment × Commitment) v, (bitCheck.answer variants c v).evaluate h = told c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, proof, evidence⟩
    have read := fun slot => read_all (protocol := protocol) (h := h) (cc := c) (files := { protocol.files proof with client := [] }) (evidence := evidence) (slot := slot)
    have batch : Check.at h (protocol.checkBatch c { protocol.files proof with client := [] } (none, none)) =
      Check.at h (protocol.checkBatch (c.1, ((protocol.files proof).under c.2).safeguardCommitment) ((protocol.files proof).under c.2) (none, none)) := rfl
    rw [evaluate_answer]
    simp only [bitCheck, compileBitCheck, evaluate_bind, evaluate_pure, told, once]
    rw [eachThenAll_evaluate]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) (decide_eq_decide.2 (and_congr_left fun guard => ?_))) (funext fun slot => ?_)
    · have under : (protocol.files proof).under c.2 = protocol.files proof := by rw [← guard]
      show (Check.at h (protocol.checkClient textOnly c.1 v o (protocol.files proof))).isSome = true ↔ _
      rw [under, checkClient_split, Check.at_bind]
      cases Check.at h (protocol.checkBatch (c.1, (protocol.files proof).safeguardCommitment) (protocol.files proof) (none, none)) with
      | none => simp
      | some batch =>
        rw [Option.bind_some]
        refine ⟨fun yes => List.mem_map.2 ⟨v, vm, by rw [yes]⟩, fun yes => ?_⟩
        obtain ⟨v', -, e⟩ := List.mem_map.1 yes
        have e1 : v' = v := (Prod.mk.inj e).1
        have e2 := (Prod.mk.inj e).2
        rwa [e1] at e2
    · show (Check.at h (protocol.bitCheck c { protocol.files proof with client := [] } evidence)).bind (·.lookup slot) = _
      rw [read slot, batch]
      cases Check.at h (protocol.checkBatch (c.1, ((protocol.files proof).under c.2).safeguardCommitment) ((protocol.files proof).under c.2) (none, none)) <;> rfl
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (K.gameSeen Prod.fst Prod.snd (n := N) (party := fun c s => (provider s).map id (told c)) (answer := once)
    (res := fun c log r => ∃ e ∈ r, ∃ q u, (q, true) ∈ e.2.1 ∧ (protocol.together e.2.2).bind (·.lookup (slot e.1.2.2.1)) = some u ∧
      ¬ ∃ w ∈ protocol.model.extractor extract c.1 log, ∃ g ∈ part.extractor extract' c.2 log, IsRight w g q e.1.2.1 u)
    (E := {p | p}) hc (fun c s => (hp s).map _ _) (fun c v => eachThenAll_bound_of_read small (fewVariants _) (few c _) _)
    fun h c log sent H good of logged fine first second yes => ?_)
  · show eventProbability ((committer.withQueryLog.bind fun a => ((provider a.1.2).interact (bitCheck.answer variants a.1.1)).bind fun r =>
      .done (protocol.model.extractor extract a.1.1.1 a.2, part.extractor extract' a.1.1.2 a.2, r)).run h) _ ≤ _
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id (told a.1.1) h _ _ (same h _) _ _ _ ?_
    rintro r ⟨p, o, proof, evidence, decisions, readings, variant, mem, yes, u, mu, no⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((same h _ _).symm.trans e')
    obtain ⟨v, vm, e⟩ := List.mem_map.1 yes
    have e1 : v = variant := (Prod.mk.inj e).1
    have e2 := of_decide_eq_true (Prod.mk.inj e).2
    subst e1
    exact ⟨_, List.mem_map.2 ⟨_, hx, rfl⟩, v, u, e2.1, mu, no⟩
  · obtain ⟨e, me, q, u, mem, hu, no⟩ := yes
    obtain ⟨⟨p, o, proof, evidence⟩, mv₀, rfl⟩ := List.mem_map.1 me
    have l₀ := logged _ mv₀
    dsimp only [once] at mem hu no l₀
    rw [eachThenAll_evaluate] at mem hu
    rw [eachThenAll_asks] at l₀
    rcases eb : Check.at h (protocol.checkBatch (c.1, ((protocol.files proof).under c.2).safeguardCommitment) ((protocol.files proof).under c.2) (none, none))
      with _ | ⟨root, outcome⟩
    · rw [eb] at mem
      cases mem
    simp only [eb] at mem hu l₀
    obtain ⟨verdicts, ht, hl⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨vs, hm, hp'⟩ := Option.bind_eq_some_iff.1 ht
    split at hp'
    swap
    · cases hp'
    obtain rfl := Option.some.inj hp'
    have inside := mem_of_lookup_nat hl
    by_cases z : evidence.length = protocol.slots
    swap
    · rw [if_neg z, List.mapM_nil] at hm
      obtain rfl : [] = vs := Option.some.inj hm
      cases inside
    rw [if_pos z, option_mapM_id] at hm
    rw [if_pos z, logged_append, logged_append] at l₀
    obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ inside
    obtain ⟨q', hq, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, pass⟩ := Prod.mk.inj e
    obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
    have shown : ¬ K.family.Clean (short (fn h)) H := fun nb => by
      obtain ⟨-, sound⟩ := K.batch_sound good of fine (Check.does_of_at eb) l₀.1
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed good (Check.does_of_at pass)
        fun y hy => l₀.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
      obtain ⟨-, read⟩ := (slot_read (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, mf, hy⟩)
      obtain ⟨w, found, options, under, under', m', all⟩ := sound nb
      have s := sealed (words_sealed K holds)
      obtain ⟨g, rfl, right⟩ := all _ lt _ (m' ▸ s) _ mask rfl holds _ (read _ _ s)
      exact no ⟨w, first _ under, g, second part m _ (under' part m), right⟩
    refine ⟨fun v mv => ?_, shown⟩
    have l := logged v mv
    dsimp only [once] at l ⊢
    rw [eachThenAll_asks] at l ⊢
    rw [List.map_append, List.sum_append]
    refine (add_le_add (K.batch_costs good of fine shown outcome c.1 _ _ (logged_append.1 l).1) (le_of_eq (K.family.weight_silent _ H ?_))).trans (add_zero _).le
    cases Check.at h (protocol.checkBatch (c.1, ((protocol.files v.2.2.1).under c.2).safeguardCommitment) ((protocol.files v.2.2.1).under c.2) (none, none)) with
    | none => exact silent_nil
    | some batch =>
      refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent protocol textOnly p _ _ batch h y hy, ?_⟩
      split
      · exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent _ batch file h y hy
      · exact silent_nil

end FlashProve.Compiler
