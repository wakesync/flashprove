-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/BareCompiled/GrantedGame.lean: the compiler's games for many checks with two budgets, at the verifier and the bit check that grant every test of work. FreeGame's last two proofs again, with the test that asks nothing. Nothing here names a protocol.
-/
import FaceProof.BareCompiled.FreeGame
import FaceProof.BareCompiled.Granted

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
open MeasureTheory VerifiableInference.AdaptiveParty

theorem Rounds.trees_withoutWork {Name α : Type} : ∀ r : Rounds Name α, r.withoutWork.RegularTrees → r.RegularTrees
  | .accept _, _ | .reject, _ => trivial
  | .message _ k, h | .coins _ k, h | .draw _ k, h | .query _ _ _ k, h => fun v => trees_withoutWork (k v) (h v)
  | .oracle _ _ k, h => ⟨h.1, trees_withoutWork k h.2⟩
  | .work _ k, h => trees_withoutWork k h

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors}

theorem trees_withoutWork (t : protocol.withoutWork.RegularTrees) : protocol.RegularTrees :=
  ⟨⟨t.model.1, t.model.2.1, fun s o => Rounds.trees_withoutWork _ (t.model.2.2 s o)⟩,
    fun part m => have u := forall_withoutWork.1 t.safeguard part m; ⟨u.1, u.2.1, fun s o => Rounds.trees_withoutWork _ (u.2.2 s o)⟩,
    fun s o d d' => Rounds.trees_withoutWork _ (t.batch s o d d')⟩

/-- The check of a batch with the test that asks nothing. -/
def Protocol.grantedBatch (protocol : Protocol Weights Safeguard Verdict) (c : Commitment × Commitment) (files : ProofFiles) : Check (Bytes × protocol.Outcome) :=
  protocol.works.checkBatch granted c files

theorem gr_batch (trees : protocol.RegularTrees) (c files) : GrC (protocol.checkBatch c files (none, none)) (protocol.grantedBatch c files) Any := gr_checkBatch trees c files

theorem at_batch (trees : protocol.RegularTrees) (h c files) : Check.at (zeroed h) (protocol.checkBatch c files (none, none)) = Check.at h (protocol.grantedBatch c files) :=
  at_zeroed (gr_batch trees c files) h

theorem at_rest (h textOnly p o files batch) : Check.at (zeroed h) (protocol.clientRest textOnly p o files batch) = Check.at h (protocol.clientRest textOnly p o files batch) :=
  at_zeroed (.quiet (quiet_clientRest ..)) h

theorem at_slot (h batch file) : Check.at (zeroed h) (protocol.slotRead batch file) = Check.at h (protocol.slotRead batch file) :=
  at_zeroed (.quiet (quiet_slotRead ..)) h

theorem granting_pure {α : Type} (a : α) : granting (pure a) = pure a := rfl

theorem granting_mapM {α β : Type} (f : α → DeterministicOracleAlgorithm β) : ∀ l : List α, granting (l.mapM f) = l.mapM fun a => granting (f a)
  | [] => by simp only [List.mapM_nil, granting_pure]
  | a :: l => by simp only [List.mapM_cons, granting_bind, granting_pure, granting_mapM f l]

theorem granting_rest (textOnly p o files batch) : granting (protocol.clientRest textOnly p o files batch).run = (protocol.clientRest textOnly p o files batch).run :=
  granting_quiet (quiet_clientRest ..)

theorem granting_slot (batch file) : granting (protocol.slotRead batch file).run = (protocol.slotRead batch file).run := granting_quiet (quiet_slotRead ..)

theorem checkEach_granted (trees : protocol.RegularTrees) (h : Hash) (c : Commitment) (ps : List (List Token)) (o : List Token) (files : ProofFiles) :
    asks h (granting (protocol.checkEach false c ps o files)) = asks h (protocol.grantedBatch (c, files.safeguardCommitment) files).run ++
      match Check.at h (protocol.grantedBatch (c, files.safeguardCommitment) files) with
      | none => []
      | some batch => ps.flatMap fun p => asks h (protocol.clientRest false p o files batch).run := by
  unfold Protocol.checkEach Check.at
  rw [granting_bind, (gr_batch trees _ _).1, asks_bind]
  congr 1
  rcases DeterministicOracleAlgorithm.evaluate h (protocol.grantedBatch (c, files.safeguardCommitment) files).run with _ | batch
  · rfl
  · simp only [granting_mapM, granting_bind, granting_pure, granting_rest, asks_mapM, asks_bind, asks_pure, List.append_nil]

theorem eachThenAll_granted (trees : protocol.RegularTrees) (h : Hash) (textOnly : Bool) (c : Commitment) (prompts : List (List Token)) (output : List Token) (files : ProofFiles) (evidence : List Bytes) :
    asks h (granting (protocol.eachThenAll textOnly c prompts output files evidence)) =
      asks h (protocol.grantedBatch (c, files.safeguardCommitment) files).run ++
      match Check.at h (protocol.grantedBatch (c, files.safeguardCommitment) files) with
      | none => []
      | some batch => (prompts.flatMap fun prompt => asks h (protocol.clientRest textOnly prompt output files batch).run) ++
          if evidence.length = protocol.slots then evidence.flatMap fun file => asks h (protocol.slotRead batch file).run else [] := by
  unfold Protocol.eachThenAll Check.at
  rw [granting_bind, (gr_batch trees _ _).1, asks_bind]
  congr 1
  rcases DeterministicOracleAlgorithm.evaluate h (protocol.grantedBatch (c, files.safeguardCommitment) files).run with _ | batch
  · rfl
  · by_cases z : evidence.length = protocol.slots
    · simp only [if_pos z, granting_mapM, granting_bind, granting_pure, granting_rest, granting_slot, asks_mapM, asks_bind, asks_pure, List.append_nil]
    · simp only [if_neg z, granting_mapM, granting_bind, granting_pure, granting_rest, asks_mapM, asks_bind, asks_pure, List.append_nil]

open FlashProve.Proof in
theorem Proof.compile_soundGranted {claim : Weights → List Token → List Token → Prop} {nextToken sample prove} {queries n : ℕ}
    {S : protocol.withoutWork.RoundByRound extract extract' (protocol.withoutWork.replyGoal claim) error} (K₀ : S.Regular)
    (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAdaptiveCounting (grantingWork (compile protocol nextToken sample prove)) (protocol.model.extractor extract) claim variants MovesState
      (error.compiledCounting (queries + n * 35)) := by
  have K := Protocol.RoundByRound.Regular.marked (p := protocol) K₀
  have free := K.workless protocol.works
  have trees := trees_withoutWork K₀.trees
  have costs : ∀ {h H}, _ → _ → _ → _ → ∀ a₀ c c' files, Check.Costs h H _ (protocol.grantedBatch (c, c') files) _ :=
    fun {h H} good of fine bad a₀ c c' files => K.batch_freeCosts (h := h) (H := H) (W := protocol.works) free tests_granted good of fine bad a₀ c c' files
  intro cq cr pq pr N State committer hc hc' prover hp hp'
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_)) (K.gameSeenSteps free id id (party := fun _ s => (prover s).toParty)
    (answer := fun c v => granting (protocol.checkEach false c (variants v.1) v.2.1 (protocol.files v.2.2)))
    (res := fun c log r => (protocol.model.extractor extract c log, r.flatMap (·.2)))
    (E := {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧
      ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output})
    hc hc' (fun _ s => (hp s).toParty) (fun _ s => (hp' s).toParty) (fun c v => granting_bound (checkEach_bound small (fewVariants _) (few c v.1 v.2.1 v.2.2)))
    fun h c log sent H good of logged fine first _ ⟨p, o, mem, no⟩ => ?_)
  · show eventProbability ((committer.withQueryLog.bind fun x => ((grantingWork (compile protocol nextToken sample prove)).interactEach variants x.1.1 (prover x.1.2)).bind
      fun r => .done (protocol.model.extractor extract x.1.1 x.2, r)).run h) _ = _
    congr 1
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [ManyProofsKit.run_bind, AdaptiveProverEach.run_toParty (grantingWork (compile protocol nextToken sample prove)) variants x.1.1 h
      (fun v => granting (protocol.checkEach false x.1.1 (variants v.1) v.2.1 (protocol.files v.2.2))) (fun p o π => by
        simp only [grantingWork, granting_evaluate]; exact checkEach_evaluate (zeroed h) x.1.1 (variants p) o π)]
    simp only [ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind]
  · obtain ⟨e, me, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 me
    simp only [granting_evaluate, checkEach_evaluate, List.mem_map, Prod.mk.injEq] at mem
    obtain ⟨w, wm, rfl, rfl, yes⟩ := mem
    rw [verify_evaluate, at_batch trees] at yes
    simp only [at_rest] at yes
    obtain ⟨⟨⟩, yes⟩ := Option.isSome_iff_exists.1 yes
    obtain ⟨b, e1, e2⟩ := Option.bind_eq_some_iff.1 yes
    have l := logged v mv
    rw [checkEach_granted trees, e1, logged_append] at l
    have shown : ¬ K.family.Clean (short (fn h)) H := fun nb => by
      obtain ⟨-, sound⟩ := K.batch_free (W := protocol.works) free tests_granted good of fine (Check.does_of_at e1) l.1
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed good (Check.does_of_at e2)
        fun y m => l.2 y (List.mem_flatMap.2 ⟨w, wm, m⟩)
      obtain ⟨w', found, options, under, -, m, all⟩ := sound nb
      exact no ⟨w', first _ under, all _ lt _ (m ▸ sealed (words_sealed K holds)) _ rfl (full rfl ▸ holds)⟩
    refine ⟨fun x mx => ?_, shown⟩
    have l := logged x mx
    rw [checkEach_granted trees] at l ⊢
    rw [List.map_append, List.sum_append]
    refine (add_le_add (costs good of fine shown b.2 c _ _ (logged_append.1 l).1) (le_of_eq (K.family.weight_silent _ H ?_))).trans (add_zero _).le
    cases Check.at h (protocol.grantedBatch (c, (protocol.files x.2.2).safeguardCommitment) (protocol.files x.2.2)) with
    | none => exact silent_nil
    | some batch => exact fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent protocol false p _ _ batch h y hy

open FlashProve.Proof in
theorem Proof.bitCheck_soundGranted {textOnly IsRight} {queries n : ℕ}
    {S : protocol.withoutWork.RoundByRound extract extract' (protocol.withoutWork.verdictGoal textOnly IsRight) error} (K₀ : S.Regular)
    (few : ∀ commitments shared, ((compileBitCheck protocol textOnly).read commitments shared []).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    {part} (m : part ∈ protocol.safeguard) :
    VerdictsSoundAdaptiveCounting (bitCheckGrantingWork (compileBitCheck protocol textOnly)) variants (protocol.model.extractor extract) (part.extractor extract') IsRight MovesState
      (error.compiledCounting (queries + n * 35 + protocol.slots * 34)) := by
  have K := Protocol.RoundByRound.Regular.marked (p := protocol) K₀
  have free := K.workless protocol.works
  have trees := trees_withoutWork K₀.trees
  have costs : ∀ {h H}, _ → _ → _ → _ → ∀ a₀ c c' files, Check.Costs h H _ (protocol.grantedBatch (c, c') files) _ :=
    fun {h H} good of fine bad a₀ c c' files => K.batch_freeCosts (h := h) (H := H) (W := protocol.works) free tests_granted good of fine bad a₀ c c' files
  have m₀ : part.marked ∈ protocol.marked.safeguard := congrArg (Option.map Committed.marked) m
  intro cq cr pq pr N State committer hc hc' provider hp hp'
  let bitCheck := bitCheckGrantingWork (compileBitCheck protocol textOnly)
  let slot (proof : protocol.Proof) := number (((protocol.files proof).client.drop 1).take 4)
  let once (c : Commitment × Commitment) (v : List Token × List Token × protocol.Proof × List Bytes) :
      DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × Verdict))) :=
    granting (protocol.eachThenAll textOnly c.1 (variants v.1) v.2.1 ((protocol.files v.2.2.1).under c.2) v.2.2.2)
  let told (c : Commitment × Commitment) (v : List Token × List Token × protocol.Proof × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × Verdict))) :
      List (List Token × Bool) × (ℕ → Option Verdict) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1 ∧ (protocol.files v.2.2.1).safeguardCommitment = c.2)), fun slot => (protocol.together r.2).bind (·.lookup slot))
  have same : ∀ h (c : Commitment × Commitment) v, (bitCheck.answer variants c v).evaluate h = told c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, proof, evidence⟩
    have read := fun slot => read_all (protocol := protocol) (h := zeroed h) (cc := c) (files := { protocol.files proof with client := [] }) (evidence := evidence) (slot := slot)
    have batch : Check.at (zeroed h) (protocol.checkBatch c { protocol.files proof with client := [] } (none, none)) =
      Check.at (zeroed h) (protocol.checkBatch (c.1, ((protocol.files proof).under c.2).safeguardCommitment) ((protocol.files proof).under c.2) (none, none)) := rfl
    rw [evaluate_answer]
    simp only [bitCheck, bitCheckGrantingWork, granting_evaluate, compileBitCheck, evaluate_bind, evaluate_pure, told, once]
    rw [eachThenAll_evaluate]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) (decide_eq_decide.2 (and_congr_left fun guard => ?_))) (funext fun slot => ?_)
    · have under : (protocol.files proof).under c.2 = protocol.files proof := by rw [← guard]
      show (Check.at (zeroed h) (protocol.checkClient textOnly c.1 v o (protocol.files proof))).isSome = true ↔ _
      rw [under, checkClient_split, Check.at_bind]
      cases Check.at (zeroed h) (protocol.checkBatch (c.1, (protocol.files proof).safeguardCommitment) (protocol.files proof) (none, none)) with
      | none => simp
      | some batch =>
        rw [Option.bind_some]
        refine ⟨fun yes => List.mem_map.2 ⟨v, vm, by rw [yes]⟩, fun yes => ?_⟩
        obtain ⟨v', -, e⟩ := List.mem_map.1 yes
        have e1 : v' = v := (Prod.mk.inj e).1
        have e2 := (Prod.mk.inj e).2
        rwa [e1] at e2
    · show (Check.at (zeroed h) (protocol.bitCheck c { protocol.files proof with client := [] } evidence)).bind (·.lookup slot) = _
      rw [read slot, batch]
      cases Check.at (zeroed h) (protocol.checkBatch (c.1, ((protocol.files proof).under c.2).safeguardCommitment) ((protocol.files proof).under c.2) (none, none)) <;> rfl
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (K.gameSeenSteps free Prod.fst Prod.snd (n := N) (party := fun c s => (provider s).map id (told c)) (answer := once)
    (res := fun c log r => ∃ e ∈ r, ∃ q u, (q, true) ∈ e.2.1 ∧ (protocol.together e.2.2).bind (·.lookup (slot e.1.2.2.1)) = some u ∧
      ¬ ∃ w ∈ protocol.model.extractor extract c.1 log, ∃ g ∈ part.extractor extract' c.2 log, IsRight w g q e.1.2.1 u)
    (E := {p | p}) hc hc' (fun c s => (hp s).map _ _) (fun c s => (hp' s).map _ _) (fun c v => granting_bound (eachThenAll_bound_of_read small (fewVariants _) (few c _) _))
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
    rw [granting_evaluate, eachThenAll_evaluate, at_batch trees] at mem hu
    simp only [at_rest, at_slot] at mem hu
    rw [eachThenAll_granted trees] at l₀
    rcases eb : Check.at h (protocol.grantedBatch (c.1, ((protocol.files proof).under c.2).safeguardCommitment) ((protocol.files proof).under c.2))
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
      obtain ⟨-, sound⟩ := K.batch_free (W := protocol.works) free tests_granted good of fine (Check.does_of_at eb) l₀.1
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed good (Check.does_of_at pass)
        fun y hy => l₀.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
      obtain ⟨-, read⟩ := (slot_read (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, mf, hy⟩)
      obtain ⟨w, found, options, under, under', m', all⟩ := sound nb
      have s := sealed (words_sealed K holds)
      obtain ⟨g, rfl, right⟩ := all _ lt ⟨masks, reply, verdict, protocol.sealedPrompt q', o⟩ (m' ▸ s) q' mask rfl holds _ (read _ _ s)
      exact no ⟨w, first _ under, g, second _ m₀ _ (under' _ m₀), right⟩
    refine ⟨fun v mv => ?_, shown⟩
    have l := logged v mv
    dsimp only [once] at l ⊢
    rw [eachThenAll_granted trees] at l ⊢
    rw [List.map_append, List.sum_append]
    refine (add_le_add (costs good of fine shown outcome c.1 _ _ (logged_append.1 l).1) (le_of_eq (K.family.weight_silent _ H ?_))).trans (add_zero _).le
    cases Check.at h (protocol.grantedBatch (c.1, ((protocol.files v.2.2.1).under c.2).safeguardCommitment) ((protocol.files v.2.2.1).under c.2)) with
    | none => exact silent_nil
    | some batch =>
      refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent protocol textOnly p _ _ batch h y hy, ?_⟩
      split
      · exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent _ batch file h y hy
      · exact silent_nil

end FlashProve.Compiler
