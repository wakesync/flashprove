-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Catalog.Bridge
import Proofs.Catalog.Like
import Proofs.Keyed.Reframed

open scoped Proofs.Conditions

/-! Proofs for one member of a catalog stay sound amid proofs for the others, each under commitments of its own. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped ENNReal Classical
namespace Proofs.Among
open Statements Proofs.Games
open VerifiableInference (DeterministicOracleAlgorithm)

section
variable {ι : Type} {Sent Seen : ι → Type} {answer : ∀ i, KL.Bond.Ids → Sent i → DeterministicOracleAlgorithm (Seen i)} {Lost : ∀ i, KL.Bond.Ids → Trace → Sent i → Seen i → Prop}

theorem rare_alone {ε j} (only : ∀ i, i = j)
    (rare : RareMany (fun h c x => (answer j c x).evaluate h) (fun h c log x => Lost j c log x ((answer j c x).evaluate h)) ε) :
    RareMany (fun h c x => (answerAny answer c x).evaluate h)
      (fun h c log x => LostAt Lost j c log x ((answerAny answer c x).evaluate h)) ε := by
  have told : RareMany (fun h (c : ι → KL.Bond.Ids) x => (answer j (c j) x).evaluate h)
      (fun h c log x => Lost j (c j) log x ((answer j (c j) x).evaluate h)) ε := fun n n' k State committer bc adversary ba => by
    refine le_of_eq_of_le ?_ (rare n n' k State ((fun x => (x.1 j, x.2)) <$> committer) ((queryBound_map ..).2 bc) adversary ba)
    simp only [run_log_map, PMF.bind_map, Function.comp_def]
  refine told.mono (fun x => only x.1 ▸ x.2) (fun _ s => ⟨j, s⟩) ?_ ?_
  · rintro h c ⟨i, x⟩; cases only i; exact evaluate_answerAny ..
  · rintro h c log ⟨i, x⟩ lost; cases only i; exact lost.2 _ (evaluate_answerAny ..)
end

variable (K : Catalog) (j : Fin (K.last + 1))

def outputsAt : Game where
  Commitments := Fin (K.last + 1) → Commitment × Commitment
  Message := Submission × Σ i, (K.iop i).Proof
  Reply := List (List Token)
  replyTo C := fun (r, ⟨i, proof⟩) => (K.iop i).acceptedPrompts (C i).1 r proof
  Wins C Q run := ∃ r proof prompts, ((r, ⟨j, proof⟩), prompts) ∈ run ∧
    ∃ x ∈ prompts, ¬ ∃ w ∈ (K.member j).extractor (C j).1 Q, (K.iop j).ValidOutput w x r.output

def requestsAt : Game where
  Commitments := Fin (K.last + 1) → Commitment × Commitment
  Message := Submission × (Σ i, (K.iop i).Proof) × SlotRequest
  Reply := List (List Token) × Bool
  replyTo C := fun (r, ⟨i, proof⟩, b) => (K.iop i).bothChecks (C i).1 (C i).2 r proof b
  Wins C Q run := ∃ r proof b prompts, ((r, ⟨j, proof⟩, b), prompts, true) ∈ run ∧ b.slot = slotNumber proof.2.2.slotString ∧ ∃ x ∈ prompts,
      ¬ ∃ w ∈ (K.member j).extractor (C j).1 Q, ∃ g ∈ (K.member j).safeguardExtractor (C j).2 Q,
        (K.iop j).ValidOutput w x r.output ∧ b.bits = (K.iop j).bits proof.1 w g x r.output

abbrev systemOf (i) := (K.sets i).onceSystem (K.member i).idleRoomsProver

theorem outputsAt_like : Like (outputsAt K j)
    (answerAny fun i c (x : _ × _ × (systemOf K i).Proof) => VerifiableInference.checkEach ((systemOf K i).verify c.1 · x.2.1 x.2.2) (anyPrompts x.1))
    fun c log l => ∃ y ∈ l, LostAt (fun i c => KL.Visit.Replies (systemOf K i) (K.sets i).extractor (K.sets i).ValidOutput c.1) j c log y.1 y.2 := by
  refine ⟨fun x => ⟨x.2.1, promptCode x.1, x.1.output, (K.member x.2.1).srcProof x.2.2⟩, fun _ s => marked s.2, ?_, ?_⟩
  · rintro h c ⟨r, i, π⟩
    refine (evaluate_acceptedPrompts ..).trans ?_
    simp only [evaluate_answerAny, evaluate_checkEach, anyPrompts_code, marked_map, promptsAt, (K.member i).verify_eq]; rfl
  · rintro h c log l ⟨r, π, prompts, mem, x, i, no⟩
    obtain ⟨_, sent, ⟨⟩⟩ := List.mem_map.1 mem
    obtain ⟨i, yes⟩ := List.mem_filter.1 (show x ∈ promptsAt (K.iop j) h (c j).1 r π from evaluate_acceptedPrompts (K.iop j) h (c j).1 r π ▸ i)
    refine ⟨_, List.mem_map_of_mem sent, rfl, fun s e => ?_⟩
    rw [evaluate_answerAny] at e; cases e
    refine ⟨x, ?_, mt ((K.member j).lifts.of fun w => ((K.member j).valid_of (K.member j).full_outputsAgree w x _).2) no⟩
    simp only [evaluate_checkEach, anyPrompts_code]
    exact List.mem_map.2 ⟨x, i, congrArg _ (byKernel% (((K.member j).verify_eq h (c j).1 x r.output π).symm.trans yes))⟩

abbrev bitCheckOf (i : Fin (K.last + 1)) : VerifiableInference.BitCheck := (K.sets i).onceBitCheckSome

theorem bitCheckOf_agrees (i) : BitCheckAgrees (K.iop i) (bitCheckOf K i) (K.member i).srcProof id (fun p v => ((K.member i).placementEquiv p, v)) false :=
  (K.member i).bitCheckSomeAgrees

/-- The page's two results, from what the implementation shows. -/
def bothOf {α : Type} (b : SlotRequest) (s : List (List Token × Bool) × (ℕ → Option (α × ℕ))) : List (List Token) × Bool :=
  (marked s.1, decide ((s.2 b.slot).map (·.2) = some b.bits))

section
variable (h) (c : Commitment × Commitment) (r : Submission) (π : (K.iop j).Proof) (b : SlotRequest)
theorem answer_eq (e : List Bytes) : ((bitCheckOf K j).answer anyPrompts c (promptCode r, r.output, (K.member j).srcProof π, e)).evaluate h =
    (r.prompts.map fun x => (x, ((bitCheckOf K j).check c x r.output ((K.member j).srcProof π)).evaluate h),
      fun slot => (((K.iop j).readOpenings c π e false).evaluate h slot).map fun v => ((K.member j).placementEquiv π.1, v)) := by
  simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, anyPrompts_code]
  exact Prod.ext rfl (funext ((bitCheckOf_agrees K j).read h _ π e))

theorem both_eq : ((K.iop j).bothChecks c.1 c.2 r π b).evaluate h =
    bothOf b (((bitCheckOf K j).answer anyPrompts c (promptCode r, r.output, (K.member j).srcProof π, [b.opening])).evaluate h) := by
  erw [bothChecks_eq, answer_eq]
  exact Prod.ext (((bitCheckOf_agrees K j).prompts h c r π).trans (marked_map ..).symm) (decide_eq_decide.2 (iff_of_eq (congrArg (· = _) ((Option.map_map ..).trans Option.map_id').symm)))

/-- A wrong request that passes both checks is a wrong reading. -/
theorem readings_of {log prompts x} (e : ((K.iop j).bothChecks c.1 c.2 r π b).evaluate h = (prompts, true)) (slot : b.slot = slotNumber π.2.2.slotString) (yes : x ∈ prompts)
    (no : ¬ ∃ w ∈ (K.member j).extractor c.1 log, ∃ g ∈ (K.member j).safeguardExtractor c.2 log, (K.iop j).ValidOutput w x r.output ∧ b.bits = (K.iop j).bits π.1 w g x r.output) :
    let m := (promptCode r, r.output, (K.member j).srcProof π, [b.opening])
    KL.Visit.Readings (bitCheckOf K j) (K.sets j).extractor (K.sets j).safeguardExtractor (KL.Final.OnRequests.Proof.BothIn (K.sets j)) c log m (((bitCheckOf K j).answer anyPrompts c m).evaluate h) := by
  rw [bothChecks_eq] at e
  obtain ⟨rfl, read⟩ := Prod.mk.inj e
  rw [(bitCheckOf_agrees K j).prompts h c r π] at yes
  obtain ⟨i, yes⟩ := List.mem_filter.1 yes
  replace read := of_decide_eq_true read
  rw [slot, slotNumber] at read
  intro m; rw [show ((bitCheckOf K j).answer anyPrompts c m).evaluate h = _ from answer_eq ..]
  refine ⟨x, List.mem_map.2 ⟨x, i, congrArg _ yes⟩, _, Option.mem_map_of_mem _ (((bitCheckOf_agrees K j).slot π).symm ▸ read :), mt ((K.member j).lifts.of fun w => ?_) no⟩
  exact pull_of (e := (K.member j).safeguardEquiv) fun g k => ⟨((K.member j).valid_of (K.member j).full_outputsAgree w x _).2 k.1, ((K.member j).isReading_of_accepted (K.member j).full_verdictsAgree _ _ _
    ⟨_, _, _, (((bitCheckOf_agrees K j).check ..).1 yes).1⟩ _ g _).1 k.2⟩
end

theorem requestsAt_like : Like (requestsAt K j) (answerAny fun i => (bitCheckOf K i).answer anyPrompts) fun c log l => ∃ y ∈ l,
    LostAt (fun i => KL.Visit.Readings (bitCheckOf K i) (K.sets i).extractor (K.sets i).safeguardExtractor (KL.Final.OnRequests.Proof.BothIn (K.sets i))) j c log y.1 y.2 := by
  refine ⟨fun x => ⟨x.2.1.1, promptCode x.1, x.1.output, (K.member x.2.1.1).srcProof x.2.1.2, [x.2.2.opening]⟩, fun x s => bothOf x.2.2 s.2, ?_, ?_⟩
  · rintro h c ⟨r, ⟨i, π⟩, b⟩
    rw [evaluate_answerAny]; exact both_eq K i h (c i) r π b
  · rintro h c log l ⟨r, π, b, prompts, mem, slot, x, i, no⟩
    obtain ⟨_, sent, same⟩ := List.mem_map.1 mem
    obtain ⟨rfl, same⟩ := Prod.mk.inj same
    refine ⟨_, List.mem_map_of_mem sent, rfl, fun s eq => ?_⟩
    rw [evaluate_answerAny] at eq; cases eq
    exact readings_of K j h (c j) r π b same slot i no

theorem errorAmidOthers_eq : errorAmidOthers = KL.Visit.errorInTurns := funext₂ fun n k => by
  simp only [KL.Visit.errorInTurns, show KL.stringError = 1 / 2 ^ 124 by rw [← KL.up_strung]; simp [KL.up, KL.strung], errorAmidOthers, FlashProve.Compiler.collisionError, div_eq_mul_inv]; push_cast; ring

theorem hard_amid : (outputsAt K j).Hard errorAmidOthers ∧ (requestsAt K j).Hard errorAmidOthers := by
  have desks i := benches (K.sets i) (K.member i).roomsFormedOnce anyPrompts_length (K.member i).idleRoomsProver
  obtain ⟨a, b, steady⟩ := steady (K.sets j)
  rw [errorAmidOthers_eq]
  exact ⟨(outputsAt_like K j).src (hard_among (desks · |>.1) j fun c log later x s k _ ⟨p, yes, no⟩ => ⟨p, yes, fun ⟨w, found, v⟩ => no ⟨w, (steady _ _ _ k).1 w found, v⟩⟩),
    (requestsAt_like K j).src (hard_among (desks · |>.2) j fun c log later x s k k' ⟨p, yes, r, seen, no⟩ =>
      ⟨p, yes, r, seen, fun ⟨w, found, g, found', v⟩ => no ⟨w, (steady _ _ _ k).1 w found, g, (steady _ _ _ k').2 g found', v⟩⟩)⟩

theorem rare_sites {Sent Seen : Type} {reply : Hash → Commitment × (Fin (K.last + 1) → KL.Bond.Ids) → Sent → Seen} {bad ε} (rare : RareMany reply bad ε) :
    RareMany (fun h c => reply h (default, c)) (fun h c => bad h (default, c)) ε := fun n n' k State committer bc adversary ba => by
  refine le_of_eq_of_le ?_ (rare n n' k State ((fun x => ((default, x.1), x.2)) <$> committer) ((queryBound_map ..).2 bc) adversary ba)
  simp only [run_log_map, PMF.bind_map, Function.comp_def]

open KL.Final KL.Final.Sets VerifiableInference in
theorem readings_atSite (read : K.IsRead) : VerdictsSoundAdaptiveAtEach (KL.Final.atSites (fun i => bitCheckOf K i) fun _ (e : List Bytes) => e) anyPrompts (fun _ _ => some ())
    (fun c l => some ((K.sets j).extractor (c j).1 l, (K.sets j).safeguardExtractor (c j).2 l))
    (fun _ x p o v => ∀ same : v.1 = j, ∃ w ∈ x.1, ∃ s ∈ x.2, OnRequests.Proof.BothIn (K.sets j) w s p o (same ▸ v.2)) keyedErrorForMany := by
  refine KL.Among.follows (UnderRoot.Proof.onceAtSite read.toSource read.formed false anyPrompts anyPrompts_length j) (A := KL.Final.atSites (fun i => bitCheckOf K i) fun _ (e : List Bytes) => e)
    (fun c x => (⟨x.1.1, x.1.2.1, x.1.2.2.1, { x.1.2.2.2.1 with safeguardCommitment := (c.2 x.1.1).2 }, x.1.2.2.2.2⟩, x.2)) (fun c π => π.2.2.2.1.safeguardCommitment = (c.2 π.1).2)
    (fun r => r.2.join.map (⟨r.1, ·⟩)) (fun h c π y => ⟨fun p o => ?_, rfl, ?_⟩) ?_
  · refine ((Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)).trans ?_
    by_cases e : π.2.2.2.1.safeguardCommitment = (c.2 π.1).2; swap; · exact (decide_eq_false fun z => e z.2).trans (by rw [decide_eq_false e]; rfl)
    rw [decide_eq_true e, Bool.true_and]; dsimp only; rw [← e]
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans (.symm ((Src.evaluate_endRuled ..).trans ((Src.evaluate_bind ..).trans rfl)))
  · refine (Src.evaluate_bind ..).trans (funext fun slot => .symm ((congrArg (Option.bind · _) (Once.Proof.told false (·.2) h c _ _ slot rfl)).trans ?_))
    refine (congrArg (fun x : DeterministicOracleAlgorithm (ℕ → Option (K.sets π.1).bitCheck.Reading) => (x.evaluate h slot).map (Sigma.mk (β := fun kit => (K.sets kit).bitCheck.Reading) π.1))
      (Once.Proof.unseen (K.sets π.1) false (c.2 π.1) ((K.sets π.1).onceBitCheck.shared π.2) y (c.2 π.1).2)).trans ?_
    rfl
  · rintro c c' log p o ⟨i, r⟩ u m _ ⟨⟩ _ ⟨⟩ k
    obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 m
    refine ⟨_, rfl, _, rfl, ?_⟩
    rintro ⟨⟩
    obtain ⟨w, a, b⟩ := k rfl
    obtain ⟨s, d, u⟩ := (b rfl).2 _ (Option.join_eq_some_iff.1 n)
    exact ⟨w, a, s, d, (b rfl).1, u x rfl⟩

theorem hard_read (read : K.IsRead) : (outputsAt K j).Hard soundnessErrorForMany ∧ (requestsAt K j).Hard soundnessErrorForMany := by
  rw [soundnessErrorForMany_eq]
  refine ⟨(outputsAt_like K j).hard ((rare_sites K (rare_readings (KL.Final.Sets.UnderRoot.Proof.onceAtSite read.toSource read.formed false anyPrompts anyPrompts_length j))).mono
      (fun x => (x.2.1, x.2.2.1, ⟨x.1, x.2.2.2⟩, [])) (fun x s => ⟨x.1, s.1⟩) ?_ ?_),
    (requestsAt_like K j).hard ((rare_sites K (rare_readings (readings_atSite K j read))).mono
      (fun x => (x.2.1, x.2.2.1, ⟨x.1, x.2.2.2.1⟩, x.2.2.2.2)) (fun x s => ⟨x.1, s.1, fun slot => (s.2 slot).bind fun r => if e : r.1 = x.1 then some (e ▸ r.2) else none⟩) ?_ ?_)⟩
  · rintro h c ⟨i, p, o, π⟩
    simp only [evaluate_answerAny, VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach]; rfl
  · rintro h c log ⟨i, p, o, π⟩ ⟨rfl, lost⟩
    obtain ⟨x, yes, no⟩ := lost _ (evaluate_answerAny ..)
    obtain ⟨r, seen⟩ := KL.Final.Sets.Once.Proof.always (sets := K.sets) false (·.2) h (default, c) ⟨_, (K.sets _).onceBitCheck.shared π⟩ [] ((K.sets _).onceBitCheck.slot π)
    simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach] at yes ⊢
    refine ⟨x, yes, _, seen, ?_⟩
    rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩
    obtain ⟨w, a, b⟩ := k rfl
    exact no ⟨w, a, (b rfl).1⟩
  · rintro h c ⟨i, p, o, π, e⟩
    simp only [evaluate_answerAny, VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach]
    refine congrArg (Sigma.mk i) (Prod.ext rfl (funext fun slot => .symm ?_))
    refine (congrArg (fun r : ℕ → _ => Option.bind (r slot) _) (Src.evaluate_bind ..)).trans ?_
    show Option.bind (Option.map _ ?x) _ = ?x
    cases ?x <;> simp
  · rintro h c log ⟨i, p, o, π, e⟩ ⟨rfl, lost⟩
    obtain ⟨x, yes, r, seen, no⟩ := lost _ (evaluate_answerAny ..)
    simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach] at yes seen ⊢
    refine ⟨x, yes, ⟨_, r⟩, (congrFun (Src.evaluate_bind ..) _).trans (Option.mem_map_of_mem _ seen), ?_⟩
    rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩
    exact no (k rfl)

/-- The error for one member. -/
def errorAt (n k : ℕ) : ℝ≥0∞ := if K.last = 0 ∨ K.IsRead then soundnessErrorForMany n k else errorAmidOthers n k

theorem hard_at : (outputsAt K j).Hard (errorAt K) ∧ (requestsAt K j).Hard (errorAt K) := by
  unfold errorAt
  split; swap; · exact hard_amid K j
  next one =>
  obtain one | read := one; swap; · exact hard_read K j read
  have only (i : Fin (K.last + 1)) : i = 0 := Fin.ext (by have := i.2; simp; omega)
  cases only j
  have src := KL.Final.Rooms.Once.soundnessForManyProofs (K.member 0).rooms (K.member 0).roomsFormedOnce (K.member 0).idleRoomsProver _ anyPrompts_length
  rw [soundnessErrorForMany_eq]
  refine ⟨(outputsAt_like K 0).hard (rare_alone only fun n n' k State committer bc adversary ba => ?_),
    (requestsAt_like K 0).hard (rare_alone only (rare_readings (KL.Final.OnRequests.Proof.manyRooms anyPrompts_length _ (K.member 0).roomsFormedOnce)))⟩
  refine le_of_eq_of_le ?_ (rare_replies src.1 n n' k State ((fun x => (x.1.1, x.2)) <$> committer) ((queryBound_map ..).2 bc) adversary ba)
  simp only [run_log_map, PMF.bind_map, Function.comp_def]

end Proofs.Among
