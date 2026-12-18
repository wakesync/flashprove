-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundSound.lean: a protocol that is round-by-round knowledge sound compiles to a sound system at the tree extractor.
-/
import FaceProof.RoundBatch
import FaceProof.RoundBind
import FaceProof.RoundFair

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors}

theorem Check.does_of_at {α : Type} {h : Hash} {c : Check α} {a : α} (e : Check.at h c = some a) :
    Check.Does h c a (asks h c.run) := ⟨e, rfl⟩

/-- The client's check after the batch. -/
def Protocol.clientRest (protocol : Protocol Weights Safeguard Verdict) (textOnly : Bool) (prompt output : List Token)
    (files : ProofFiles) (batch : Bytes × protocol.Outcome) : Check Unit :=
  Reading.whole files.client do
    let form ← read 1
    let slot ← read 4
    let otherSeals ← read 64
    let salt ← read 40
    let masks ← read (protocol.maskLength batch.2)
    let (replySeal, replyMask) ← (if form = [0] then do
        let salt ← read 40
        let mask ← read 20
        pure (← hash (tagged 23 (salt ++ mask)), some mask)
      else do
        guard (textOnly ∧ form = [1])
        pure (← read 32, none))
    let head := protocol.prompts.head prompt
    let text := protocol.prompts.text prompt
    let requestSeal ← hash (tagged 6 (salt ++ masks ++ head ++ replySeal ++ wordBytes text ++ wordBytes output))
    checkPaths protocol.slots batch.1 [(number slot, ← hash (tagged 22 (requestSeal ++ otherSeals)))]
    guard (protocol.holds textOnly batch.2 (number slot) masks replyMask prompt output)

theorem checkClient_split (textOnly c prompt output files kept) : protocol.checkClient textOnly c prompt output files kept =
    protocol.checkBatch (c, files.safeguardCommitment) files kept >>= protocol.clientRest textOnly prompt output files := rfl

theorem words_sealed {goal : protocol.Goal} {S : protocol.RoundByRound extract extract' goal error} (K : S.Regular)
    {textOnly outcome slot masks mask prompt output} (holds : protocol.holds textOnly outcome slot masks mask prompt output) :
    Words protocol.prompts K.words.choose prompt output :=
  ⟨K.words.choose_spec.1, K.words.choose_spec.2 _ _ _ _ _ _ _ holds⟩

theorem rest_sealed {X : Bytes → List Dig} {h : Hash} {H : Log} (good : Good X H) {textOnly : Bool} {prompt output : List Token}
    {files : ProofFiles} {root : Bytes} {outcome : protocol.Outcome} {qs : List Bytes}
    (run : Check.Does h (protocol.clientRest textOnly prompt output files (root, outcome)) () qs) (logged : Logged h H qs) :
    let slot := number ((files.client.drop 1).take 4)
    Silent qs ∧ slot < protocol.slots ∧ ∃ masks mask reply verdict, protocol.holds textOnly outcome slot masks mask prompt output ∧
      (textOnly = false → mask = some reply) ∧ (∀ {Fits}, Words protocol.prompts Fits prompt output →
        SealedAt protocol.prompts Fits protocol.slots (protocol.maskLength outcome) H (Dig.ofBytes root) slot
          ⟨masks, reply, verdict, protocol.sealedPrompt prompt, output⟩) := by
  unfold Protocol.clientRest at run
  rw [Reading.does_whole] at run
  rw [Reading.read_bind] at run
  obtain ⟨form, _, lf, ef, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨slot, _, lslot, rfl, run⟩ := run
  rw [ef, List.drop_left' lf, List.take_left' lslot]
  rw [Reading.read_bind] at run
  obtain ⟨others, _, -, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨salt, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨masks, _, lm, -, run⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨⟨reply, mask⟩, _, q2, _, r2, run, rfl⟩ := run
  simp only [] at run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, q3, _, paths, run, rfl⟩ := run
  rw [Reading.does_guard] at run
  obtain ⟨holds, -, rfl⟩ := run
  simp only [asks_hash, evaluate_hash, logged_append, logged_cons, logged_nil, and_true, List.append_nil] at logged paths ⊢
  obtain ⟨l2, l6, l22, l3⟩ := logged
  obtain ⟨quiet, path⟩ := checkPaths_down good paths l3 (by simp) (by simp [Dig.length_bytes])
  obtain ⟨lt, path⟩ := path _ List.mem_cons_self
  rw [ofBytes_hash] at path
  have first : Silent q2 ∧ reply.length = 32 ∧ (textOnly = false → mask = some (behind H (Dig.ofBytes reply) 40)) := by
    split at r2
    · rw [Reading.read_bind] at r2
      obtain ⟨salt', _, ls', -, r2⟩ := r2
      rw [Reading.read_bind] at r2
      obtain ⟨mask', _, -, -, r2⟩ := r2
      rw [Reading.lift_bind] at r2
      obtain ⟨_, r2, rfl⟩ := r2
      rw [Reading.does_pure] at r2
      obtain ⟨e, rfl, rfl⟩ := r2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [asks_hash, evaluate_hash, logged_append, logged_cons, logged_nil, and_true, List.append_nil] at l2 ⊢
      exact ⟨by simp [use_tagged], Dig.length_bytes _, fun _ => by rw [ofBytes_hash, behind_eq good (by omega) l2 ls']⟩
    · rw [Reading.guard_bind] at r2
      obtain ⟨text, r2⟩ := r2
      rw [Reading.read_bind] at r2
      obtain ⟨d, _, ld, -, r2⟩ := r2
      rw [Reading.does_pure] at r2
      obtain ⟨e, rfl, rfl⟩ := r2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨silent_nil, ld, fun n => by simp [n] at text⟩
  refine ⟨by simp [first.1, quiet, use_tagged], lt, masks, mask, _, _, holds, first.2.2, fun w =>
    ⟨prompt, ⟨w, rfl⟩, lm, _, _, salt, Dig.ofBytes reply, ls, path, good.pre l22, ?_, rfl, rfl⟩⟩
  rw [tagged_eq, name_hInput, sealInput]
  dsimp only
  rw [bytes_ofBytes first.2.1]
  exact good.pre l6

/-- The game of a regular protocol: if the honest inputs cost at most the total and the event needs a bad toss. -/
theorem Protocol.RoundByRound.Regular.game {goal : protocol.Goal} {S : protocol.RoundByRound extract extract' goal error} (K : S.Regular)
    {C β γ State ρ : Type} (one two : C → Commitment) {cq pq V : ℕ}
    {committer : Alg (C × State)} {second : State → Alg γ} {third : C → γ → DeterministicOracleAlgorithm β}
    {res : C → QueryLog → γ → β → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ s, (second s).QueryBound pq) (hv : ∀ c v, (third c v).asExperimentStep.QueryBound V)
    (cover : ∀ h c log v H, Game.Good K.places H → Of (fn h) H → Logged h H (asks h (third c v)) →
      S.Good (stringAt (short (fn h)) protocol.randomString) →
      (∀ found, protocol.model.Under H (one c) extract found → protocol.model.extractor extract (one c) log = found) →
      (∀ part ∈ protocol.safeguard, ∀ found, part.Under H (two c) extract' found → part.extractor extract' (two c) log = found) →
      res c log v ((third c v).evaluate h) ∈ E → ((asks h (third c v)).map (K.family.weight (short (fn h)) H)).sum ≤ error.total ∧
        ¬ ∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ) :
    Prob (committer.withQueryLog.bind fun a => (second a.1.2).bind fun v => (third a.1.1 v).asExperimentStep.bind fun r =>
        .done (res a.1.1 a.2 v r)) E ≤ error.compiled V (cq + pq) := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := K.family.fair (((cq + pq : ℕ) : ℝ≥0∞) * error.round + error.total)
  refine (game₂ one two K.few fair bound {g | ¬ S.Good (stringAt g protocol.randomString)} hc hp hv
    fun h c log v H both fine z => ?_).trans ?_
  · have ended := both _ List.mem_cons_self
    obtain ⟨cost, shown⟩ := cover h c log v H ended.good ended.of ended.logged (not_not.1 fine)
      (fun _ ⟨y, my, uy, e⟩ => (ended.extractor _ extract K.model.1 my (K.seven y uy)).trans e)
      (fun part m _ ⟨y, my, uy, e⟩ => ((both (two c) (by simp)).extractor _ extract' (K.safeguard part m).1 my
        (K.seven' m y uy)).trans e) z
    have spent := (ended.account _ _ _ (K.family.price_le _) (fun _ => K.family.price_silent _)
      fun _ => K.family.price_le_weight _).trans (add_le_add le_rfl cost)
    by_contra n
    exact shown fun τ s b => n (bad _ _ τ spent s b)
  · have s := (lintegral_string K.pieces fun s => ¬ S.Good s).le.trans S.string
    refine (add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl).trans (le_of_eq ?_)
    rw [Errors.compiled]; ring

theorem Proof.compile_sound {claim : Weights → List Token → List Token → Prop} {nextToken sample prove} {queries : ℕ}
    {S : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (K : S.Regular)
    (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries) :
    SoundForWith (compile protocol nextToken sample prove) (protocol.model.extractor extract) claim (error.compiled queries) := by
  intro cq pq State committer hc prover hp
  rw [Sh.Game.sound_form]
  refine K.game id id (second := prover) (third := fun c v => protocol.verify c v.1 v.2.1 v.2.2)
    (res := fun c log v r => (protocol.model.extractor extract c log, v.1, v.2.1, r))
    (E := {(extracted, prompt, output, accepted) | accepted = true ∧ ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output})
    hc hp (fun _ _ => few _ _ _ _) fun h c log v H good of logged fine first _ ⟨yes, no⟩ => ?_
  simp only [Protocol.verify, evaluate_bind, evaluate_pure, asks_bind, asks_pure, List.append_nil] at yes logged ⊢
  obtain ⟨⟨⟩, yes⟩ := Option.isSome_iff_exists.1 yes
  have run := Check.does_of_at yes
  generalize asks h _ = qs at run logged ⊢
  rw [checkClient_split, Check.does_bind] at run
  obtain ⟨⟨root, outcome⟩, q1, q2, r1, r2, rfl⟩ := run
  obtain ⟨l1, l2⟩ := logged_append.1 logged
  obtain ⟨cost, sound⟩ := K.batch_sound good of fine r1 l1
  obtain ⟨quiet, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed good r2 l2
  refine ⟨by rwa [List.map_append, List.sum_append, K.family.weight_silent _ H quiet, add_zero], fun nb => ?_⟩
  obtain ⟨w, found, options, under, -, m, all⟩ := sound nb
  exact no ⟨w, first _ under, all _ lt _ (m ▸ sealed (words_sealed K holds)) _ rfl (full rfl ▸ holds)⟩

end FlashProve.Compiler
