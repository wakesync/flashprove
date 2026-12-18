-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Published.lean: the six statements of FlashProve 0.16.0, of one system, in a copy of its definitions and numbers (names under FlashProve0160). The shapes of the six, Refused and
TheirCanServe are typed again here. They are not the same six. At G = 0, at fixed places, with a prover for one request at a fixed class: 1 and 2 hold; 3 to 5 hold over our requests, 4 at our numbers; 6 is not met.
The service of KL/Final proves every well-formed reply at its class and tells that class. Where the text of 0.16.0 fails for this system, a theorem says so. -/
import KL.PublishedProof
noncomputable section
namespace KL.Published
open KL.Klv KL.Final FlashProve0160 FlashProve0160.Bridge FlashProve0160.AtEveryRequest
open FlashProve.Compiler.CodeToy.Argument (noFiles)
open scoped ENNReal Classical
variable {setup : Final.Setup} (provider : Provider setup) (safeguard : setup.Safeguard) (scoreClass : ℕ) (head : List Token)

/-! ## The system -/

/-- **The system** of final statement 6 at fixed places, with a class and some words before each prompt. With no words, a prompt begins with its seed and temperature.
With a seed and the temperature 0, a prompt is tokens and decoding is greedy, as in 0.16.0. -/
abbrev inLibrary : VerifiableInference.ArgumentSystem :=
  behind (Single.system setup.kernel provider.planned provider.tables safeguard provider.somePlaces) (scoreClass :: head) fun weights tokens => setup.nextToken weights (head ++ tokens)
def system : ArgumentSystem := toPublished (inLibrary provider safeguard scoreClass head)
/-- The same where each prompt begins with its class. -/
def systemAtAnyClass : ArgumentSystem :=
  toPublished (behind (Single.system setup.kernel provider.planned provider.tables safeguard provider.somePlaces) [] fun weights prompt => setup.nextToken weights prompt.tail)
variable (setup) in
/-- Our set of requests. It doesn't read the weights. -/
def CanServe (_ : setup.Weights) (prompt output : List Token) : Prop := setup.WellFormed (scoreClass :: head ++ prompt) output
def Refused (system : ArgumentSystem) (canServe : system.Weights → List Token → List Token → Prop) (weights : system.Weights) (request : Request) : Prop :=
  ¬(canServe weights request.1 request.2 ∧ system.IsModelOutput weights request.1 request.2)
/-- The text of CanServe in 0.16.0, at the system's next token, and the two bounds on lengths by which it also refuses. Its vocabulary is 202,048. -/
def TheirCanServe (vocabulary : ℕ) (system : ArgumentSystem) (weights : system.Weights) (prompt output : List Token) : Prop :=
  (∀ token ∈ prompt ++ output, token < vocabulary) ∧ output ≠ [] ∧ (system.nextToken weights (zeroFilledWindow prompt output)).isSome = true ∧ prompt ≠ [] ∧ (prompt ++ output).length ≤ 1025
/-- Up to how many proofs the error of zero knowledge is shown to be within that of 0.16.0. -/
def repliesAtTheirError : ℕ := min provider.batchLimit (if tier setup.schedules.pair = 2 ^ 48 then 1000 else 900)
def Small (error : ℕ → ℕ → ℝ≥0∞) : Prop := ∀ asked replies, asked ≤ finalVerifierQueries →
  (replies ≤ provider.batchLimit → error asked replies ≤ zeroKnowledgeError setup) ∧ (replies ≤ repliesAtTheirError provider → error asked replies ≤ finalZeroKnowledgeError)
variable (setup) in
/-- A bound on the honest side's queries, those of the rule that ends a search included: under 2^52, or 2^55. -/
def ourBudget : ℕ := 3 * (2 ^ 48 + 4 * tier setup.schedules.pair)
local notation "S" => system provider safeguard scoreClass head
local notation "Can" => CanServe setup scoreClass head

theorem system_isTheArgument : let A := inLibrary provider safeguard scoreClass head
    A.asArgument.C = (provider.argumentAtPlaces safeguard).C ∧ (∀ key prompt output, A.asArgument.P key (prompt, output) = (provider.argumentAtPlaces safeguard).P key (scoreClass :: head ++ prompt, output)) ∧
    ∀ hash commitment prompt output proof, (A.verify commitment prompt output proof).evaluate hash =
      (setup.verify commitment (scoreClass :: head ++ prompt) output (provider.somePlaces, proof, none, none)).evaluate hash :=
  ⟨rfl, fun _ _ _ => rfl, fun h c _ _ f => (Final.Proof.plain_at provider h (c, c) _ _ _ f []).1.symm⟩
theorem greedy (seed : List Token) (eight : seed.length = 8) (weights : setup.Weights) (tokens) :
    (system provider safeguard scoreClass (seed ++ [0])).nextToken weights tokens = weights.function.map fun function => FlashProve.firstMaximum function.ends.vocabulary (function.logits weights.tensors tokens) :=
  (congrArg (setup.nextToken weights) (List.append_assoc ..)).trans (nextToken_atTemperatureZero setup weights seed tokens eight)
theorem valid_iff (exact : scoreClass % 7 = 0) (weights prompt output) : let valid := setup.ValidOutput weights (scoreClass :: head ++ prompt) output
    (valid → ¬Refused S Can weights (prompt, output)) ∧ (¬Refused S Can weights (prompt, output) → valid) := by
  have := validOutput_atExactClass setup weights scoreClass exact (head ++ prompt) output
  simp only [List.append_assoc] at this
  exact ⟨fun v n => n ⟨v.1, this.1 v⟩, fun n => (not_not.1 n).elim this.2⟩

theorem one_token {system : ArgumentSystem} {weights prompt token} (own : system.nextToken weights prompt = some token) : system.IsModelOutput weights prompt [token] := fun i hi => by
  obtain rfl : i = 0 := by simpa using hi
  simpa using own

/-! ## At every class -/

theorem rejectsEmptyProof (hash commitment prompt output) : (S).accepts hash commitment prompt output noFiles = false :=
  Bool.eq_false_iff.2 fun yes => (Proof.accepted ((evaluate_deterministicTo ..).symm.trans yes)).1 rfl
/-- The simulator is told whether the output is valid at the class. Weaker form: the simulator may read the safeguard and the provider's rule for its tables. -/
theorem zeroKnowledgeToldValidity : ∃ error, Small provider error ∧ ZeroKnowledgeWhere S (fun _ => True)
    (fun weights request => decide (setup.ValidOutput weights (scoreClass :: head ++ request.1) request.2)) error :=
  ⟨_, fun _ _ a => ⟨fun b => (Proof.small provider a b).1, fun b => (Proof.small provider a (le_min_iff.1 b).1).2 (le_min_iff.1 b).2⟩,
    zeroKnowledgeWhere_read (if · then VerifiableInference.AtEveryRequest.Outcome.served else .refused) (by
      simp only [decide_eq_true_eq]; exact (zeroKnowledgeWhere_iff ..).1 ⟨_, Proof.hides provider safeguard _ _⟩)⟩
/-- The places that the proofs open fit the room that the one-time proofs leave, and the honest side keeps a budget. -/
def RoomAndBudget : Prop := let pair := setup.schedules.pair
    2 ^ 13 ≤ provider.batchLimit ∧ provider.batchLimit * Scrolls.opens pair ≤ Scrolls.room provider.plans.model pair.toPrograms (pair.offline false).moves copy ∧
    provider.batchLimit * Scrolls.opens pair ≤ Scrolls.room provider.plans.guard pair.guard (pair.guard.offline false).moves copy ∧ WithinBudget S (ourBudget setup)
/-- **What stands in the place of 6.** The room holds by the definition of the limit. -/
theorem roomAndBudget : RoomAndBudget provider safeguard scoreClass head :=
  have k := le_min_iff.1 (((Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..)).trans (min_le_left ..))
  ⟨(provider_served provider).2.2, k.1, k.2,
    (withinBudget_iff ..).1 (Proof.budget provider safeguard _ _)⟩
/-- The service of final statements 4 and 5: its queries at the start, for a batch and for a bit check. -/
theorem serviceBudget (weights) : (provider.service safeguard weights).AsksAtMost (3 * 2 ^ 48) (3 * (4 * tier setup.schedules.pair)) 0 := Proof.asks provider safeguard weights
theorem ourBudget_lt : ourBudget setup < 2 ^ 55 ∧ (tier setup.schedules.pair = 2 ^ 48 → ourBudget setup < 2 ^ 52) := by
  unfold ourBudget tier; split <;> norm_num

/-! ## At G = 0 -/

section
variable (exact : scoreClass % 7 = 0)
include exact
theorem soundAndBinding_atOurError : SoundAndBinding S soundnessError :=
  (soundAndBinding_iff ..).1 ((behind_sound (Proof.sound provider safeguard) fun w p o v => (not_not.1 ((valid_iff provider safeguard scoreClass head exact w p o).1 v)).2).2 (Proof.binds provider safeguard))
/-- **1.** -/
theorem sound : Sound S finalSoundnessError :=
  let ⟨e, h⟩ := soundAndBinding_atOurError provider safeguard scoreClass head exact; (sound_upTo error_le).1 ⟨e, fun a b c d q => (h a b c d q).1⟩
/-- **2.** -/
theorem soundAndBinding : SoundAndBinding S finalBindingError :=
  (sound_upTo fun q h => (error_le q ((sound_le_binding q).trans_lt h)).trans (sound_le_binding q)).2 (soundAndBinding_atOurError provider safeguard scoreClass head exact)
/-- **5.** -/
theorem refusedHandsOutNoProof : HandsOutNoProof S (Refused S Can) (· = noFiles) :=
  (handsOutNoProof_iff ..).1 fun w r x h _ no made => (PMF.mem_support_pure_iff ..).1
    (Proof.refuses provider safeguard ((valid_iff provider safeguard scoreClass head exact w x.1 x.2).1 · no) r h ▸ (PMF.mem_support_iff ..).2 made)
/-- **3**, at every error from 0 on. -/
theorem completeOnCanServe (error) : CompleteOn S Can error := fun w p o a b => le_trans ((completeOn_iff (inLibrary provider safeguard scoreClass head) Can 0).1 (VerifiableInference.Proof.completeOn_zero fun w p o a b =>
  Proof.yes provider safeguard ((valid_iff provider safeguard scoreClass head exact w p o).2 (· ⟨a, b⟩))) w p o a b) zero_le
omit safeguard in
/-- One simulator for all safeguards and all sets of requests, that of 0.16.0 among them. It may read public files, plans and tables; what these tell of the weights isn't counted. Weaker form: the simulator may read the provider's rule for its tables. -/
theorem oneSimulator : ∃ error, Small provider error ∧ ∃ simulator : Simulator Unit FlashProve.Compiler.ProofFiles,
    ∀ safeguard domain, ZeroKnowledgeOnBy (system provider safeguard scoreClass head) simulator domain error :=
  ⟨_, fun _ _ a => ⟨fun b => (Proof.small provider a b).1, fun b => (Proof.small provider a (le_min_iff.1 b).1).2 (le_min_iff.1 b).2⟩,
    simulatorEquiv _ _ (guessing (oneBit noFiles (scoreClass :: head) provider.simulatorAtPlaces) fun x => if setup.WellFormed (scoreClass :: head ++ x.1) x.2 then .served else .refused),
    fun s _ => (zeroKnowledgeOnBy_iff (inLibrary provider s scoreClass head) ..).1 (untold (Proof.hides provider s _ _) fun w p o _ own =>
      if_congr ⟨(·.1), fun fit => (valid_iff provider s scoreClass head exact w p o).2 (· ⟨fit, own⟩)⟩ rfl rfl)⟩
/-- **4**, at our numbers. Weaker form: the simulator may read the safeguard and the provider's rule for its tables. -/
theorem zeroKnowledgeOnCanServe : ∃ error, Small provider error ∧ ZeroKnowledgeOn S Can error :=
  let ⟨e, a, x, b⟩ := oneSimulator provider scoreClass head exact; ⟨e, a, x, b _ _⟩
/-- Weaker form: the simulator may read the safeguard and the provider's rule for its tables. -/
theorem zeroKnowledgeAtEveryRequest : let outcome weights request := if Refused S Can weights request then Outcome.refused else .served
    ZeroKnowledgeBelowWhere S (fun _ => True) outcome finalVerifierQueries provider.batchLimit (zeroKnowledgeError setup) ∧
    ZeroKnowledgeBelowWhere S (fun _ => True) outcome finalVerifierQueries (repliesAtTheirError provider) finalZeroKnowledgeError := by
  intro outcome
  obtain ⟨e, a, b⟩ := zeroKnowledgeToldValidity provider safeguard scoreClass head
  have k : ZeroKnowledgeWhere S (fun _ => True) outcome e := zeroKnowledgeWhere_read (fun bit => decide (bit = .served)) (by
    convert b using 4 with w x
    have := valid_iff provider safeguard scoreClass head exact w x.1 x.2
    exact ⟨fun y => this.2 fun n => Outcome.noConfusion ((if_pos n).symm.trans y), fun v => if_neg (this.1 v)⟩)
  exact ⟨⟨e, fun q n u => (a q n u).1, k⟩, e, fun q n u => (a q n u).2, k⟩
/-- **All in one**, in the order of 0.16.0's FinalStatementOneBit, over our requests, at our numbers for zero knowledge, and with the last line in the place of 6. Weaker form: the simulator may read the safeguard and the provider's rule for its tables. -/
theorem finalStatementOneBit : Sound S finalSoundnessError ∧ CompleteOn S Can finalCompletenessError ∧
    ZeroKnowledgeBelowWhere S (fun _ => True) (fun weights request => if Refused S Can weights request then Outcome.refused else .served) finalVerifierQueries provider.batchLimit (zeroKnowledgeError setup) ∧
    SoundAndBinding S finalBindingError ∧ HandsOutNoProof S (Refused S Can) (· = noFiles) ∧ RoomAndBudget provider safeguard scoreClass head :=
  ⟨sound _ _ _ _ exact, completeOnCanServe _ _ _ _ exact _, (zeroKnowledgeAtEveryRequest _ _ _ _ exact).1, soundAndBinding _ _ _ _ exact, refusedHandsOutNoProof _ _ _ _ exact, roomAndBudget ..⟩
end

/-! ## Where the text of 0.16.0 fails for this system -/

/-- **The count of 6**, by our cap of 2^15. What a copy has room for is klq's print. -/
theorem notTheirCount : ¬finalReplyCount ≤ provider.batchLimit := not_le.2 ((min_le_right ..).trans_lt (by decide))
/-- With whole slots, no honest side is complete on a wider set. -/
theorem noWiderSet (whole : ¬setup.shared) (sample commit prove domain) {error} (small : error < 1)
    (complete : CompleteOn (toPublished { inLibrary provider safeguard scoreClass head with sampleCommitmentRandomness := sample, commit := commit, prove := prove }) domain error) (weights prompt output)
    (member : domain weights prompt output) (own : (S).IsModelOutput weights prompt output) : Can weights prompt output :=
  by_contra fun no => small.not_ge (one_le_of_rejected ((completeOn_iff ..).2 complete) member own fun _ _ _ _ _ => Bool.eq_false_iff.2 fun yes => no ((Proof.accepted yes).2 whole))
/-- **3 on its set**: at 1,024 rows, 1,023 tokens and the next one leave no room for the safeguard's question. -/
theorem notCompleteOnTheirSet (whole : ¬setup.shared) (nine : head.length = 9) (vocabulary) (weights : setup.Weights) (prompt token) (short : Single.rows setup.schedules setup.layout ≤ 1024) (long : prompt.length = 1023) (own : (S).nextToken weights prompt = some token)
    (words : ∀ word ∈ prompt ++ [token], word < vocabulary) {error} (small : error < 1) : ¬CompleteOn S (TheirCanServe vocabulary S) error := fun complete => by
  have can := noWiderSet provider safeguard scoreClass head whole _ _ _ _ small complete weights prompt [token]
    ⟨words, List.cons_ne_nil _ _, let ⟨_, e, _⟩ := Proof.next weights _; Option.isSome_iff_exists.2 ⟨_, e⟩, (by rintro rfl; cases long), by simp [long]⟩ (one_token own)
  have := can.2.2.2.2.2.2.2
  have q := Final.Proof.question setup
  simp only [Ends.request, Ends.Request.length, if_neg q, List.length_append, List.length_drop, List.length_cons, List.cons_append] at this; omega
/-- **5 on its set** holds at 1,024 rows, if its vocabulary holds ours. -/
theorem theirRefusalsGetNoProof (exact : scoreClass % 7 = 0) (nine : head.length = 9) (short : Single.rows setup.schedules setup.layout ≤ 1024) {vocabulary} (wide : setup.schedules.terms.vocabulary ≤ vocabulary) :
    HandsOutNoProof S (Refused S (TheirCanServe vocabulary S)) (· = noFiles) := fun w r x h f no =>
  refusedHandsOutNoProof provider safeguard scoreClass head exact w r x h f fun ⟨⟨_, _, u, a, _, b, _, v⟩, own⟩ => no ⟨⟨fun t m => (b t (by simpa [Ends.request, nine] using m)).trans_le wide,
    fun e => by simp [Ends.request, Ends.Request.length, e] at a, let ⟨_, e, _⟩ := Proof.next w _; Option.isSome_iff_exists.2 ⟨_, e⟩, fun e => by simp [Ends.request, e, nine] at u,
    by simp only [Ends.request, Ends.Request.length, List.length_append, List.length_drop, List.length_cons, List.cons_append] at v ⊢; split at v <;> omega⟩, own⟩
theorem notCompleteAtAWideVocabulary (whole : ¬setup.shared) (nine : head.length = 9) (short : Single.rows setup.schedules setup.layout ≤ 1024) {vocabulary}
    (wide : setup.schedules.terms.vocabulary ≤ vocabulary) : ¬CompleteOn S (TheirCanServe vocabulary S) finalCompletenessError := by
  obtain ⟨w⟩ := (provider_served provider).2.1
  obtain ⟨t, e, lt⟩ := Proof.next (setup := setup) w (head ++ List.replicate 1023 0)
  have := lt setup.listed.2.2.2
  refine notCompleteOnTheirSet provider safeguard scoreClass head whole nine _ w _ t short List.length_replicate e (fun x m => ?_) (pow_lt_one₀ zero_le (by simp) (by simp))
  obtain m | m := List.mem_append.1 m; exacts [List.eq_of_mem_replicate m ▸ (Nat.zero_lt_of_lt this).trans_le wide, List.mem_singleton.1 m ▸ this.trans_le wide]
section
variable (room : setup.schedules.terms.added + 3 ≤ setup.schedules.terms.upTo (min (Single.rows setup.schedules setup.layout) 1024)) (seed : List Token) (eight : seed.length = 8) (words : ∀ word ∈ seed, word < 2 ^ 32)
include room eight words
/-- At all weights, each token stands in a prompt that is served. -/
theorem someAreServed (isClass : scoreClass < 42) (weights : setup.Weights) (token) (known : token < setup.schedules.terms.vocabulary) :
    ∃ request : Request, token ∈ request.1 ∧ ¬Refused (system provider safeguard scoreClass (seed ++ [0])) (CanServe setup scoreClass (seed ++ [0])) weights request :=
  let ⟨start, fit⟩ := Proof.formed room; let ⟨t, e, lt⟩ := Proof.next weights ((seed ++ [0]) ++ [start, token])
  ⟨([start, token], [t]), by simp, (· ⟨fit _ isClass _ eight words _ known _ (lt setup.listed.2.2.2), one_token e⟩)⟩
/-- **5 on its set** is false if its vocabulary is smaller than ours. -/
theorem oneOfTheirRefusalsGetsAProof (exact : scoreClass % 7 = 0) (isClass : scoreClass < 42) {vocabulary} (narrow : vocabulary < setup.schedules.terms.vocabulary) :
    let greedy := system provider safeguard scoreClass (seed ++ [0]); ¬HandsOutNoProof greedy (Refused greedy (TheirCanServe vocabulary greedy)) (· = noFiles) := fun five => by
  obtain ⟨w⟩ := (provider_served provider).2.1
  obtain ⟨x, m, served⟩ := someAreServed provider safeguard scoreClass room seed eight words isClass w _ narrow
  refine absurd (one_le_of_rejected ((completeOn_iff ..).2 (completeOnCanServe provider safeguard scoreClass _ exact 0)) (not_not.1 served).1 (not_not.1 served).2 fun h c r π made => ?_) (by simp)
  rw [(handsOutNoProof_iff ..).2 five w r x h π (fun y => (y.1.1 _ (List.mem_append_left _ m)).false) made]
  exact (accepts_toPublished ..).symm.trans (rejectsEmptyProof provider safeguard scoreClass _ h c _ _)
end
end KL.Published
