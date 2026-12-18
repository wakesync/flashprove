-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/BareCompiled/FreeGame.lean: the compiler's games for many checks with two budgets, at the protocol WITH its work and the errors of the protocol without: only steps of a transcript pay the price of a state.
RoundCallsKit and RoundCallsGame again, proofs copied, at the family of the marked protocol, whose price is zero at every other input. Nothing here names a protocol.
-/
import Face.BareCompiledError
import FaceProof.BareCompiled.FreeBatch
import FaceProof.RoundCallsGame

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
open MeasureTheory VerifiableInference.AdaptiveParty

theorem movesState_bytes (y : Bytes) : MovesState (bitsOfBytes y) ↔ use y = 2 := by
  rw [MovesState, endsInUse_bytes (by decide), List.mem_singleton]

theorem sumL_cons_steps {h : Hash} {φ : Log → ℝ≥0∞} {top : ℝ≥0∞} (t : ∀ τ, φ τ ≤ top) (z : ∀ τ, use (site τ) ≠ 2 → φ τ = 0)
    (x : BitString) (xs : Qs) {m n : ℕ} (le : m ≤ n) (c : MovesState x → m < n) :
    sumL φ (logOf h (x :: xs)) + m * top ≤ sumL φ (logOf h xs) + n * top := by
  have low : (m : ℝ≥0∞) * top ≤ n * top := mul_le_mul_left (Nat.cast_le.2 le) _
  rw [logOf_cons]
  split
  · next new =>
    rw [sumL]
    by_cases u : use (bytesOfBits x) ≠ 2
    · rw [z _ (by simpa [site] using u), zero_add]
      exact add_le_add le_rfl low
    · have lt := c (new.1 ▸ (movesState_bytes _).2 (not_not.1 u))
      have : ((m + 1 : ℕ) : ℝ≥0∞) * top ≤ n * top := mul_le_mul_left (Nat.cast_le.2 lt) _
      rw [Nat.cast_succ, add_mul, one_mul] at this
      calc _ ≤ top + sumL φ (logOf h xs) + m * top := add_le_add (add_le_add (t _) le_rfl) le_rfl
        _ = sumL φ (logOf h xs) + (m * top + top) := by ring
        _ ≤ _ := add_le_add le_rfl this
  · exact add_le_add le_rfl low

theorem sumL_reach_steps {α : Type} {h : Hash} {φ : Log → ℝ≥0∞} {top : ℝ≥0∞} (t : ∀ τ, φ τ ≤ top) (z : ∀ τ, use (site τ) ≠ 2 → φ τ = 0) :
    ∀ {a : Alg α} {n : ℕ} {xs : Qs} {r : α} {ys : Qs}, a.CountBound MovesState n → Reach h a xs r ys → sumL φ (logOf h ys) ≤ sumL φ (logOf h xs) + n * top
  | .done _, _, _, _, _, _, e => by rw [e.2]; exact le_self_add
  | .query x _, _, xs, _, _, ⟨_, le, c, q⟩, e => (sumL_reach_steps t z (q (h x)) e).trans (sumL_cons_steps t z x xs le c)
  | .sample _ _, _, _, _, _, q, ⟨i, e⟩ => sumL_reach_steps t z (q i) e

theorem party_path_steps {X R : Type} {h : Hash} {answer : X → DeterministicOracleAlgorithm R} :
    ∀ {a : AdaptiveParty X R} {q k n : ℕ} {xs : Qs} {r : List (X × R)} {ys : Qs}, a.Bound q n → a.CountBound MovesState k → Reach h (a.interact answer) xs r ys →
      ∃ sent : List X, r = sent.map (fun x => (x, (answer x).evaluate h)) ∧ sent.length ≤ n ∧
        Logged h (logOf h ys) (sent.flatMap fun x => asks h (answer x)) ∧
        ∀ (φ : Log → ℝ≥0∞) (top : ℝ≥0∞) (w : Bytes → ℝ≥0∞), (∀ τ, φ τ ≤ top) → (∀ τ, use (site τ) ≠ 2 → φ τ = 0) → (∀ τ, τ <:+ logOf h ys → φ τ ≤ w (site τ)) →
          sumL φ (logOf h ys) ≤ sumL φ (logOf h xs) + k * top + ((sent.flatMap fun x => asks h (answer x)).map w).sum
  | .stop, q, k, n, xs, r, ys, _, _, e => by
    refine ⟨[], e.1, Nat.zero_le _, logged_nil, fun φ top w _ _ _ => ?_⟩
    rw [e.2]
    exact le_trans le_self_add le_self_add
  | .query x next, q, k, n, xs, r, ys, b, ⟨m, le, c, b'⟩, e => by
    obtain ⟨q, rfl, b⟩ := bound_query.1 b
    obtain ⟨sent, e1, l, lg, ac⟩ := party_path_steps (b (h x)) (b' (h x)) e
    exact ⟨sent, e1, l, lg, fun φ top w t z p => (ac φ top w t z p).trans (add_le_add (sumL_cons_steps t z x xs le c) le_rfl)⟩
  | .sample _ next, q, k, n, xs, r, ys, b, b', ⟨i, e⟩ => party_path_steps (bound_sample.1 b i) (b' i) e
  | .send x next, q, k, n, xs, r, ys, b, b', e => by
    obtain ⟨n, rfl, b⟩ := bound_send.1 b
    obtain ⟨d, zs, e1, e⟩ := reach_bind (a := (answer x).asExperimentStep) e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (next d).interact answer) e
    obtain ⟨rfl, lg1, ac1⟩ := reach_asks _ _ e1
    obtain ⟨sent, e3, l, lg, ac⟩ := party_path_steps (b _) (b' _) e2
    have s := suffix_logOf (h := h) (reach_suffix e2)
    refine ⟨x :: sent, by rw [e3, List.map_cons], Nat.succ_le_succ l, ?_, fun φ top w t z p => ?_⟩
    · rw [List.flatMap_cons, logged_append]
      exact ⟨fun y hy => s.subset (lg1 y hy), lg⟩
    · rw [List.flatMap_cons, List.map_append, List.sum_append]
      refine (ac φ top w t z p).trans ?_
      refine (add_le_add (add_le_add (ac1 φ w fun τ q => p τ (q.trans s)) le_rfl) le_rfl).trans (le_of_eq ?_)
      ring

theorem gameSeenSteps₂ {C X R State ρ : Type} (one two : C → Commitment) {Y : Bytes → List Dig} (few : ∀ x, (Y x).length ≤ 5)
    {Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞} {B : ℝ≥0∞} (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) (T : Set _root_.HashCore.Game.Fn) {cq cr pq pr V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty X R} {answer : C → X → DeterministicOracleAlgorithm R}
    {res : C → QueryLog → List (X × R) → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hc' : committer.CountBound MovesState cr) (hp : ∀ c s, (party c s).Bound pq n) (hp' : ∀ c s, (party c s).CountBound MovesState pr) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c log (sent : List X) H, sent.length ≤ n →
      (∀ d ∈ [one c, two c], Ended Y (cq + pq) h d log (sent.flatMap fun x => asks h (answer c x)) H) →
      (∀ (φ : Log → ℝ≥0∞) (top : ℝ≥0∞) (w : Bytes → ℝ≥0∞), (∀ τ, φ τ ≤ top) → (∀ τ, use (site τ) ≠ 2 → φ τ = 0) → (∀ τ, τ <:+ H → φ τ ≤ w (site τ)) →
        sumL φ H ≤ (cr + pr : ℕ) * top + ((sent.flatMap fun x => asks h (answer c x)).map w).sum) → short (fn h) ∉ T →
      res c log (sent.map fun x => (x, (answer c x).evaluate h)) ∈ E → 1 ≤ sumL (Φ (short (fn h))) H) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)) E
      ≤ ∫⁻ h, (if short (fn h) ∈ T then 1 else 0) ∂μ + (collisionError (cq + pq + n * V) + B) := by
  let a' : Alg ρ := committer.withQueryLog.bind fun a =>
    .query (bitsOfBytes ((digOfDigest (one a.1.1)).bytes ++ (digOfDigest (two a.1.1)).bytes)) fun _ =>
      ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' E) ?_
  · refine congrArg (eventProbability · E) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c st log xs u,
      Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h ((party c st).interact (answer c)) (bitsOfBytes ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) :: xs) u ys ∧
      r = res c log u := fun h r ys e => by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (party c st).interact (answer c)) e
    obtain ⟨e1, e0⟩ := reach_log e1
    exact ⟨c, st, log, xs, u, e1, by rw [← preimage_eq, e0]; simp, e2, rfl⟩
  rw [← collision_eq]
  refine fair_prob_le few fair bound T (fun h r ys e => ?_) fun h r ys e m nt k => ?_
  · obtain ⟨c, st, log, xs, u, e1, -, e2, -⟩ := cut h r ys e
    obtain ⟨-, -, -, len, -⟩ := party_path (hv c) (hp c st) e2
    have := (e1.bound hc).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, st, log, xs, u, e1, e0, e2, rfl⟩ := cut h r ys e
    obtain ⟨sent, rfl, l, lg, ac⟩ := party_path_steps (hp c st) (hp' c st) e2
    obtain ⟨sent', e', -, -, -, ac'⟩ := party_path (hv c) (hp c st) e2
    obtain rfl : sent = sent' := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) e'
    have s2 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s2
    refine cover h c log sent _ l (fun d md => ⟨k, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩,
      fun φ top w t z p => ?_⟩) (fun φ top w t z p => ?_) nt m
    · have pl : digOfDigest d ∈ places Y ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) := by
        rcases List.mem_pair.1 md with rfl | rfl
        exacts [(both_places _ _).1, (both_places _ _).2.1]
      have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
      have k' := k.mono s2
      unfold push at q' k'
      split at q'
      · exact q'
      · next n =>
        rw [if_neg n] at k'
        refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
        rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
    · rw [Nat.cast_add, add_mul]
      refine (ac' φ top w t p).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
      rw [logOf_bytes, push]
      split
      · exact first
      · rw [sumL, z _ (by
          simp only [site, List.headD_cons]
          rw [use_even (by simp [Dig.length_bytes])]; omega), zero_add]; exact first
    · rw [Nat.cast_add, add_mul]
      refine (ac φ top w t z p).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      have first : sumL φ (logOf h xs) ≤ cr * top := by simpa [logOf, mkLog, sumL] using sumL_reach_steps t z hc' e1
      rw [logOf_bytes, push]
      split
      · exact first
      · rw [sumL, z _ (by
          simp only [site, List.headD_cons]
          rw [use_even (by simp [Dig.length_bytes])]; omega), zero_add]; exact first

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors}

namespace Protocol.RoundByRound.Regular
variable {goal : protocol.Goal} {S : protocol.RoundByRound extract extract' goal error} (K : S.Regular)

theorem gameSeenSteps (free : K.family.Workless) {C X R State ρ : Type} (one two : C → Commitment) {cq cr pq pr V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty X R} {answer : C → X → DeterministicOracleAlgorithm R}
    {res : C → QueryLog → List (X × R) → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hc' : committer.CountBound MovesState cr) (hp : ∀ c s, (party c s).Bound pq n) (hp' : ∀ c s, (party c s).CountBound MovesState pr) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c log (sent : List X) H, Game.Good K.places H → Of (fn h) H → (∀ x ∈ sent, Logged h H (asks h (answer c x))) →
      S.Good (stringAt (short (fn h)) protocol.randomString) →
      (∀ found, protocol.model.Under H (one c) extract found → protocol.model.extractor extract (one c) log = found) →
      (∀ part ∈ protocol.safeguard, ∀ found, part.Under H (two c) extract' found → part.extractor extract' (two c) log = found) →
      res c log (sent.map fun x => (x, (answer c x).evaluate h)) ∈ E →
        (∀ x ∈ sent, ((asks h (answer c x)).map (K.family.weight (short (fn h)) H)).sum ≤ error.total) ∧
        ¬ ∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)) E
      ≤ error.compiledCounting V (cr + pr) (cq + pq) n := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := K.family.fair (((cr + pr : ℕ) : ℝ≥0∞) * error.round + n * error.total)
  refine (gameSeenSteps₂ one two K.few fair bound {g | ¬ S.Good (stringAt g protocol.randomString)} hc hc' hp hp' hv
    fun h c log sent H few both account fine z => ?_).trans ?_
  · have ended := both _ List.mem_cons_self
    obtain ⟨cost, shown⟩ := cover h c log sent H ended.good ended.of (fun x mx y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)) (not_not.1 fine)
      (fun _ ⟨y, my, uy, e⟩ => (ended.extractor _ extract K.model.1 my (K.seven y uy)).trans e)
      (fun part m _ ⟨y, my, uy, e⟩ => ((both (two c) (by simp)).extractor _ extract' (K.safeguard part m).1 my
        (K.seven' m y uy)).trans e) z
    have spent := (account _ _ _ (K.family.price_le _) (fun _ => free.price _)
      fun _ => K.family.price_le_weight _).trans (add_le_add le_rfl (sum_flatMap_asks few cost))
    by_contra n
    exact shown fun τ s b => n (bad _ _ τ spent s b)
  · have s := (lintegral_string K.pieces fun s => ¬ S.Good s).le.trans S.string
    refine (add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl).trans (le_of_eq ?_)
    rw [Errors.compiledCounting]; ring

end Protocol.RoundByRound.Regular

open FlashProve.Proof in
theorem Proof.compile_soundFreeTests {claim : Weights → List Token → List Token → Prop} {nextToken sample prove} {queries n : ℕ}
    {S : protocol.withoutWork.RoundByRound extract extract' (protocol.withoutWork.replyGoal claim) error} (K₀ : S.Regular)
    (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAdaptiveCounting (compile protocol nextToken sample prove) (protocol.model.extractor extract) claim variants MovesState
      (error.compiledCounting (queries + n * 35)) := by
  have K := Protocol.RoundByRound.Regular.marked (p := protocol) K₀
  have free := K.workless protocol.works
  have costs := fun {h H} good of fine bad a₀ c c' files => works_checkBatch protocol (c, c') files ▸ K.batch_freeCosts (h := h) (H := H) (W := protocol.works) free tests_asked good of fine bad a₀ c c' files
  intro cq cr pq pr N State committer hc hc' prover hp hp'
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_)) (K.gameSeenSteps free id id (party := fun _ s => (prover s).toParty)
    (answer := fun c v => protocol.checkEach false c (variants v.1) v.2.1 (protocol.files v.2.2))
    (res := fun c log r => (protocol.model.extractor extract c log, r.flatMap (·.2)))
    (E := {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧
      ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output})
    hc hc' (fun _ s => (hp s).toParty) (fun _ s => (hp' s).toParty) (fun c v => checkEach_bound small (fewVariants _) (few c v.1 v.2.1 v.2.2))
    fun h c log sent H good of logged fine first _ ⟨p, o, mem, no⟩ => ?_)
  · show eventProbability ((committer.withQueryLog.bind fun x => ((compile protocol nextToken sample prove).interactEach variants x.1.1 (prover x.1.2)).bind
      fun r => .done (protocol.model.extractor extract x.1.1 x.2, r)).run h) _ = _
    congr 1
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [ManyProofsKit.run_bind, AdaptiveProverEach.run_toParty (compile protocol nextToken sample prove) variants x.1.1 h
      (fun v => protocol.checkEach false x.1.1 (variants v.1) v.2.1 (protocol.files v.2.2)) (fun p o π => checkEach_evaluate h x.1.1 (variants p) o π)]
    simp only [ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind]
  · obtain ⟨e, me, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 me
    simp only [checkEach_evaluate, List.mem_map, Prod.mk.injEq] at mem
    obtain ⟨w, wm, rfl, rfl, yes⟩ := mem
    rw [verify_evaluate] at yes
    obtain ⟨⟨⟩, yes⟩ := Option.isSome_iff_exists.1 yes
    obtain ⟨b, e1, e2⟩ := Option.bind_eq_some_iff.1 yes
    have l := logged v mv
    rw [checkEach_asks, e1, logged_append] at l
    have shown : ¬ K.family.Clean (short (fn h)) H := fun nb => by
      obtain ⟨-, sound⟩ := K.batch_free (W := protocol.works) free tests_asked good of fine (by rw [works_checkBatch]; exact Check.does_of_at e1) l.1
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed good (Check.does_of_at e2)
        fun y m => l.2 y (List.mem_flatMap.2 ⟨w, wm, m⟩)
      obtain ⟨w', found, options, under, -, m, all⟩ := sound nb
      exact no ⟨w', first _ under, all _ lt _ (m ▸ sealed (words_sealed K holds)) _ rfl (full rfl ▸ holds)⟩
    refine ⟨fun x mx => ?_, shown⟩
    have l := logged x mx
    rw [checkEach_asks] at l ⊢
    rw [List.map_append, List.sum_append]
    refine (add_le_add (costs good of fine shown b.2 c _ _ (logged_append.1 l).1) (le_of_eq (K.family.weight_silent _ H ?_))).trans (add_zero _).le
    cases Check.at h (protocol.checkBatch (c, (protocol.files x.2.2).safeguardCommitment) (protocol.files x.2.2) (none, none)) with
    | none => exact silent_nil
    | some batch => exact fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent protocol false p _ _ batch h y hy

open FlashProve.Proof in
theorem Proof.bitCheck_soundFreeTests {textOnly IsRight} {queries n : ℕ}
    {S : protocol.withoutWork.RoundByRound extract extract' (protocol.withoutWork.verdictGoal textOnly IsRight) error} (K₀ : S.Regular)
    (few : ∀ commitments shared, ((compileBitCheck protocol textOnly).read commitments shared []).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    {part} (m : part ∈ protocol.safeguard) :
    VerdictsSoundAdaptiveCounting (compileBitCheck protocol textOnly) variants (protocol.model.extractor extract) (part.extractor extract') IsRight MovesState
      (error.compiledCounting (queries + n * 35 + protocol.slots * 34)) := by
  have K := Protocol.RoundByRound.Regular.marked (p := protocol) K₀
  have free := K.workless protocol.works
  have costs := fun {h H} good of fine bad a₀ c c' files => works_checkBatch protocol (c, c') files ▸ K.batch_freeCosts (h := h) (H := H) (W := protocol.works) free tests_asked good of fine bad a₀ c c' files
  have m₀ : part.marked ∈ protocol.marked.safeguard := congrArg (Option.map Committed.marked) m
  intro cq cr pq pr N State committer hc hc' provider hp hp'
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
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (K.gameSeenSteps free Prod.fst Prod.snd (n := N) (party := fun c s => (provider s).map id (told c)) (answer := once)
    (res := fun c log r => ∃ e ∈ r, ∃ q u, (q, true) ∈ e.2.1 ∧ (protocol.together e.2.2).bind (·.lookup (slot e.1.2.2.1)) = some u ∧
      ¬ ∃ w ∈ protocol.model.extractor extract c.1 log, ∃ g ∈ part.extractor extract' c.2 log, IsRight w g q e.1.2.1 u)
    (E := {p | p}) hc hc' (fun c s => (hp s).map _ _) (fun c s => (hp' s).map _ _) (fun c v => eachThenAll_bound_of_read small (fewVariants _) (few c _) _)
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
      obtain ⟨-, sound⟩ := K.batch_free (W := protocol.works) free tests_asked good of fine (by rw [works_checkBatch]; exact Check.does_of_at eb) l₀.1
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
    rw [eachThenAll_asks] at l ⊢
    rw [List.map_append, List.sum_append]
    refine (add_le_add (costs good of fine shown outcome c.1 _ _ (logged_append.1 l).1) (le_of_eq (K.family.weight_silent _ H ?_))).trans (add_zero _).le
    cases Check.at h (protocol.checkBatch (c.1, ((protocol.files v.2.2.1).under c.2).safeguardCommitment) ((protocol.files v.2.2.1).under c.2) (none, none)) with
    | none => exact silent_nil
    | some batch =>
      refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent protocol textOnly p _ _ batch h y hy, ?_⟩
      split
      · exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent _ batch file h y hy
      · exact silent_nil

end FlashProve.Compiler
