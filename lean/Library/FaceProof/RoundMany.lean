-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundMany.lean: many checks under one commitment, each decision seen, compiled. The prover's queries are priced once each; a check, accepted or
refused, costs at most the errors' total (the parts: FaceProof/FrontQ/CostCheck); the checks' queries count in the collision term. Nothing here names a protocol.
-/
import Face.CompiledManyError
import FaceProof.FrontQ.AdaptiveVerdicts
import FaceProof.AdaptiveEachMove
import FaceProof.AdaptiveVerdicts

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace VerifiableInference.AdaptiveProverEach
variable {P : Type}

/-- The prover as a party that sends a prompt, an output and a proof, and is shown each variant with its decision. -/
def toParty : AdaptiveProverEach P → AdaptiveParty (List Token × List Token × P) (List (List Token × List Token × Bool))
  | .stop => .stop
  | .query x next => .query x fun d => toParty (next d)
  | .sample b next => .sample b fun d => toParty (next d)
  | .send p o π next => .send (p, o, π) fun r => toParty (next (r.map (·.2.2)))

theorem Bound.toParty : ∀ {a : AdaptiveProverEach P} {q n : ℕ}, a.Bound q n → a.toParty.Bound q n
  | .stop, _, _, _ => AdaptiveParty.bound_stop
  | .query _ _, _, _, h => let ⟨q', e, h⟩ := bound_query.1 h; AdaptiveParty.bound_query.2 ⟨q', e, fun d => Bound.toParty (h d)⟩
  | .sample _ _, _, _, h => AdaptiveParty.bound_sample.2 fun d => Bound.toParty (bound_sample.1 h d)
  | .send _ _ _ _, _, _, h => let ⟨n', e, h⟩ := bound_send.1 h; AdaptiveParty.bound_send.2 ⟨n', e, fun _ => Bound.toParty (h _)⟩

/-- Where one program gives the verifier's decisions at all variants, both interactions run alike. -/
theorem run_toParty (A : ArgumentSystem) (variants : List Token → List (List Token)) (c : Commitment) (h : Hash)
    (answer : List Token × List Token × A.Proof → DeterministicOracleAlgorithm (List (List Token × List Token × Bool)))
    (same : ∀ p o π, (answer (p, o, π)).evaluate h = (variants p).map fun v => (v, o, (A.verify c v o π).evaluate h)) :
    ∀ a : AdaptiveProverEach A.Proof,
      (A.interactEach variants c a).run h = ((a.toParty.interact answer).bind fun r => .done (r.flatMap (·.2))).run h
  | .stop => rfl
  | .query x next => run_toParty A variants c h answer same (next (h x))
  | .sample _ next => congrArg (PMF.bind _) (funext fun d => run_toParty A variants c h answer same (next d))
  | .send p o π next => by
    show ((A.verifyEach c ((variants p).map (·, o, π))).bind _).run h = (((answer (p, o, π)).asExperimentStep.bind _).bind _).run h
    rw [FlashProve.Proof.run_verifyEach_bind, ManyProofsKit.run_bind, ManyProofsKit.run_bind, FlashProve.Proof.run_step, same,
      run_toParty A variants c h answer same]
    simp only [ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind, List.map_map, Function.comp_def, List.flatMap_cons]
    refine congrArg _ (funext fun r => congrArg (fun l => PMF.pure (l ++ _)) ?_)
    rw [List.zip_map_right, List.map_map]
    induction variants p with
    | nil => rfl
    | cons v l ih => exact congrArg (_ :: ·) ih

end VerifiableInference.AdaptiveProverEach

namespace VerifiableInference

/-- With no proof nothing is accepted, so an error may be replaced by one that is larger from one proof on. -/
theorem SoundAdaptiveAtEachWith.fromOne {A : ArgumentSystem} {e : Commitment → QueryLog → Option A.Weights} {claim variants} {ε ε' : ℕ → ℕ → ℝ≥0∞}
    (sound : SoundAdaptiveAtEachWith A e claim variants ε) (le : ∀ q n, 1 ≤ n → ε q n ≤ ε' q n) : SoundAdaptiveAtEachWith A e claim variants ε' := by
  intro cq pq n St com hc prover hp
  rcases Nat.eq_zero_or_pos n with rfl | pos
  swap
  · exact (sound cq pq n St com hc prover hp).trans (le _ _ pos)
  have none : ∀ (h : Hash) (c : Commitment) (a : AdaptiveProverEach A.Proof) q xs r ys, a.Bound q 0 →
      HashCore.Game.Reach h (A.interactEach variants c a) xs r ys → r = [] := fun h c a => by
    induction a with
    | stop => exact fun _ _ _ _ _ e => e.1
    | query x next ih => exact fun _ _ _ _ b e => let ⟨_, _, b⟩ := AdaptiveProverEach.bound_query.1 b; ih _ _ _ _ _ (b (h x)) e
    | sample _ next ih => exact fun _ _ _ _ b ⟨i, e⟩ => ih _ _ _ _ _ (AdaptiveProverEach.bound_sample.1 b i) e
    | send _ _ _ _ _ => exact fun _ _ _ _ b _ => let ⟨_, e, _⟩ := AdaptiveProverEach.bound_send.1 b; nomatch e
  refine (HashCore.Sh.Game.prob_zero fun h r ys e => ?_).le.trans bot_le
  obtain ⟨a, xs, -, e⟩ := HashCore.Game.reach_bind e
  obtain ⟨u, ws, e, rfl, rfl⟩ := HashCore.Game.reach_bind (a := A.interactEach variants a.1.1 (prover a.1.2)) e
  rintro ⟨p, o, m, -⟩
  rw [none h _ _ _ _ _ _ (hp _) e] at m
  cases m

/-- The same for verdicts. -/
theorem VerdictsSoundAdaptiveAtEach.fromOne {An W G : Type} {bitCheck : BitCheck An} {variants} {e : Commitment → QueryLog → Option W} {e' : An → QueryLog → Option G}
    {IsRight} {ε ε' : ℕ → ℕ → ℝ≥0∞} (sound : VerdictsSoundAdaptiveAtEach bitCheck variants e e' IsRight ε) (le : ∀ q n, 1 ≤ n → ε q n ≤ ε' q n) :
    VerdictsSoundAdaptiveAtEach bitCheck variants e e' IsRight ε' := by
  intro cq pq n St com hc provider hp
  rcases Nat.eq_zero_or_pos n with rfl | pos
  swap
  · exact (sound cq pq n St com hc provider hp).trans (le _ _ pos)
  refine (HashCore.Sh.Game.prob_zero fun h r ys e => ?_).le.trans bot_le
  obtain ⟨a, xs, -, e⟩ := HashCore.Game.reach_bind e
  obtain ⟨u, ws, e, rfl, rfl⟩ := HashCore.Game.reach_bind (a := (provider a.1.2).interact (bitCheck.answer variants a.1.1)) e
  rintro ⟨p, o, files, evidence, each, readings, variant, m, -⟩
  rw [HashCore.Sh.Game.party_none (hp _) e] at m
  cases m

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
open MeasureTheory

/-- **The game of a committer and a party that sees each answer**: game₂ with the honest program split into the answers to what is sent. -/
theorem gameSeen₂ {C X R State ρ : Type} (one two : C → Commitment) {Y : Bytes → List Dig} (few : ∀ x, (Y x).length ≤ 5)
    {Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞} {B : ℝ≥0∞} (fair : FairMean Φ Ψ) (bound : ∀ g L, sumL (Ψ g) L ≤ B) (T : Set _root_.HashCore.Game.Fn) {cq pq V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty X R} {answer : C → X → DeterministicOracleAlgorithm R}
    {res : C → QueryLog → List (X × R) → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ c s, (party c s).Bound pq n) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c log (sent : List X) H, sent.length ≤ n →
      (∀ d ∈ [one c, two c], Ended Y (cq + pq) h d log (sent.flatMap fun x => asks h (answer c x)) H) → short (fn h) ∉ T →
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
    obtain ⟨sent, rfl, l, -, lg, ac⟩ := party_path (hv c) (hp c st) e2
    have s2 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s2
    refine cover h c log sent _ l (fun d md => ⟨k, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩,
      fun φ top w t z p => ?_⟩) nt m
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
      refine (ac φ top w t p).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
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

/-- **The batch's cost**, accepted or refused, in a good log with a bad moment. -/
theorem batch_costs {h : Hash} {H : Log} (good : Game.Good K.places H) (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) protocol.randomString))
    (bad : ¬ K.family.Clean (short (fn h)) H) (a₀ : protocol.Outcome) (c c' : Commitment) (files : ProofFiles) :
    Check.Costs h H (K.family.weight (short (fn h)) H) (protocol.checkBatch (c, c') files (none, none)) error.total := by
  have quiet : ∀ qs, Silent qs → (qs.map (K.family.weight (short (fn h)) H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  have startM : ∀ st d L, K.family.start (short (fn h)) ((firstInput protocol.model.label st, d) :: L) =
      protocol.model.spot (stringAt (short (fn h)) protocol.randomString) S.modelErrors (K.tied _) ((firstInput protocol.model.label st, d) :: L)
        (firstInput protocol.model.label st) := fun st d L => if_pos (starts_first _ _)
  have startG := fun part (es : protocol.safeguard = some part) st (d : Dig) (L : Log) =>
    K.guard_spot es (stringAt (short (fn h)) protocol.randomString) ((firstInput part.label st, d) :: L) st
  have placesG : ∀ part, protocol.safeguard = some part → ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ K.family.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ K.family.X (firstInput part.label st) := fun part es st => by
    show _ ∈ K.places _ ∧ _ ∈ K.places _
    rw [K.guard_places es (by simp)]; simp
  have pointG : ∀ part, protocol.safeguard = some part → ∀ st,
      digAt (firstInput part.sampleLabel st) part.pointAt ∈ K.family.X (firstInput part.sampleLabel st) := fun part es st => by
    show _ ∈ K.places _
    rw [K.guard_places es (by simp)]; simp
  have sampleM := fun st (d : Dig) (L : Log) =>
    K.model_sampleSpot (stringAt (short (fn h)) protocol.randomString) ((firstInput protocol.model.sampleLabel st, d) :: L) st
  have sampleG := fun part (es : protocol.safeguard = some part) st (d : Dig) (L : Log) =>
    K.guard_sampleSpot es (stringAt (short (fn h)) protocol.randomString) ((firstInput part.sampleLabel st, d) :: L) st
  have total : (S.sampleError + ⨆ o, (S.modelErrors o).sum) + ((S.sampleError + ⨆ o, (S.safeguardErrors o).sum) + ⨆ o, (S.batchErrors o).sum) ≤
      error.total := by
    rw [ENNReal.add_iSup (fun o => (S.modelErrors o).sum), ENNReal.add_iSup (fun o => (S.safeguardErrors o).sum), ENNReal.iSup_add]
    refine iSup_le fun o1 => ?_
    rw [ENNReal.iSup_add, ENNReal.add_iSup]
    refine iSup_le fun o2 => ?_
    rw [ENNReal.add_iSup, ENNReal.add_iSup]
    refine iSup_le fun o3 => ?_
    rw [← add_assoc]
    exact S.total o1 o2 o3
  refine Check.Costs.mono ?_ total
  unfold Protocol.checkBatch
  refine Check.costs_silent quiet silent_string ?_
  rw [K.string_eq]
  refine Check.costs_bind (check_costs K.family good bad (tied := K.tied _) K.model K.sample startM K.model_places sampleM K.model_pointPlace c files.weights files.names
    fun o => le_iSup (fun o => (S.modelErrors o).sum) o) fun model l1 r1 => ?_
  refine Check.costs_bind (B := S.sampleError + ⨆ o, (S.safeguardErrors o).sum) (B' := ⨆ o, (S.batchErrors o).sum) ?_ fun guard l2 r2 => Check.costs_whole ?_
  · cases es : protocol.safeguard with
    | none =>
      intro _
      show (([] : List Bytes).map _).sum ≤ _
      simp
    | some part =>
      exact check_costs K.family good bad (K.safeguard part es) K.sample (startG part es) (placesG part es)
        (sampleG part es) (pointG part es) c' files.safeguardWeights
        files.safeguardNames fun o => le_iSup (fun o => (S.safeguardErrors o).sum) o
  · have k1 := check_linked K.family good of (tied := K.tied _) K.model K.sample (S.ties_model _ fine) startM K.model_places sampleM K.model_pointPlace r1 l1
    have k2 : ∃ (head names : Dig),
        (∃ a : Bytes, a.length = 32 ∧ guard.statement = a ++ head.bytes ++ names.bytes) ∧
        guard.data = (protocol.safeguard.elim ([], []) fun _ => dataAt H head names) ∧ (∀ e ∈ guard.roots, e.2.1.Regular) ∧
        oraclesAt H guard.roots = (protocol.safeguard.toList.map fun part =>
          (part.copy.1, protocol.safeguard.elim [] fun part => part.namedAt H names)) := by
      cases es : protocol.safeguard with
      | none =>
        rw [es] at r2
        rw [Check.does_pure] at r2
        obtain ⟨rfl, -⟩ := r2
        exact ⟨0, 0, ⟨List.replicate 32 0, rfl, (by decide +kernel : List.replicate 96 (0 : UInt8) =
          List.replicate 32 0 ++ Dig.bytes 0 ++ Dig.bytes 0)⟩, rfl, by simp, rfl⟩
      | some part =>
        rw [es] at r2 l2
        obtain ⟨-, head, names, root, y, e1, e2, e3, e4, -, -, -⟩ := check_linked K.family good of
          (K.safeguard part es) K.sample (S.ties_safeguard _ fine part es) (startG part es) (placesG part es) (sampleG part es) (pointG part es) r2 l2
        exact ⟨head, names, ⟨_, length_littleEndian _ _, e1⟩, e3, by simpa [e2] using (K.safeguard part es).2.1,
          by simp [e2, oraclesAt, e4]⟩
    obtain ⟨-, head, names, copy, y, e1, e2, e3, e4, -, -, -⟩ := k1
    obtain ⟨head', names', ⟨a, la, g1⟩, g3, g2, g4⟩ := k2
    refine Reading.costs_read fun options _ lo _ => Reading.costs_read fun root _ ls _ => Reading.costs_read fun free _ lf _ => ?_
    refine Reading.costs_silent quiet (silent_fileHashes _) fun _ => ?_
    refine Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure
    have lh : (protocol.model.fileHashes.evaluate h).length = _ := fileHashes_length protocol.model
    generalize protocol.model.fileHashes.evaluate h = fh at lh
    rw [e1, g1]
    have lc : (digestBytes c).length = 32 := length_littleEndian _ _
    set st := protocol.configuration ++ fh ++ (digestBytes c ++ head.bytes ++ names.bytes) ++ options ++ root ++ free ++
      (a ++ head'.bytes ++ names'.bytes) with hst
    have ld := Dig.length_bytes
    have x0 : ((firstInput protocol.label st).drop (protocol.at + 96)).take 2 = options := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes) ++ (options ++ (root ++ free ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst]]
      exact first_take _ _ _ _ (by simp [Protocol.at, *]; omega) lo
    have x1 : digAt (firstInput protocol.label st) (protocol.at + 32) = head := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c) ++ (head.bytes ++ (names.bytes ++ options ++ root ++ free ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
        Dig.ofBytes_bytes]
    have x2 : digAt (firstInput protocol.label st) (protocol.at + 64) = names := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes) ++ (names.bytes ++ (options ++ root ++ free ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
        Dig.ofBytes_bytes]
    have x3 : digAt (firstInput protocol.label st) (protocol.at + 98) = Dig.ofBytes root := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options) ++ (root ++ (free ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) ls]
    have x4 : digAt (firstInput protocol.label st) (protocol.at + 194) = head' := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ a) ++
        (head'.bytes ++ names'.bytes) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _), Dig.ofBytes_bytes]
    have x5 : digAt (firstInput protocol.label st) (protocol.at + 226) = names' := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ a ++
        head'.bytes) ++ (names'.bytes ++ []) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
        Dig.ofBytes_bytes]
    have eo : oraclesAt H (model.roots ++ guard.roots) = (protocol.model.copy.1, protocol.model.namedAt H names) ::
        protocol.safeguard.toList.map fun part => (part.copy.1, protocol.safeguard.elim [] fun part => part.namedAt H names') := by
      rw [← g4, e2, ← e4]; rfl
    refine (K.family.start_costs good bad a₀ (errors := S.batchErrors options)
      (claim := K.outcomeClaim (stringAt (short (fn h)) protocol.randomString) options model.data guard.data (protocol.model.namedAt H names)
        (protocol.safeguard.elim [] fun part => part.namedAt H names')
        (sealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength options) H (Dig.ofBytes root)))
      (by
        rw [e2]
        exact List.forall_mem_append.2 ⟨by simpa using K.model.2.1, g2⟩) (K.batch _ _ _ _) fun d L s => ?_).mono
      (le_iSup (fun o => (S.batchErrors o).sum) options)
    show K.spot _ _ (firstInput _ _) = _
    rw [spot, if_neg (K.batch_not_model st), if_pos (starts_first _ _), K.batchSpot_stable good s, batchSpot,
      x0, x1, x2, x3, x4, x5, eo, ← e3, ← g3]
    rfl

/-- The game of a regular protocol with a party that sees each answer: if each answer costs at most the total and the event needs a bad toss. -/
theorem gameSeen {C X R State ρ : Type} (one two : C → Commitment) {cq pq V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty X R} {answer : C → X → DeterministicOracleAlgorithm R}
    {res : C → QueryLog → List (X × R) → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ c s, (party c s).Bound pq n) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c log (sent : List X) H, Game.Good K.places H → Of (fn h) H → (∀ x ∈ sent, Logged h H (asks h (answer c x))) →
      S.Good (stringAt (short (fn h)) protocol.randomString) →
      (∀ found, protocol.model.Under H (one c) extract found → protocol.model.extractor extract (one c) log = found) →
      (∀ part ∈ protocol.safeguard, ∀ found, part.Under H (two c) extract' found → part.extractor extract' (two c) log = found) →
      res c log (sent.map fun x => (x, (answer c x).evaluate h)) ∈ E →
        (∀ x ∈ sent, ((asks h (answer c x)).map (K.family.weight (short (fn h)) H)).sum ≤ error.total) ∧
        ¬ ∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)) E
      ≤ error.compiledForMany V (cq + pq) n := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := K.family.fair (((cq + pq : ℕ) : ℝ≥0∞) * error.round + n * error.total)
  refine (gameSeen₂ one two K.few fair bound {g | ¬ S.Good (stringAt g protocol.randomString)} hc hp hv
    fun h c log sent H few both fine z => ?_).trans ?_
  · have ended := both _ List.mem_cons_self
    obtain ⟨cost, shown⟩ := cover h c log sent H ended.good ended.of (fun x mx y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)) (not_not.1 fine)
      (fun _ ⟨y, my, uy, e⟩ => (ended.extractor _ extract K.model.1 my (K.seven y uy)).trans e)
      (fun part m _ ⟨y, my, uy, e⟩ => ((both (two c) (by simp)).extractor _ extract' (K.safeguard part m).1 my
        (K.seven' m y uy)).trans e) z
    have spent := (ended.account _ _ _ (K.family.price_le _) (fun _ => K.family.price_silent _)
      fun _ => K.family.price_le_weight _).trans (add_le_add le_rfl (sum_flatMap_asks few cost))
    by_contra n
    exact shown fun τ s b => n (bad _ _ τ spent s b)
  · have s := (lintegral_string K.pieces fun s => ¬ S.Good s).le.trans S.string
    refine (add_le_add (le_trans (le_of_eq (by congr!)) s) le_rfl).trans (le_of_eq ?_)
    rw [Errors.compiledForMany]; ring

end Protocol.RoundByRound.Regular

theorem checkEach_asks (h : Hash) (c : Commitment) (ps : List (List Token)) (o : List Token) (files : ProofFiles) :
    asks h (protocol.checkEach false c ps o files) = asks h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)).run ++
      match Check.at h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)) with
      | none => []
      | some batch => ps.flatMap fun p => asks h (protocol.clientRest false p o files batch).run := by
  unfold Protocol.checkEach Check.at
  rw [asks_bind]
  congr 1
  rcases DeterministicOracleAlgorithm.evaluate h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)).run with _ | batch
  · rfl
  · simp only [asks_mapM, asks_bind, asks_pure, List.append_nil]

open FlashProve.Proof in
/-- **The compiler keeps soundness for many proofs** against a prover that sees each decision at every variant. -/
theorem Proof.compile_soundAdaptive {claim : Weights → List Token → List Token → Prop} {nextToken sample prove} {queries n : ℕ}
    {S : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (K : S.Regular)
    (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAdaptiveAtEachWith (compile protocol nextToken sample prove) (protocol.model.extractor extract) claim variants
      (error.compiledForMany (queries + n * 35)) := by
  intro cq pq N State committer hc prover hp
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_)) (K.gameSeen id id (party := fun _ s => (prover s).toParty)
    (answer := fun c v => protocol.checkEach false c (variants v.1) v.2.1 (protocol.files v.2.2))
    (res := fun c log r => (protocol.model.extractor extract c log, r.flatMap (·.2)))
    (E := {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧
      ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output})
    hc (fun _ s => (hp s).toParty) (fun c v => checkEach_bound small (fewVariants _) (few c v.1 v.2.1 v.2.2))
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
      obtain ⟨-, sound⟩ := K.batch_sound good of fine (Check.does_of_at e1) l.1
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed good (Check.does_of_at e2)
        fun y m => l.2 y (List.mem_flatMap.2 ⟨w, wm, m⟩)
      obtain ⟨w', found, options, under, -, m, all⟩ := sound nb
      exact no ⟨w', first _ under, all _ lt _ (m ▸ sealed (words_sealed K holds)) _ rfl (full rfl ▸ holds)⟩
    refine ⟨fun x mx => ?_, shown⟩
    have l := logged x mx
    rw [checkEach_asks] at l ⊢
    rw [List.map_append, List.sum_append]
    refine (add_le_add (K.batch_costs good of fine shown b.2 c _ _ (logged_append.1 l).1) (le_of_eq (K.family.weight_silent _ H ?_))).trans (add_zero _).le
    cases Check.at h (protocol.checkBatch (c, (protocol.files x.2.2).safeguardCommitment) (protocol.files x.2.2) (none, none)) with
    | none => exact silent_nil
    | some batch => exact fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent protocol false p _ _ batch h y hy

end FlashProve.Compiler
