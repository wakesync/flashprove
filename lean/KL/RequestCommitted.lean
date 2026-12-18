-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestCommitted.lean: requests that are given by their slot in a batch. The slot binds texts and bits, and checks without texts give the provider nothing. -/
import KL.FinalRequestKits
noncomputable section
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference OnRequest Counted HashCore HashCore.Game
open scoped Classical ENNReal
variable {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (allows : Mode → List Token → Bool)
/-- The proof with another request's file. -/
def withFile (proof : Y.Proof) (file : Compiler.Bytes) : Y.Proof := (proof.1, proof.2.1, { proof.2.2.1 with client := file }, proof.2.2.2)
/-- Each proof is of a request in full, or of bits at a slot, where the verifier reads no texts. Only the first kind has a key. -/
def verifierOfBoth : Verifier where
  Key := Option Mode
  Proof := (Y.Proof × Compiler.Bytes) × Option ℕ
  key proof := if proof.2.isSome then none else some proof.1.1.1.1
  verify told request proof := do pure (← (proof.2.elim (Y.verifyRequest allows told request proof.1.1 proof.1.2) fun slot => Y.verifyCommitted told slot request.bits proof.1.1 proof.1.2).run).isSome
/-- Two checks apart on one batch file: bits at a slot without texts, and a request's own check with a file that names this slot. -/
def pairedVerifier : Verifier where
  Key := Mode
  Proof := (Y.Proof × Compiler.Bytes) × Compiler.Bytes
  key proof := proof.1.1.1.1
  verify told request | ((proof, opening), file) => do
    let bits ← (Y.verifyCommitted told (Y.slot (Y.withFile proof file)) request.bits proof opening).run
    let texts ← (Y.check false told.1 request.prompt request.reply (Y.withFile proof file)).run
    pure (decide (bits.isSome ∧ texts.isSome ∧ allows proof.1.1 request.prompt ∧ proof.2.2.1.safeguardCommitment = told.2))
def pairedFollows : OnRequest.Follows (Y.pairedVerifier allows) (Y.bitCheckSome false) := let F := Y.follows allows
  ⟨fun π => F.files (Y.withFile π.1.1 π.2, π.1.2), F.allows, F.want, fun h c r π => .trans (by
    have e : Y.verifyCommitted c (Y.slot (Y.withFile π.1.1 π.2)) r.bits (Y.withFile π.1.1 π.2) π.1.2 = Y.verifyCommitted c (Y.slot (Y.withFile π.1.1 π.2)) r.bits π.1.1 π.1.2 :=
      congrArg (· >>= _) ((Y.batch_shared ..).symm.trans (Y.batch_shared c π.1.1))
    rw [verifier_iff, verify_iff, e]; simp only [pairedVerifier, evaluate_bind, evaluate_pure, decide_eq_true_iff, Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨_, a⟩, ⟨_, b⟩, k⟩ => ⟨k, b, a⟩, fun ⟨k, b, a⟩ => ⟨⟨_, a⟩, ⟨_, b⟩, k⟩⟩) (F.same h c r (Y.withFile π.1.1 π.2, π.1.2))⟩
theorem few_slotRead {W S V} (P : Protocol W S V) (b file) : Few (P.slotRead b file) (2 + Nat.clog 2 P.slots) Any := by
  refine few_whole ?_
  iterate 4 refine Counted.step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
  iterate 2 refine Counted.step (liftR (few_hash _)) (fun _ _ => ?_) (by omega)
  refine Counted.step (few_paths _ _ _) (fun _ _ => ?_) (by rw [List.length_singleton]; omega)
  split; exacts [done trivial, failR]
variable {Y allows}
set_option maxHeartbeats 400000 in
theorem agree {n} (copy : ∀ c π, ∃ B : Check (Compiler.Bytes × (modes.at π.1).Outcome), Few B n Any ∧ ∀ h, Check.at h B = Check.at h (Y.batch c π)) (small : ∀ m, (modes.at m).slots ≤ 2 ^ 32)
    (form : ∀ m, (modes.at m).prompts = ⟨List.tail, fun _ => [], List.tail⟩) (words : ∀ m o s x y p r, (modes.at m).holds false o s x y p r → ∀ w ∈ p.tail.length :: r.length :: p.tail ++ r, w < 2 ^ 32)
    (q) (A : RandomizedOracleAlgorithm ((Commitment × Commitment) × (Request × Y.Proof × Compiler.Bytes) × Request × Compiler.Bytes × Compiler.Bytes)) (few : A.QueryBound q) :
    Prob (do
        let (told, (request, proof, opening), other, file, opening') ← A
        let first ← (((Y.verifier allows).underRule endRule).verify told request (proof, opening)).asExperimentStep
        let second ← (((Y.verifier allows).underRule endRule).verify told other (Y.withFile proof file, opening')).asExperimentStep
        pure ((first ∧ second ∧ Y.slot proof = Y.slot (Y.withFile proof file)) ∧ ¬(request.prompt.tail = other.prompt.tail ∧ request.reply = other.reply ∧ request.bits = other.bits))) {won | won} ≤ collisionError (q + (n + 138)) + 1 / 2 ^ 250 := by
  choose B brief same using copy
  let T (x : (Commitment × Commitment) × (Request × Y.Proof × Compiler.Bytes) × Request × Compiler.Bytes × Compiler.Bytes) : Check ((ℕ × ℕ) × ℕ × ℕ) := let π := x.2.1.2.1; let P := modes.at π.1; do
    let b ← B x.1 π
    P.clientRest false x.2.1.1.prompt x.2.1.1.reply π.2.2.1 b
    P.clientRest false x.2.2.1.prompt x.2.2.1.reply { π.2.2.1 with client := x.2.2.2.1 } b
    let u ← P.slotRead b x.2.1.2.2
    let v ← P.slotRead b x.2.2.2.2
    pure (u, v)
  have k := game (X := fun _ => []) (fun _ => by simp) (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩) (fun _ L => by induction L <;> simp_all [sumL]) ∅
    (cq := 0) (committer := .done (default, ())) (second := fun _ => A) (third := fun _ x => (T x).run) (V := n + 138) (res := fun _ _ x r => (x, r))
    (E := {z | (z.2 = some ((Y.slot z.1.2.1.2.1, z.1.2.1.1.bits), Y.slot z.1.2.1.2.1, z.1.2.2.1.bits) ∧ Y.slot z.1.2.1.2.1 = Y.slot (Y.withFile z.1.2.1.2.1 z.1.2.2.2.1)) ∧
      ¬(z.1.2.1.1.prompt.tail = z.1.2.2.1.prompt.tail ∧ z.1.2.1.1.reply = z.1.2.2.1.reply ∧ z.1.2.1.1.bits = z.1.2.2.1.bits)}) trivial (fun _ => few) (fun _ x => ?_) fun h c log x H ended _ z => (z.2 ?_).elim
  · refine le_trans (endRule_rare.prob (a₀ := A.bind fun x => ((Y.verifier allows).verify x.1 x.2.1.1 x.2.1.2).asExperimentStep.bind fun a => ((Y.verifier allows).verify x.1 x.2.2.1 (Y.withFile x.2.1.2.1 x.2.2.2.1, x.2.2.2.2)).asExperimentStep.bind fun b =>
      .done ((a ∧ b ∧ Y.slot x.2.1.2.1 = Y.slot (Y.withFile x.2.1.2.1 x.2.2.2.1)) ∧ ¬(x.2.1.1.prompt.tail = x.2.2.1.prompt.tail ∧ x.2.1.1.reply = x.2.2.1.reply ∧ x.2.1.1.bits = x.2.2.1.bits))) (fun h z => ?_) _) (add_le_add (le_trans (MeasureTheory.lintegral_mono fun h => ?_) (k.trans (by simp))) le_rfl)
    · simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, Verifier.underRule, evaluate_underRule, z]
    simp only [RandomizedOracleAlgorithm.withQueryLog, RandomizedOracleAlgorithm.bind, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
    refine ManyProofsKit.ep_bind_le fun x => ManyProofsKit.ep_pure_le fun ⟨⟨a, b, c⟩, d⟩ => ⟨⟨?_, c⟩, d⟩
    replace a := (verifier_iff ..).1 a; replace b := (verifier_iff ..).1 b
    have e : Y.batch x.1 (Y.withFile x.2.1.2.1 x.2.2.2.1) = Y.batch x.1 x.2.1.2.1 := (Y.batch_shared ..).symm.trans (Y.batch_shared x.1 x.2.1.2.1)
    simp only [verifyRequest, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, e] at a b
    obtain ⟨_, -, r, u, _, v, _, w, rfl, -⟩ := a; obtain ⟨_, -, _, u', _, v', _, w', rfl, -⟩ := b; cases u.symm.trans u'
    show Check.at h (T x) = _
    simp only [T, Check.at_bind, same, u, Option.bind_some, Check.at_pure]
    exact (congrArg (Option.bind · _) v).trans ((congrArg (Option.bind · _) v').trans ((congrArg (Option.bind · _) w).trans ((congrArg (Option.bind · _) w').trans (congrArg (fun s => some (_, s, _)) c.symm))))
  · have := Nat.clog_le_of_le_pow (small x.2.1.2.1.1)
    exact FewAlg.queryBound (Counted.step (brief ..) (fun _ _ => Counted.step (few_asClient ..) (fun _ _ => Counted.step (few_asClient ..) (fun _ _ => Counted.step (few_slotRead ..) (fun _ _ => Counted.step (few_slotRead ..) (fun _ _ => done (Q := Any) trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
  have run := Check.does_of_at (c := T x) z.1.1; have lg := ended.logged; have good := ended.good
  generalize Compiler.asks h (T x).run = qs at run lg
  simp only [T, Check.does_bind, Check.does_pure] at run
  obtain ⟨⟨root, o⟩, _, _, -, ⟨_, _, _, a, ⟨_, _, _, b, ⟨_, _, _, u, ⟨_, _, _, v, ⟨e, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  simp only [logged_append] at lg; obtain ⟨-, la, lb, lu, lv, -⟩ := lg
  obtain ⟨-, -, _, _, _, _, ha, -, sa⟩ := rest_sealed good a la; obtain ⟨-, -, _, _, _, _, hb, -, sb⟩ := rest_sealed good b lb
  have fits {p r s x' y} (k : (modes.at x.2.1.2.1.1).holds false o s x' y p r) : Words (modes.at x.2.1.2.1.1).prompts (fun _ => True) p r := by
    rw [form]; exact ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, words _ _ _ _ _ _ _ k⟩
  replace sa := sa (fits ha); replace sb := sb (fits hb)
  have one := sa.unique (by rw [show number ((x.2.1.2.1.2.2.1.client.drop 1).take 4) = number ((x.2.2.2.1.drop 1).take 4) from z.1.2]; exact sb)
  have bits := (((slot_read u).2 _ _ good lu).2 _ _ sa).symm.trans (((slot_read v).2 _ _ good lv).2 _ _ sa)
  have f p : (modes.at x.2.1.2.1.1).sealedPrompt p = p.tail := congrArg (PromptForm.sealed · p) (form _)
  have e := (f _).symm.trans ((congrArg (·.prompt) one).trans (f _))
  simp only [Sealed.mk.injEq] at one
  exact ⟨e, one.2.2.2.2, Option.some.inj bits⟩
theorem both (rule) {W' S' variants ε} {e : _ → _ → Option W'} {e' : _ → _ → Option S'} {Right} (k : VerdictsSoundAdaptiveAtEach ((Y.bitCheckSome false).underRule rule) variants e e' Right ε) : ((Y.verifierOfBoth allows).underRule rule).Always variants
    (fun told log accepted => ∀ mode request, accepted (some mode) request → ∃ w ∈ e told.1 log, ∃ s ∈ e' told.2 log, allows mode request.prompt ∧ Right w s request.prompt request.reply (mode, request.bits)) ε := fun a b n St c d p q => by
  let B := (Y.bitCheckSome false).underRule rule; let V := (Y.verifierOfBoth allows).underRule rule; let F := (Y.follows allows).underRule rule
  let sent (x : Request × V.Proof) := F.sent (x.1, x.2.1)
  let seen (x : Request × V.Proof) (r : List (List Token × Bool) × (ℕ → Option B.Reading)) := x.2.2.elim (F.seen (x.1, x.2.1) r) fun slot => r.1.map fun y => (y.1, decide (r.2 slot = some (x.2.1.1.1.1, x.1.bits)))
  have same h c x : (V.answer variants c x).evaluate h = seen x ((B.answer variants c (sent x)).evaluate h) := by
    obtain ⟨r, π, _ | slot⟩ := x; · exact F.answer_eq h c (r, π)
    rw [evaluate_answer, Verifier.answer, FlashProve.Proof.TryingEach.evaluate_checkEach]
    simp only [seen, Option.elim_some, List.map_map]
    refine List.map_congr_left fun p _ => congrArg (p, ·) (Bool.eq_iff_iff.2 ?_)
    have u : (B.read c (B.shared π.1) [π.2]).evaluate h slot = ((Check.at (rule.on h) (Y.readSome c π.1 [π.2])).bind (·.lookup slot)).map (π.1.1.1, ·) :=
      (congrFun ((evaluate_underRule ..).trans (evaluate_bind ..)) _).trans (congrArg (fun x : Check (List (ℕ × ℕ)) => ((Check.at _ x).bind (·.lookup slot)).map (π.1.1.1, ·)) (Y.readSome_shared c π.1 _))
    refine (iff_of_eq (congrArg (· = true) ((evaluate_underRule ..).trans (evaluate_bind ..)))).trans (Option.isSome_iff_exists.trans (.trans ?_ (decide_eq_true_iff.trans (iff_of_eq (congrArg (· = _) u))).symm))
    exact ⟨fun ⟨_, k⟩ => congrArg _ ((committed_iff ..).1 k), fun z => ⟨_, (committed_iff ..).2 (Option.map_injective (fun _ _ e => congrArg (·.2) e) z)⟩⟩
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (k a b n St c d (fun s => (p s).map sent seen) fun s => (q s).map _ _)
  simp only [bind, pure]; rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ManyProofsKit.ep_bind_le fun x => ?_
  rw [ep_map, ep_map]
  refine AdaptiveParty.interact_move _ _ h _ _ (same h _) _ _ _ fun l no => by_contra fun z => no ?_
  rintro m r ⟨p, ⟨π, o⟩, _, i, yes, key⟩
  obtain ⟨_, i', j⟩ := List.mem_map.1 i; obtain ⟨rfl, rfl⟩ := Prod.mk.inj j
  cases o; swap; · cases key
  obtain rfl := Option.some.inj key
  rw [same] at yes
  obtain ⟨⟨_, b⟩, j, t⟩ := List.mem_map.1 yes; obtain ⟨rfl, t'⟩ := Prod.mk.inj t; obtain ⟨u, rfl, w⟩ := of_decide_eq_true t'
  exact by_contra fun n => z ⟨_, _, _, _, _, _, _, List.mem_map_of_mem i', j, _, w, fun ⟨w, a, s, b, c⟩ => n ⟨w, a, s, b, u, c⟩⟩
end KL.Paths.Outer
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference OnRequest
open scoped ENNReal Classical
attribute [local irreducible] PublicFiles.outer Rooms.outer
namespace OnRequests
variable (setup : Setup) (formed : setup.FormedOnce)
include formed
/-- **Bits that pass at a slot, without texts, are right for any request whose own check passes on the same batch file at this slot.** They say nothing if none does. -/
theorem committedBits : let verifier := (setup.outer.pairedVerifier fun _ => setup.allows).underRule endRule
    verifier.Sound setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) keyedError ∧
    ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → verifier.SoundForMany setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants keyedErrorForMany :=
  have k variants few := (((setup.outer.pairedFollows fun _ => setup.allows).underRule endRule).many (Proof.many (variants := variants) few setup formed)).imp (H' := fun _ => setup.Holds) fun _ _ _ _ => id
  ⟨(k _ (by simp)).one, k⟩
/-- **Checks without texts give the provider nothing.** It may also have bits checked at slots of its choice, without texts, and sees these decisions. Each request that is accepted in full still holds, at the same error. -/
theorem soundnessBesideCommitted (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : ((setup.outer.verifierOfBoth fun _ => setup.allows).underRule endRule).Always variants
    (fun told log accepted => ∀ places request, accepted (some places) request → ∃ weights ∈ setup.extractor told.1 log, ∃ safeguard ∈ setup.safeguardExtractor told.2 log, setup.Holds weights safeguard request) keyedErrorForMany :=
  (Paths.Outer.both (Right := Proof.Both setup) endRule (Proof.many few setup formed)).imp fun _ _ _ k m r a => k m r a
/-- **A slot binds.** Two requests that pass at one slot of one batch have the same words after the score, the same reply and the same bits, but for collisions. -/
theorem slotBinds (queries) (provider : RandomizedOracleAlgorithm ((Commitment × Commitment) × (OnRequest.Request × setup.KeyedProof × Bytes) × OnRequest.Request × Bytes × Bytes)) (few : provider.QueryBound queries) :
    Prob (do
        let (told, (request, proof, opening), other, file, opening') ← provider
        let first ← (setup.requestVerifier.verify told request (proof, opening)).asExperimentStep
        let second ← (setup.requestVerifier.verify told other (setup.outer.withFile proof file, opening')).asExperimentStep
        pure ((first ∧ second ∧ setup.outer.slot proof = setup.outer.slot (setup.outer.withFile proof file)) ∧ ¬(request.prompt.tail = other.prompt.tail ∧ request.reply = other.reply ∧ request.bits = other.bits))) {won | won} ≤
      collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250 := by
  have kin := Once.Proof.alone formed
  refine (Paths.Outer.agree (n := Once.Proof.asked) (fun c π => ⟨_, (Once.Proof.brief kin (wide := fun m => setup.kernel.inputs m.2) _).few .., fun h => Once.Proof.batch_at kin h c ⟨(), π⟩⟩) (fun _ => (Final.Proof.checked setup.accepted).2.2.le) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ h => (of_decide_eq_true (of_decide_eq_true h).1).2.2) queries provider few).trans (add_le_add ?_ le_rfl)
  unfold collisionError; gcongr <;> norm_num
end OnRequests
theorem Rooms.OnRequests.committedBits {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    ((rooms.outer.pairedVerifier fun places => (rooms.setup places.1).allows).underRule endRule).SoundForMany rooms.extractor rooms.safeguardExtractor rooms.Holds variants keyedErrorForMany :=
  (((rooms.outer.pairedFollows _).underRule endRule).many (Final.OnRequests.Proof.manyRooms few rooms formed)).imp fun _ _ _ _ => id
theorem Rooms.OnRequests.slotBinds {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (queries) (provider : RandomizedOracleAlgorithm ((Commitment × Commitment) × (OnRequest.Request × rooms.KeyedProof × Bytes) × OnRequest.Request × Bytes × Bytes)) (few : provider.QueryBound queries) :
    Prob (do
        let (told, (request, proof, opening), other, file, opening') ← provider
        let first ← (rooms.requestVerifier.verify told request (proof, opening)).asExperimentStep
        let second ← (rooms.requestVerifier.verify told other (rooms.outer.withFile proof file, opening')).asExperimentStep
        pure ((first ∧ second ∧ rooms.outer.slot proof = rooms.outer.slot (rooms.outer.withFile proof file)) ∧ ¬(request.prompt.tail = other.prompt.tail ∧ request.reply = other.reply ∧ request.bits = other.bits))) {won | won} ≤
      collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250 := by
  have kin := Rooms.Once.Proof.kin rooms formed
  refine (Paths.Outer.agree (n := Final.Once.Proof.asked) (fun c π => ⟨_, (Final.Once.Proof.brief kin (wide := fun m => (rooms.setup m.1).kernel.inputs m.2) _).few .., fun h =>
    (Final.Once.Proof.batch_at kin h c (Final.OnRequests.Proof.pick rooms π)).trans (congrArg _ (Rooms.Once.Proof.batch_eq rooms formed c π).symm)⟩) (fun m => (Final.Proof.checked (rooms.accepted m.1.1)).2.2.le) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ h => (of_decide_eq_true (of_decide_eq_true h).1).2.2) queries provider few).trans (add_le_add ?_ le_rfl)
  unfold collisionError; gcongr <;> norm_num
theorem Rooms.OnRequests.soundnessBesideCommitted {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    ((rooms.outer.verifierOfBoth fun places => (rooms.setup places.1).allows).underRule endRule).Always variants
    (fun told log accepted => ∀ places request, accepted (some places) request → ∃ weights ∈ rooms.extractor told.1 log, ∃ safeguard ∈ rooms.safeguardExtractor told.2 log, rooms.Holds places weights safeguard request) keyedErrorForMany :=
  (Paths.Outer.both (Right := Final.OnRequests.Proof.BothIn rooms) endRule (Final.OnRequests.Proof.manyRooms few rooms formed)).imp fun _ _ _ k m r a => k m r a
end KL.Final
