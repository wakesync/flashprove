-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.JudgeSound
import Proofs.Pair.Core
import Proofs.Pair.FooledNames
import Proofs.Pair.JudgeGames

open scoped Proofs.Conditions

/-! A judge's descriptions in the games with a picker. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Pair.JudgeTold
open Statements Proofs.Core Proofs.Steps Proofs.Front Proofs.Picked Proofs.Iop Proofs.Judges Proofs.Extra.Judged FlashProve KL.Credit
open KL.Picked (Asks Quiet)
open FlashProve.Compiler (endRule)

abbrev _root_.Proofs.Extra.Judged.Params.under (pp : Params) (x : DomainSeparators) : Params := { pp with separators := x }
abbrev _root_.Proofs.Extra.Judged.Params.bare (pp : Params) := judgeModelTranslator.translate pp.description

/-- The frames of any separators. -/
def framesAt (J : Judge) (x : DomainSeparators) : Frames J :=
  let P := J.iop.withSeparators x.label x.label' x.proofLabel x.proofLabel' (fun _ => x.batchLabel 0) (fun _ => x.indexLabel 0) x.commitIndexLabels
  ⟨x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel 0, x.indexLabel 0, x.specDigest 0, P.describe, fun p => congrArg (x.batchLabel 0, ·.2) ((ownFrames J).same p), P.indices,
    List.getElem?_mapIdx.trans (congrArg (Option.map _) (Judges.index_eq J default)), fun _ => True, x.commitIndexLabels, P.weights.index, P.safeguard.index, Iop.reformed_encoding .., Iop.reformed_encoding ..⟩
theorem under_frames (J : Judge) (x) : J.iop.under x = (framesAt J x).iop := under_eq J x

theorem quiet {J : Judge} (F : Frames J) (one : F.iop.indices = [kernelIndex F.kernel () F.indexFrame]) {β} (g : _ → _ → _ → β) :
    (indexers F.iop g).underOverride workFallback = indexers F.iop g ∧ Quiet (indexers F.iop g).toSrc 6 (2 ^ 49) := by
  let P := F.iop; let S := F.kernel
  have all : ∃ f : _ → _ → _, (indexers P g).toSrc = S.indexer F.indexFrame () >>= fun r => S.makeOnce F.onceFrame >>= fun seals => pure (f r seals) := by
    let own (made : KL.Stamps) (g : Bool) : CommittedIndex := if S.hasIndex g then .of (made g) else {}
    refine ⟨fun r seals => g (fun q => [CommittedIndex.of r].getD (P.indexOf q) {}) (own seals false) (own seals true), ?_⟩
    have a : P.weights.indexer.toSrc = _ := F.ew ▸ F.weightsSide.indexer_src
    have b : P.safeguard.indexer.toSrc = _ := F.es ▸ F.safeguardSide.indexer_src
    have c := (F.sameIndexed (default : J.iop.BatchLayout)).commit_src (P := P) (frame := F.indexFrame) rfl ()
    have e : (P.indices.mapM fun I => P.drawString >>= I.commit).toSrc = S.indexer F.indexFrame () >>= fun r => pure [CommittedIndex.of r] := by
      rw [show P.indices = _ from one, List.mapM_cons, List.mapM_nil, DeterministicAlgorithm.toSrc_bind, c]
      simp only [bind_assoc, pure_bind, DeterministicAlgorithm.toSrc_pure]; rfl
    simp only [indexers, HolographicProtocol.indexer, DeterministicAlgorithm.toSrc_bind, DeterministicAlgorithm.toSrc_pure, a, b, e, KL.Guarded.makeOnce, bind_assoc, pure_bind]
    rfl
  obtain ⟨f, all⟩ := all
  refine ⟨unruled (Q := fun _ => True) ?_, ?_⟩ <;> rw [all]
  · exact (plain_index F.formed _ _).seq fun _ _ => (KL.Final.Once.Proof.plainOnce F.formedOnce _).seq fun _ _ => trivial
  · exact ((Quiet.index F.formed (KL.Says.Judging.checked J.accepted).2.1 _ _).bind fun _ => (Quiet.once F.formedOnce _).map _).mono le_rfl (by norm_num)
theorem indices_at (J : Judge) (x) : (framesAt J x).iop.indices = [kernelIndex (framesAt J x).kernel () (framesAt J x).indexFrame] := by
  obtain ⟨I, e⟩ := indices_one J
  have k := (framesAt J x).index_eq (default : J.iop.BatchLayout)
  have l : ∃ I, (framesAt J x).iop.indices = [I] := List.length_eq_one_iff.1 (List.length_mapIdx.trans (congrArg List.length e))
  obtain ⟨I, l⟩ := l
  rw [HolographicProtocol.index, l] at k; rw [l]; exact congrArg ([·]) (Option.some.inj k)
theorem calmAt (J : Judge) (x) : Calm (J.iop.under x) := by
  rw [under_frames]; let F := framesAt J x
  have commits h : Check.at h (F.iop.weights.checkKey (F.iop.weights.indexer.evaluate h).key) = some () ∧ Check.at h (F.iop.safeguard.checkKey (F.iop.safeguard.indexer.evaluate h).key) = some () :=
    have w : F.weights.encoding = F.iop.weights := F.ew; have s : F.safeguard.encoding = F.iop.safeguard := F.es
    ⟨w ▸ (F.weightsSide.stamped F.formedOnce ⟨rfl, rfl⟩ h).passes, s ▸ (F.safeguardSide.stamped F.formedOnce ⟨rfl, rfl⟩ h).passes⟩
  refine ⟨fun g => (quiet F (indices_at J x) g).imp_right (·.mono (by norm_num) (by norm_num)), fun h p => ⟨?_, commits h⟩, commits⟩
  have e := ((F.sameIndexed p).indexer_eq (P := F.iop) (F.index_eq p) rfl h ()).1
  have u := KL.Guarded.Formed.honest F.formed 0 F.indexFrame F.kernel.bareKinds id h () ()
  rw [F.index_eq p]; erw [e]
  exact (((F.sameIndexed p).take_iff (P := F.iop) rfl _ _ _).1 u.taken).1
theorem iop_under {pp : Params} {J} (a : Extra.Judged.Is pp.description J) (x) : pp.bare.iop.under x = J.iop.under x := by rw [Params.bare, a.interpret]; rfl
theorem calm (pp : Params) : Calm pp.iop := by
  obtain ⟨J, a, -⟩ := Extra.Judged.reads pp
  rw [show pp.iop = J.iop.under pp.separators from iop_under a _]; exact calmAt J _

section
variable {R} {read : RelationReader R} {s : R.Spec} {sep : DeterministicAlgorithm (Option DomainSeparators)}
theorem index_asks (pp : Params) (few : DB sep 171 Any) : Asks (pp.bare.compiled read s sep).index.toSrc.asExperimentStep 177 (2 ^ 50) := by
  have step {α β} (f : α → VerifiableInference.DeterministicOracleAlgorithm β) (a : VerifiableInference.DeterministicOracleAlgorithm α) :
      (a >>= f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep := by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (VerifiableInference.RandomizedOracleAlgorithm.query i) (funext ih)
  obtain ⟨J, a, -⟩ := Extra.Judged.reads pp
  rw [Pair.index_eq, DeterministicAlgorithm.toSrc_bind, step]
  refine ((Asks.of (DeterministicAlgorithm.toSrc_toRandomized sep ▸ (RandomizedAlgorithm.queryBound_toSrc ..).2 few.bound)).bind (l' := 6) (n' := 2 ^ 49) fun o => ?_).mono le_rfl (by norm_num)
  obtain _ | x := o; · exact (Asks.done _).mono (Nat.zero_le _) (Nat.zero_le _)
  have c {β} (g : _ → _ → _ → β) : (indexers (pp.bare.iop.under x) g).underOverride workFallback = indexers (pp.bare.iop.under x) g ∧ Quiet (indexers (pp.bare.iop.under x) g).toSrc 6 (2 ^ 49) := by
    revert g; rw [iop_under a, under_frames]; exact quiet _ (indices_at J x)
  rw [Option.elim_some]; erw [(c _).1]
  exact .step (c _).2.few (c _).2.paid
theorem index_few (pp : Params) (few : DB sep 171 Any) : DB (pp.bare.compiled read s sep).index (2 ^ 50) Any :=
  Honest.db_of ((RandomizedAlgorithm.queryBound_toSrc ..).1 (DeterministicAlgorithm.toSrc_toRandomized _ ▸ (index_asks pp few).few))
theorem gives {pp : Params} {h keys} (m : keys ∈ (pp.bare.compiled read s sep).index.evaluate h) : ∃ x k, sep.evaluate h = some x ∧ keys = keysOf pp.bare read s sep x k ∧
    let P := (pp.under x).iop
    (P.weights.keyPasses k.1.1).evaluate h = true ∧ (P.safeguard.keyPasses k.1.2).evaluate h = true ∧ ∀ p, (k.2 p).2.1 = p ∧ (P.keyPasses p (k.2 p).2.2).evaluate h = true := by
  rw [Pair.index_eq, Option.mem_def, DeterministicAlgorithm.evaluate_bind] at m
  cases e : sep.evaluate h <;> rw [e] at m; · cases m
  rename_i x
  simp only [Option.elim_some, evaluate_workRuled, indexers, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at m
  obtain rfl := Option.some.inj m
  have k := calm (pp.under x)
  let P := (pp.under x).iop
  let made := P.indexer.evaluate (ruledHash h)
  refine ⟨x, (((P.weights.indexer.evaluate (ruledHash h)).key, (P.safeguard.indexer.evaluate (ruledHash h)).key), fun p => ((p, made p), p, (made p).key)), rfl, rfl,
    Steps.takes_iff.2 (k.commits _).1, Steps.takes_iff.2 (k.commits _).2, fun p => ⟨rfl, (decides_iff _).2 ?_⟩⟩
  rw [Check.at_bind, Check.at_liftM, Option.bind_some]
  exact congrArg Option.isSome (k.takes _ p).1
theorem some_layout (pp : Params) : Nonempty pp.bare.iop.BatchLayout := by
  obtain ⟨J, a, -⟩ := Extra.Judged.reads pp
  rw [Params.bare, a.interpret]; exact ⟨(default : J.iop.BatchLayout)⟩
theorem named_by {pp : Params} (keys : (pp.bare.compiled read s sep).Keys) : ∃ z : DomainSeparators × pp.bare.iop.Keys, ∀ x k, keys = keysOf pp.bare read s sep x k → z = (x, k) := by
  obtain ⟨p⟩ := some_layout pp
  exact ⟨back pp.bare read s sep p keys, by rintro x k rfl; rfl⟩
end

variable (pp : Params)
def Labelled (h : Hash) : Prop := (checkJudgeSeparators pp.description pp.separators 0).evaluate h = true
theorem tied {d J x h} (a : Extra.Judged.Is d J) (yes : (checkJudgeSeparators d x 0).evaluate h = true) : (picked (a.pick x (a.apart yes))).onceTie.evaluate h = true := by
  have k := yes; rw [a.labels, dif_pos (a.apart yes)] at k; exact (Judges.validateDigests_eq _ h).symm.trans k

/-- Commit strings alone. -/
theorem sends_alone (a b : IndexKey) (C C' : Commitment) (u v : Option (Bytes × Bytes)) : ∃ x : Option JudgeGames.Message, ∀ h Q, Labelled pp h →
    (pp.iop.weights.keyPasses a).evaluate h = true → (pp.iop.safeguard.keyPasses b).evaluate h = true →
    (∀ f ∈ u, (pp.iop.weights.verify false false pp.iop.drawString a (C, f.1) f.2).evaluate h = true) →
    (∀ f ∈ v, (pp.iop.safeguard.verify true false pp.iop.drawString b (C', f.1) f.2).evaluate h = true) →
    ¬ ((u.isSome → ∃ w, pp.translated.weights w ∈ judgeWeights C Q) ∧ (v.isSome → ∃ g, pp.translated.safeguard g ∈ judgeSafeguard C' Q)) →
    ∀ told, C ∈ told → C' ∈ told → ∃ y ∈ x, JudgeGames.Wins h told Q y := by
  obtain ⟨J₀, is, -⟩ := Extra.Judged.reads pp
  unfold SeparatedParameters.iop
  rw [is.flat]
  refine ⟨if apart : (J₀.iop.under pp.separators).IndicesApart then some ⟨brought (is.pick pp.separators apart), (C, C'), .inl (sealsOf a b, u.map fun f : Bytes × Bytes => f.1 ++ f.2, v.map fun f : Bytes × Bytes => f.1 ++ f.2)⟩ else none,
    fun h Q labelled ta tb yes yes' no told m m' => ?_⟩
  have apart := is.apart labelled
  let J := is.pick pp.separators apart; let F := framesOf J
  have w : F.weights.encoding = F.iop.weights := F.ew; have s : F.safeguard.encoding = F.iop.safeguard := F.es
  obtain ⟨a1, -, a2, -⟩ := F.weightsSide.of_passes (w ▸ (Steps.takes_iff (S := F.iop.weights)).1 ta)
  obtain ⟨b1, -, b2, -⟩ := F.safeguardSide.of_passes (s ▸ (Steps.takes_iff (S := F.iop.safeguard)).1 tb)
  have p := F.weightsSide.keyed a2; have q := F.safeguardSide.keyed b2
  rw [a1, w] at p; rw [b1, s] at q
  refine ⟨_, dif_pos apart, ⟨⟨m, m'⟩, tied is labelled⟩, ⟨(FlashProve.Compiler.Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, a2, b2⟩), ?_, ?_⟩, fun k => no ⟨fun s => ?_, fun s => ?_⟩⟩
  · obtain _ | f := u; · rfl
    have y : (F.iop.weights.verify false false F.iop.drawString a (C, f.1) f.2).evaluate h = true := byKernel% (yes f rfl)
    have := perhaps_of p y; exact byKernel% this
  · obtain _ | f := v; · rfl
    have y : (F.iop.safeguard.verify true false F.iop.drawString b (C', f.1) f.2).evaluate h = true := byKernel% (yes' f rfl)
    have := perhaps_of q y; exact byKernel% this
  · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (k.1 (Option.isSome_map.trans s))
    exact ⟨_, mem_judgeWeights.2 ⟨J, (weightsEquiv J₀).symm w, Option.mem_map_of_mem _ e, rfl⟩⟩
  · obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 (k.2 (Option.isSome_map.trans s))
    exact ⟨_, mem_judgeSafeguard.2 ⟨J, (safeguardEquiv J₀).symm g, Option.mem_map_of_mem _ e, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- All strings of the request for a text. -/
theorem sends_all (C C' : Commitment) (t : List Token) (v : ℕ) (opening : Bytes) : ∀ π : pp.iop.Proof, ∃ x : Option JudgeGames.Message, ∀ h Q, Labelled pp h → 2 ≤ t.length → pp.onTensors.Takes t →
    (decides (pp.iop.checkAll C C' (pp.onTensors.judgeRequest t v) π opening)).evaluate h = true →
    (¬ ∃ w g, pp.translated.weights w ∈ judgeWeights C Q ∧ pp.translated.safeguard g ∈ judgeSafeguard C' Q ∧
      (v.testBit 0 = true ↔ pp.onTensors.JudgeBit (pp.translated.weights w) (pp.translated.safeguard g) t)) →
    ∀ told, C ∈ told → C' ∈ told → ∃ y ∈ x, JudgeGames.Wins h told Q y := by
  obtain ⟨J₀, is, k, -⟩ := Extra.Judged.reads pp
  unfold SeparatedParameters.iop
  rw [is.flat, k.request]
  rintro ⟨p, key, f⟩
  refine ⟨if apart : (J₀.iop.under pp.separators).IndicesApart then some ⟨brought (is.pick pp.separators apart), (C, C'), .inr (20 :: (J₀.requestFor t).prompt, (J₀.requestFor t).output, (framesOf (is.pick pp.separators apart)).proofOf (p, key, f), [opening])⟩ else none,
    fun h Q labelled two takes yes no told m m' => ?_⟩
  have apart := is.apart labelled
  let J := is.pick pp.separators apart; let F := framesOf J
  obtain ⟨-, same, took, read⟩ := checkAll_reads.1 yes
  obtain rfl : f.safeguardCommitment = C' := same
  obtain ⟨found, a, b⟩ := (F.outers p).all_of h [opening] took
  refine ⟨_, dif_pos apart, ⟨⟨m, m'⟩, tied is labelled⟩, rfl, found, a, fun ⟨w, u, g, u', _, right⟩ => no ⟨(weightsEquiv J₀).symm w, (safeguardEquiv J₀).symm g,
    mem_judgeWeights.2 ⟨J, _, Option.mem_map_of_mem _ u, rfl⟩, mem_judgeSafeguard.2 ⟨J, _, Option.mem_map_of_mem _ u', rfl⟩, ?_⟩⟩
  have r := right v (by rw [Proofs.Compiler.number_eq]; exact b _ _ read)
  rw [← weightsOf_symm J₀ w, ← safeguardOf_symm J₀ g] at r
  exact (bit_of_right J₀ two (right_of_reading J₀ r)).trans (k.bit _ _ two takes).symm

set_option maxHeartbeats 1000000 in
theorem sends_model : ∀ w r, ∃ z : Option (Σ x : KL.Final.PickedJudge, x.judge.Weights × (JudgeGames.weightsPart x).Randomness), ∀ h, Labelled pp h → ∃ y ∈ z, y.1.onceTie.evaluate h = true ∧
    (((JudgeGames.weightsPart y.1).commit y.1.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h = (pp.translated.iop.commit w r).evaluate h ∧
    ∀ C Q, y.1.weights C Q = some y.2.1 → judgeWeights C Q = some (pp.translated.weights w) := by
  obtain ⟨J₀, is, -⟩ := Extra.Judged.reads pp
  rw [is.flat]; intro w r
  refine ⟨if apart : (J₀.iop.under pp.separators).IndicesApart then some ⟨picked (is.pick pp.separators apart), Judges.weightsOf J₀ w, fun s => Iop.tailsOf (r.1 s), r.2⟩ else none, fun h yes => ?_⟩
  let J := is.pick _ (is.apart yes)
  exact ⟨_, dif_pos (is.apart yes), tied is yes, .symm (((framesOf J).commit_eq h w (τ := Iop.tailsOf (r.1 (Iop.stringAt J.judge.iop.randomString h))) r.2 fun _ _ _ => rfl).trans
    (Picked.ruled_later (picked J).kernel.model.scheme _ _ _ (fun s => Iop.tailsOf (r.1 s)) r.2 h).symm), fun C Q m => mem_judgeWeights.2 ⟨J, w, (mem_weights J).2 m, rfl⟩⟩
theorem sends_safeguard : ∀ g r, ∃ z : Option (Σ x : KL.Final.PickedJudge, x.judge.Safeguard × (JudgeGames.safeguardPart x).Randomness), ∀ h, Labelled pp h → ∃ y ∈ z, y.1.onceTie.evaluate h = true ∧
    (((JudgeGames.safeguardPart y.1).commit y.1.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h = (pp.translated.iop.commitSafeguard g r).evaluate h ∧
    ∀ C Q, y.1.safeguard C Q = some y.2.1 → judgeSafeguard C Q = some (pp.translated.safeguard g) := by
  obtain ⟨J₀, is, -⟩ := Extra.Judged.reads pp
  rw [is.flat]; intro g r
  let rest s := Iop.spareOf J₀.contents.schedules.guard.tail (r.1 s)
  refine ⟨if apart : (J₀.iop.under pp.separators).IndicesApart then some ⟨picked (is.pick pp.separators apart), Judges.safeguardOf J₀ g, fun s => (Iop.tailsOf (r.1 s), rest), r.2⟩ else none, fun h yes => ?_⟩
  let J := is.pick _ (is.apart yes)
  exact ⟨_, dif_pos (is.apart yes), tied is yes, .symm (((framesOf J).commitSafeguard_eq h g (τ := Iop.tailsOf (r.1 (Iop.stringAt J.judge.iop.randomString h))) (rest := rest) r.2 (fun _ _ _ => rfl) fun _ _ => rfl).trans
    (Picked.ruled_later (picked J).kernel.indexScheme _ _ _ (fun s => (Iop.tailsOf (r.1 s), rest)) r.2 h).symm), fun C Q m => mem_judgeSafeguard.2 ⟨J, g, (mem_safeguard J).2 m, rfl⟩⟩

theorem run_src {α} : ∀ a : VerifiableInference.DeterministicOracleAlgorithm α, (makeSeparators.run a).toSrc = a
  | .done _ => rfl
  | .query i n => congrArg (VerifiableInference.DeterministicOracleAlgorithm.query i) (funext fun x => run_src (n x))
theorem chosen_src (J : Judge) : J.valid.choose = src J := by
  obtain ⟨a, b, -⟩ := J.valid.choose_spec
  revert a b; generalize J.valid.choose = x; obtain ⟨_, _, _, _⟩ := x; rintro ⟨⟩ ⟨⟩; rfl
theorem made_src {d J} (a : Extra.Judged.Is d J) : (makeJudgeSeparators d).toSrc = KL.Final.Reseal.forJudge (d.raw 0).texts (src J) >>= fun x =>
    pure ⟨x.frame, x.safeguardFrame, x.oneTime, x.safeguardOneTime, fun _ => x.batch, fun _ => x.indexFrame, fun _ => x.states, x.onceFrames⟩ := by
  rw [makeJudgeSeparators, a.judge, Option.elim_some, DeterministicAlgorithm.toSrc_bind, run_src, chosen_src]; rfl
theorem made_few (pp : Statements.PublicParameters judgeModelChecker) : DB (some <$> makeJudgeSeparators pp.description) 171 Any := by
  obtain ⟨J, a, -⟩ := Extra.Judged.reads ⟨pp, judgeModelChecker.publishedSeparators pp.description⟩
  refine (Honest.db_of ((RandomizedAlgorithm.queryBound_toSrc ..).1 (DeterministicAlgorithm.toSrc_toRandomized _ ▸ ?_))).bind (f := fun x => pure (some x)) le_rfl fun _ _ => trivial
  rw [made_src a]
  exact FlashProve.Compiler.FewAlg.queryBound (Q := FlashProve.Compiler.Any) (FlashProve.Compiler.FewAlg.bind (KL.Final.Reseal.judge_few a.1) (fun _ _ => trivial) le_rfl)
theorem pass_of {d J h} (a : Extra.Judged.Is d J) (z : KL.Final.Seal) (tie : (KL.Final.Reseal.pickedJudge (judge := src J) a.1 z).onceTie.evaluate h = true) (formed : (KL.Final.Reseal.pickedJudge (judge := src J) a.1 z).FormedOnce) :
    (checkJudgeSeparators d ⟨z.frame, z.safeguardFrame, z.oneTime, z.safeguardOneTime, fun _ => z.batch, fun _ => z.indexFrame, fun _ => z.states, z.onceFrames⟩ 0).evaluate h = true := by
  obtain ⟨J', e, same⟩ := picked_onto J _ rfl formed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, apart⟩ := J'; obtain ⟨⟩ := z; cases e; cases same
  rw [a.labels, dif_pos (under_eq _ _ ▸ apart)]; exact (Judges.validateDigests_eq _ h).trans tie
theorem made_pass (pp : Params) (h x) (e : (some <$> makeJudgeSeparators pp.description).evaluate h = some x) : Labelled (pp.under x) h := by
  obtain ⟨J, y, a, t, -⟩ := readsTied pp
  have plain : KL.Bridge.plainIndexes (src J).schedules := let ⟨_, _, h⟩ := (Option.any_eq_true _ _).1 t.1.headed; (of_decide_eq_true h).2.2
  obtain rfl : (makeJudgeSeparators pp.description).evaluate h = x := by simpa only [map_eq_pure_bind, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Option.some.injEq] using e
  obtain ⟨tie, formed⟩ := KL.Final.Reseal.judge_passes (judge := src J) a.1 plain h
  have k := pass_of a _ tie (formed J.formed)
  change (checkJudgeSeparators pp.description ((makeJudgeSeparators pp.description).evaluate h) 0).evaluate h = true
  rw [← DeterministicAlgorithm.evaluate_toSrc h (makeJudgeSeparators _), made_src a, Src.evaluate_bind]; exact k
end Proofs.Pair.JudgeTold
