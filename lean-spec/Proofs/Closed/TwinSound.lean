-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Twin
import Proofs.Further.ReferenceTop

/-! Closed same-weights proofs tie a commitment to a reference commitment, which binds. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Extra.Equal Proofs.MasterSound Proofs.Picked Proofs.Steps Proofs.Further.Reference
open KL.Bond (rowsOf)

/-- A check behind one further check, whose submission comes with the commitments. -/
theorem behind {Cs M M' : Type} {check : Cs → M → DeterministicAlgorithm Bool} {tie : Cs → M' → DeterministicAlgorithm Bool} {R : Cs → Trace → M → Prop} {R' : Cs → Trace → M' → Prop} {ε τ}
    (a : RarelyFooledRepeatedly check (fun C Q m yes => yes ∧ ¬R C Q m) ε) (b : RarelyFooledRepeatedly tie (fun C Q m yes => yes ∧ ¬R' C Q m) τ) :
    RarelyFooledRepeatedly (fun (x : Cs × M') m => do pure ((← tie x.1 x.2) && (← check x.1 m))) (fun x Q m yes => yes ∧ ¬(R x.1 Q m ∧ R' x.1 Q x.2)) fun n k => ε n k + τ n 1 := by
  intro n n' k committer
  replace a := a n n' k ⟨(fun x => (x.1.1, x.2)) <$> committer.1, (Games.queryBound_map ..).2 committer.2⟩
  replace b := b n n' 1 ⟨(fun x => (x.1.1, ⟨sendAll [x.1.2], sendAll_bound n' _⟩)) <$> committer.1, (Games.queryBound_map ..).2 committer.2⟩
  refine le_trans ?_ (add_le_add a b)
  unfold Prob
  rw [← MeasureTheory.lintegral_add_left (measurable _ _)]
  refine MeasureTheory.lintegral_mono fun h => ?_
  simp only [RandomizedAlgorithm.run_bind, Steps.logged_map, PMF.bind_map, PMF.toOuterMeasure_bind_apply (p := RandomizedAlgorithm.run h committer.1.withTrace), ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun ⟨⟨⟨C, π⟩, A, _⟩, Q⟩ => mul_le_mul' le_rfl ?_
  simp only [Function.comp, sendAll_run, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  split; · exact (at_most_one ..).trans le_add_self
  rename_i good
  refine le_add_right ?_
  have same {f g : M → DeterministicAlgorithm Bool} (e : ∀ m, (f m).evaluate h = (g m).evaluate h) : (A.run f).run h = (A.run g).run h := by
    clear * - e; induction A with
    | stop => rfl
    | query _ _ ih => exact ih _
    | sample _ _ ih => exact congrArg (PMF.bind _) (funext ih)
    | send m _ ih => simp only [AdaptiveAdversary.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, e, ih]
  cases t : (tie C π).evaluate h
  · rw [same (g := fun _ => pure false) fun m => by simp [t]]
    refine le_of_eq_of_le ?_ zero_le
    have (A : AdaptiveAdversary M Bool) : ∀ l ∈ ((A.run fun _ => pure false).run h).support, ∀ x ∈ l, x.2 = false := by
      induction A with
      | stop => rintro _ m; cases (PMF.mem_support_pure_iff ..).1 m; nofun
      | query _ _ ih => exact ih _
      | sample _ _ ih => exact fun l m => let ⟨x, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih x l m
      | send m _ ih =>
        simp only [AdaptiveAdversary.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
        rintro _ ⟨l, u, rfl⟩; exact List.forall_mem_cons.2 ⟨rfl, ih _ l u⟩
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    rintro _ ⟨l, u, rfl⟩ ⟨x, m, y, -⟩; cases (this A l u x m).symm.trans y
  rw [same (g := check C) fun m => by simp [t]]
  refine bind_le _ fun run => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next won => exact (if_pos (won.imp fun _ => .imp_right (.imp_right (mt fun r => ⟨r, by_contra fun no => good ⟨_, .head _, t, no⟩⟩)))).ge

/-- **The extractor** reads the format alone. -/
def tensorsIn (M : ReferenceFormat) : TensorExtractor := fun C Q => (found M.label M.rows M.code C Q).map fun W =>
  tensorsOf M.layout (KL.clip [M.code.len - M.tails - 1, M.rows - 1] fun l => W ((M.tails + l.headD 0) :: l.tail))
theorem rows_found (h C Q) : rowsOf h C Q = (found h.frame h.rows h.code C Q).map fun W => KL.clip h.shape fun l => W ((h.tail + l.headD 0) :: l.tail) :=
  .symm (Option.map_bind.trans (congrArg (Option.bind (FlashProve.Compiler.preimage Q (Nat.ofBits C))) (funext fun _ => rfl)))
theorem tensorsIn_eq {M h} (l : Lists M h) (C Q) : tensorsIn M C Q = (rowsOf h C Q).map (tensorsOf M.layout) := by
  have k (a b c d) (x : a = h.frame) (y : b = h.code) (u : c = h.rows) (v : d = h.tail) : tensorsIn ⟨a, b, c, d, M.layout⟩ = tensorsIn ⟨h.frame, h.code, h.rows, h.tail, M.layout⟩ := by rw [x, y, u, v]
  exact (congrFun₂ (k _ _ _ _ l.frame l.code l.rows l.tails) C Q).trans ((congrArg _ (rows_found h C Q)).trans (Option.map_map (tensorsOf M.layout) _ _)).symm
theorem loose_eq (T : KL.Klv.Papers) (g c) {M} (l : Lists M (halfOf T g)) (plain : (formatOf T g c).spareRows = 0) (C Q) :
    (extractor (formatOf T g c).loose C Q).map (tensorsOf M.layout <| arrayOf ·.1) = tensorsIn M C Q := by
  obtain ⟨_, _, _, _, _⟩ := M; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, a, b⟩ := l
  let F := formatOf T g c; let h := halfOf T g
  have r : F.rows = h.rows := congrArg (h.rows - ·) plain
  have e : found F.label (F.rows + F.spareRows) { n := F.symbols, len := F.tails + F.columns, e := F.radius, slack := 0, skip := F.skipped } = found h.frame h.rows h.code := by
    rw [r, plain, show F.tails + F.columns = h.code.len from Nat.add_sub_cancel' b.le]; rfl
  unfold Steps.extractor CommitmentFormat.secretIn tensorsIn; dsimp only [CommitmentFormat.loose]
  erw [e]; cases found .. <;> simp only [Option.map, Option.bind, dite_true]
  erw [Setup.arrayOf_matrixOf (r ▸ a) (Nat.sub_pos_of_lt b), r]; rfl

open KL KL.Bond VerifiableInference in
/-- KL.Bond.Root.twinsOnce, with the format that the commit proof forces. -/
theorem twinsForced {R : Bond.Root} {T Y F₀} (U proof) (owed : Owed T F₀) (yes : (R.ahead T Y false ()).isSome) (formed : R.FormedOnce T false) :
    VerdictsSoundAdaptiveAtEach (R.bitCheckOnce T Y false U proof) ([·]) (rowsOf T.model) (rowsOf R.papers.guard) (fun w x _ _ _ => forced T.model w ∧ R.Weighs T Y x w) twinErrors := by
  obtain ⟨k, few, fits⟩ := Bond.Root.vouched owed yes
  obtain ⟨_, ready⟩ := Option.isSome_iff_exists.1 yes
  have g : Klv.grants (R.on T false) := (Bool.and_eq_true_iff.1 (Klv.before_ok ready).2.2.2.2).2
  have all := Guarded.verdictsOnceMany k few formed.1 formed.2 U proof () (T.model.indexFrame) fun _ _ _ => Klv.grants_ok _ g rfl _ _ (Klv.blank_plain _ _)
  unfold Bond.Root.bitCheckOnce; rw [yes]
  intro a b n St c bc p bp
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (all a b n St c bc p bp)
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_done]
  refine Bond.ep_bind_le fun ⟨⟨cs, _⟩, l⟩ => Bond.ep_bind_le fun _ => ManyProofsKit.ep_pure_le fun ⟨p, o, f, e, es, rs, v, m, y, r, got, no⟩ => ⟨p, o, f, e, es, rs, v, m, y, r, got, fun ⟨x, a, y, b, eq⟩ => no ?_⟩
  obtain ⟨u, a, e⟩ := (Bond.reads (R.on T false) _ U proof).1 _ _ x a; obtain ⟨v, b, e'⟩ := (Bond.reads (R.on T false) _ U proof).2 _ _ y b
  obtain ⟨t, all, word⟩ := of_decide_eq_true fits
  obtain rfl := e.trans (rows_clip a)
  replace eq : Equal R.pairs x.1 v := (congrArg (Equal R.pairs _) (((congrArg _ e').trans (clip_clip _ _)).trans (rows_clip b))).mp eq
  exact ⟨_, a, v, b, x.2.2, t, fun d => carries_ok eq (each all rfl d), fun n => congrArg ZMod.val (terms_ok eq (word.resolve_left n) ok_zero)⟩
theorem forced_format (S : KL.Final.Setup) {w} (k : KL.Bond.forced S.schedules.model w) : S.meaning.Format w :=
  k S.kernel.toGround rfl ((KL.Final.Proof.checked S.accepted).1.forces []).1.1

namespace ClosedTwin
variable {V} (t : ClosedTwin V)
abbrev own (V : ParsedVerifierDescription) := tensorsIn (MasterComparison.master (verifierDescription := V) none)
theorem own_eq (C Q) : (extractor (V.format false).loose C Q).map (tensorsOf ((V.contents 0).layout.laid.headD []) <| arrayOf ·.1) = own V C Q := by
  rw [← tensorsOf_filter]; exact loose_eq _ false _ (lists_told (files := V) none) rfl C Q

def error (n k : ℕ) : ℝ≥0∞ := let m : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ); n / 2 ^ 128 + k * (47 / 2 ^ 125) + (16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250) + 1 / 2 ^ 124

attribute [local irreducible] decides HolographicProtocol.checkAll in
theorem ties : RarelyFooledRepeatedly (fun ((C, M) : Commitment × Commitment) ((r, π, opening) : ProofRequest × ProofStrings × Bytes) => decides (t.E.iop.checkAll C M r ((), {}, π) opening))
    (fun (C, M) Q (r, _) yes => yes ∧ ¬ ∃ W ∈ (own V C Q).filter (· ∈ Set.range (weightsOf V)), ∃ W' ∈ tensorsIn t.E.reference M Q, sameWeightsRelation.IsValid (comparedBy V (some t.E)) W W' r) error := by
  intro n n' k committer
  let T := (V.contents 0).schedules; let Y := (V.contents 0).layout; let U := (V.rooms.setup 0).kernel.bareKinds
  let B := t.contents.bitCheckOnce T Y false U id
  let proof (m : ProofRequest × ProofStrings × Bytes) : EqualityProof := ⟨m.1.score :: m.1.prompt, m.1.output, m.2.1, [m.2.2]⟩
  let sent m : KL.Bond.Sent B := let x := given (proof m); (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)
  let decode m (seen : List (List Token × Bool) × (ℕ → Option B.Reading)) := decide (m.1.bits = 0) && (decide (m.2.1.Suit t.E.iop) && (seen.1.all (·.2) && (seen.2 (B.slot (sent m).2.2.1)).isSome))
  have all := twinsForced U id (KL.Final.Proof.owed (V.rooms.setup 0)) t.accepted t.formed
  refine le_trans (prob_le_src fun h => ?_) ((all n n' k _ committer.1.toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 committer.2)
    (fun a => party (some <| sent ·) decode false a.1) fun a => party_bound _ _ _ _ a.2 le_rfl).trans_eq ?_)
  · rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc]
    refine bind_le _ fun ⟨⟨⟨C, M⟩, a⟩, Q⟩ => ?_
    simp only [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, bind_pure_measure]
    refine (party_le (some <| sent ·) decode false h _ (B.answer ([·]) (C, M))
      (fun x => x.2 = true ∧ ¬ ∃ W ∈ (own V C Q).filter (· ∈ Set.range (weightsOf V)), ∃ W' ∈ tensorsIn t.E.reference M Q, sameWeightsRelation.IsValid (comparedBy V (some t.E)) W W' x.1.1)
      (fun z => (∃ v, (v, true) ∈ z.2.1) ∧ (z.2.2 (B.slot z.1.2.2.1)).isSome ∧ ¬ ∃ w ∈ rowsOf T.model C Q, ∃ x ∈ rowsOf t.contents.papers.guard M Q, KL.Bond.forced T.model w ∧ t.contents.Weighs T Y x w) nofun ?_ a.1).trans (MeasureTheory.measure_mono ?_)
    · rintro m _ ⟨⟩
      have e : (decides (t.E.iop.checkAll C M m.1 ((), {}, m.2.1) m.2.2)).evaluate h = decode m ((B.answer ([·]) (C, M) (sent m)).evaluate h) := by
        rw [Bool.eq_iff_iff, checkAll_iff (P := t.E.iop) (fun _ => trivial) t.slots (bits_zero t.bits ()), check_eq t.E U id]
        simp only [decode, VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, List.map_singleton, KL.Bond.Root.checkOnce, KL.Bond.passes, MasterSound.evaluate_bind,
          List.all_cons, List.all_nil, Bool.and_true]
        exact (Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff .rfl)).symm
      refine ⟨e, fun ⟨yes, no⟩ => ?_⟩
      replace yes := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (e.symm.trans yes)).2).2
      refine ⟨?_, yes.2, fun ⟨u, mu, v, mv, format, weighs⟩ => no ?_⟩
      · have := yes.1
        simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, List.map_singleton, List.all_cons, List.all_nil, Bool.and_true] at this ⊢
        exact ⟨_, List.mem_singleton.2 (congrArg _ this.symm)⟩
      obtain ⟨matrix, -, rfl⟩ := (lists t.E).extracts mv
      have agrees := agrees_of_weighs (some t.E) (matrix := matrix) weighs
      rw [MasterComparison.Agrees, if_neg (by simp), ← tensorsOf_filter] at agrees
      have member : weightsOf V (V.weightsOf ⟨u, KL.Bond.rows_clip mu, forced_format (V.rooms.setup 0) format⟩) = _ := (congrArg (tensorsOf _) (V.arrayOf_weightsOf _)).trans (congrFun (tensorsOf_filter _).symm _)
      refine ⟨_, Option.filter_eq_some_iff.2 ⟨(tensorsIn_eq (lists_told (files := V) none) C Q).trans (Option.mem_map_of_mem _ mu), decide_eq_true ⟨_, member⟩⟩, _, (tensorsIn_eq (lists t.E) M Q).trans (Option.mem_map_of_mem _ mv), fun layer name m => agrees layer name ?_⟩
      refine (em _).imp_right fun no => ?_
      obtain ⟨x, a, b⟩ := List.mem_map.1 (m _ (if_neg no))
      exact ⟨x, a, Prod.mk.inj b⟩
    · rintro run ⟨⟨⟨p, o, f, e⟩, each, rs⟩, mem, ⟨v, yes⟩, read, bad⟩
      obtain ⟨r, read⟩ := Option.isSome_iff_exists.1 read
      exact ⟨p, o, f, e, each, rs, v, mem, yes, r, read, bad⟩
  · simp only [error, KL.twinErrors, show KL.stringError = 1 / 2 ^ 124 by rw [← KL.up_strung]; simp [KL.up, KL.strung], FlashProve.Compiler.collisionError, div_eq_mul_inv]; ring

theorem stable : IsStable (tensorsIn t.E.reference) Statements.fixedBindingError := fun n a few => by
  let F := (formatOf t.E.joint.schedules true fun _ => True).loose
  refine le_trans (MeasureTheory.lintegral_mono fun h => MeasureTheory.measure_mono ?_) (Steps.stable F F n a few)
  rintro ⟨_, Q⟩ ⟨C, Q', cut, told, no⟩
  refine ⟨C, Q', cut, told, fun same => no ?_⟩
  rw [← loose_eq t.E.joint.schedules true (fun _ => True) (lists t.E) rfl, ← loose_eq t.E.joint.schedules true (fun _ => True) (lists t.E) rfl, (Prod.mk.inj same).1]

theorem binds : let S := (t.E.iop.safeguard.scheme true t.E.iop.drawString).onTensors fun m => tensorsOf t.E.reference.layout (arrayOf m.1)
    ∀ (n n' : ℕ) (committer : Bounded n (Commitment × Bounded n' ((IndexKey × Tensors) × S.Opening))),
      Prob (do
          let ((M, opener), Q) ← committer.val.withTrace
          let ((key, W), opening) ← opener.val
          let opens ← (S.opens key (M, []) W opening).toRandomized
          pure (opens = true ∧ tensorsIn t.E.reference M Q ≠ some W))
        {won | won} ≤ Statements.fixedBindingError (n + n') := by
  intro S n n' committer
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (master_binds t.E n n' _ committer.1 (fun o => (fun x => (x.2.1.1, x.2.2)) <$> o.1) committer.2 fun o => (Games.queryBound_map ..).2 o.2)
  simp only [RandomizedAlgorithm.run_bind]
  refine bind_le _ fun ⟨⟨C, o⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_map, PMF.bind_map]
  refine bind_le _ fun ⟨⟨key, W⟩, w, r⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  obtain ⟨rfl, e⟩ := opened won.1
  refine (if_pos ⟨e, fun k => won.2 ?_⟩).ge
  have some : ∃ h, Lists t.E.reference h := ⟨_, lists t.E⟩
  rw [masterExtractor, dif_pos some] at k
  obtain ⟨x, a, b⟩ := Option.map_eq_some_iff.1 k
  rw [tensorsIn_eq some.choose_spec, a]
  exact congrArg (fun y => Option.some (tensorsOf _ y)) ((KL.Bond.rows_clip a).symm.trans ((some.choose_spec.arrayOf_matrixOf x).symm.trans (congrArg arrayOf b)))
end ClosedTwin
end Proofs
