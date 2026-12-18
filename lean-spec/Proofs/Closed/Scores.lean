-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Headline
import Proofs.Closed.Kin
import Proofs.Further.FewReplies

/-! Many proofs under one commitment to weights: each at a closed protocol and a commitment to a safeguard of the prover's choice. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Closed
open Statements MeasureTheory Proofs.Front Proofs.Core Proofs.Picked Proofs.Extra.Sharp Proofs.Steps Proofs.Extra.Transport Proofs.Extra.FewReplies
open KL.Final.Once.Proof (Kin)
variable {ι : Type} {l : ℕ}

abbrev Submitted (I : ι → KeyedIOP ProverDescription) : Type := Σ k, ProofRequest × (I k).iop.Proof × Bytes
abbrev Submitted.accepted {I : ι → KeyedIOP ProverDescription} (C : Commitment) (m : Submitted I) := decides ((I m.1).iop.checkAll C m.2.2.1.strings.safeguardCommitment m.2.1 m.2.2.1 m.2.2.2)
abbrev Submitted.bitsPass {I : ι → KeyedIOP ProverDescription} (C : Commitment) (m : Submitted I) := let π := m.2.2.1
  decides ((I m.1).iop.checkWithoutMessages C π.strings.safeguardCommitment ⟨slotNumber π.strings.slotString, m.2.1.bits, m.2.2.2⟩ π)

theorem true_of {V : ParsedVerifierDescription} {s par} (fits : Says s par V) {a b c d} (p : V.iop.BatchLayout) {C C' Q} {named : Fin l → Commitment} {r : ProofRequest} (allowed : V.iop.Allows p (r.score :: r.prompt))
    {v} (found : v ∈ (V.rooms.setup p.1).extractor C Q) (valid : (V.rooms.setup p.1).ValidOutput v (r.score :: r.prompt) r.output)
    (rest : C' ∈ List.ofFn named → ∃ t ∈ (V.rooms.setup p.1).safeguardExtractor C' Q, (V.rooms.setup p.1).IsVerdict v t (r.score :: r.prompt) r.output r.bits) :
    TrueAt (tensorsUnder V false) (tensorsUnder V true) s ⟨V.iop, a, b, c, weightsOf V, safeguardOf V, d⟩ (par.longest p.1) C C' named Q r := by
  obtain ⟨v, rfl⟩ := (Iop.weightsAt V p.1).surjective v
  have same := (V.arrayOf_weightsOf v).symm
  obtain ⟨takes, good⟩ := (V.full_outputsAgree.validOutput_room (w := V.weightsOf v) (v := v) same p.1 _ _).1 valid
  refine ⟨(fits.takes p.1 r).2 ⟨Nat.succ_pos _, ((V.full_outputsAgree.wellFormed_room p.1 _ _).2 takes).2⟩, V.weightsOf v, under_of (g := false) ((extractors_eq V).1 ▸ Iop.lifts_at V p.1 C Q _ found),
    ((fits.meets _ r).2 ⟨(fits.lists p r).1 allowed, good⟩).1, fun m => ?_⟩
  obtain ⟨t, found', right⟩ := rest (List.mem_ofFn.2 m)
  obtain ⟨g, rfl⟩ := (Iop.safeguardAt V p.1).surjective t
  have e : g ∈ V.safeguardExtractor C' Q := (Iop.extractors_at V p.1).2 ▸ (congrArg (Option.map _) found').trans (congrArg some (Equiv.symm_apply_apply ..))
  exact ⟨g, under_of (g := true) ((extractors_eq V).2 ▸ e), fits.model _, fits.constraints g, ((fits.valid p _ g r).2 ⟨allowed, good,
    (V.full_verdictsAgree.isVerdict p _ g _ _ same rfl _ _ (takes.2.2.more (KL.Final.Proof.facts (V.rooms.setup p.1)).2.2.2.1.2.1) _).1 right⟩).1⟩

abbrev setups (V : ι → ParsedVerifierDescription) (j : Σ k, Fin ((V k).last + 1)) : KL.Final.Setup := (V j.1).rooms.setup j.2

attribute [local irreducible] decides HolographicProtocol.verify HolographicProtocol.readOpenings in
theorem turns {V : ι → ParsedVerifierDescription} (kin : Kin (setups V)) {s : ι → SpecOnTensors} {par : ι → BatchShapes} (fits : ∀ k, Says (s k) (par k) (V k)) {I : ι → KeyedIOP ProverDescription}
    (is : ∀ k, ∃ a b c d, I k = ⟨(V k).iop, a, b, c, weightsOf (V k), safeguardOf (V k), d⟩) :
    RarelyFooledRepeatedly (fun (x : Commitment × (Fin l → Commitment)) (m : Submitted I) => do pure (← m.accepted x.1, ← m.bitsPass x.1))
      (fun x Q m y => y.1 = true ∧ ¬ TrueAt (tensorsUnder (V m.1) false) (tensorsUnder (V m.1) true) (s m.1) (I m.1) ((par m.1).longest ((I m.1).iop.indexOf m.2.2.1.layout)) x.1
        m.2.2.1.strings.safeguardCommitment x.2 Q m.2.1) (errorForManyCommitments l) := by
  choose a b c d is using is
  obtain rfl := funext is
  intro n n' k committer
  let B := (kinCheck (setups V) (Fin l → Commitment)).underRule FlashProve.Compiler.endRule
  let M := Σ k, ProofRequest × (V k).iop.Proof × Bytes
  let enc (m : M) : Option (List Token × List Token × B.ClientFiles × B.Evidence) := let π := m.2.2.1
    some (m.2.1.score :: m.2.1.prompt, m.2.1.output, .inl ⟨⟨m.1, π.1.1⟩, (V m.1).iop.outerProof ((V m.1).placeEquiv π.1.1 π.1.2) π⟩, [m.2.2.2])
  let dec (m : M) (seen : List (List Token × Bool) × (ℕ → Option B.Reading)) : Bool × Bool := let bits := ((seen.2 (slotNumber m.2.2.1.2.2.slotString)).bind fun u => u.2.2.map (·.2)) = some m.2.1.bits
    ((V m.1).iop.Allows m.2.2.1.1 (m.2.1.score :: m.2.1.prompt) ∧ seen.1.all (·.2) ∧ bits, bits)
  rw [show errorForManyCommitments l = _ from errorWithSafeguards_eq l]
  refine le_trans (prob_le_src fun h => ?_) (kinSlots kin (A := Fin l → Commitment) .ofFn (fun _ => List.length_ofFn.le) n n' k _ committer.1.toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 committer.2)
    (fun a => party enc dec (false, false) a.1) fun a => party_bound _ _ _ _ a.2 le_rfl)
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc]
  refine bind_le _ fun ⟨⟨⟨C, C'⟩, a⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, bind_pure_measure]
  refine (party_le enc dec (false, false) h _ (B.answer ([·]) (C, C')) _
    (fun x => ¬ ∀ variant, (variant, true) ∈ x.2.1 → ∀ r ∈ x.2.2 (B.slot x.1.2.2.1), TrueIn (A := Fin l → Commitment) (fun j => (setups V j).extractor C Q) (.ofFn C', fun j c => (setups V j).safeguardExtractor c Q) variant x.1.2.1 r)
    nofun ?_ a.1).trans (measure_mono ?_)
  · rintro ⟨i, r, π, opening⟩ _ ⟨⟩
    let m := (V i).placeEquiv π.1.1 π.1.2; let D := π.2.2.safeguardCommitment
    have k := (V i).outers_room π.1
    have e : (B.answer ([·]) (C, C') (r.score :: r.prompt, r.output, .inl ⟨⟨i, π.1.1⟩, (V i).iop.outerProof m π⟩, [opening])).evaluate h =
        ([(r.score :: r.prompt, ((V i).iop.verify C (r.score :: r.prompt) r.output π).evaluate h)], fun slot => some ⟨⟨i, π.1.1⟩, D, (((V i).iop.readOpenings (C, D) π [opening] false).evaluate h slot).map (m, ·)⟩) := by
      simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, List.map_singleton]
      refine congrArg₂ Prod.mk (congrArg (fun u => [(_, u)]) (k.verify_eq h C _ _ π.2.1 π.2.2).symm) (funext fun slot => ?_)
      rw [← congrFun (k.bitCheckSomeRead_eq h (C, D) π.2.1 π.2.2 [opening] π.2.2.slotString) slot]
      exact (congrFun ((Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)) slot).trans
        (congrArg (fun u => some (⟨⟨i, π.1.1⟩, D, u⟩ : B.Reading)) (congrFun (Src.evaluate_endRuled ..) slot).symm)
    erw [e]
    simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
    refine ⟨Prod.ext (Bool.eq_iff_iff.2 (checkAll_reads.trans ?_)) (checkWithoutTexts_eq.trans ?_), fun ⟨yes, no⟩ right => no ?_⟩
    · simp [dec, D]
    · simp [dec, D]
    obtain ⟨allowed, -, yes, seen⟩ := checkAll_reads.1 yes
    obtain ⟨v, found, valid, rest⟩ := right _ (List.mem_singleton.2 (congrArg (_, ·) yes.symm)) _ rfl
    rw [slotNumber, number_eq_old] at seen
    exact true_of (fits i) π.1 allowed found valid (rest (m, r.bits) (Option.mem_map_of_mem _ seen))
  · rintro run ⟨⟨⟨prompt, output, files, evidence⟩, each, readings⟩, mem, bad⟩
    push Not at bad
    obtain ⟨variant, yes, r, read, bad⟩ := bad
    exact ⟨prompt, output, files, evidence, each, readings, variant, mem, yes, r, read, by rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; exact bad k⟩


theorem tells (c : Closed) : Says c.onTensors c.protocol.shapes c.V ∧ (∃ a b u d, c.separated = ⟨c.V.iop, a, b, u, weightsOf c.V, safeguardOf c.V, d⟩) ∧
    (∀ w, c.onTensors.IsModel (c.separated.weights w)) ∧ ∀ D, c.onTensors.IsRule D → IsStandard D := by
  letI := intake fun _ => c
  let pp := Pair.given (checked (fun _ => c) 0)
  obtain ⟨V, chose, fits, e⟩ := stored_own pp
  obtain rfl : c.V = V := unique (is (fun _ => c) 0) chose.is
  refine ⟨(congrArg (Says _ · _) fits.parameters).mp fits, ?_, fits.model, (Proved.iopMatchesSpec pp).2.2.2.2.2.2⟩
  rw [separated, show c.protocol = _ from protocol_eq (fun _ => c) 0]; exact e

/-- Closed protocols among which a prover may pick. -/
def Kindred (c : ι → Closed) : Prop := Kin (setups (c · |>.V))
theorem Kindred.one (c : Closed) : Kindred fun _ : Unit => c := kin_along (KL.Final.Rooms.Once.Proof.kin c.V.rooms c.V.roomsFormedOnce) fun j : Σ _ : Unit, Fin _ => j.2
theorem Kindred.of {c : ι → Closed} (apart : LabelsApart (setups (c · |>.V))) : Kindred c := apart.kin fun j => (c j.1).V.formedOnce j.2

variable {c : ι → Closed}
abbrev Sent (c : ι → Closed) := Submitted (c · |>.separated)
abbrev Sent.Fits (m : Sent c) := (c m.1).onTensors.WellFormed m.2.1 ((c m.1).protocol.shapes.longest ((c m.1).separated.iop.indexOf m.2.2.1.layout))
def Sent.MeetsScore (C : Commitment) (Q : Trace) (m : Sent c) : Prop := let x := c m.1
  m.Fits ∧ ∃ w, x.separated.weights w ∈ x.tensors false C Q ∧ x.onTensors.MeetsScore (x.separated.weights w) m.2.1
def Sent.Holds (C : Commitment) (named : Set Commitment) (Q : Trace) (m : Sent c) : Prop := let x := c m.1; let I := x.separated; let C' := m.2.2.1.strings.safeguardCommitment
  C' ∈ named → m.Fits ∧ ∃ w g, I.weights w ∈ x.tensors false C Q ∧ I.safeguard g ∈ x.tensors true C' Q ∧ x.onTensors.Holds (I.weights w) (I.safeguard g) m.2.1

variable (kin : Kindred c)
include kin

theorem soundBesideBitsCheck (l) : RarelyFooledRepeatedly (fun (x : Commitment × (Fin l → Commitment)) (m : Sent c) => do pure (← m.accepted x.1, ← m.bitsPass x.1))
    (fun x Q m y => y.1 = true ∧ ¬ (m.Holds x.1 (.range x.2) Q ∧ m.MeetsScore x.1 Q)) (errorForManyCommitments l) :=
  repeatedly_of (turns kin (fun k => (tells (c k)).1) fun k => (tells (c k)).2.1) fun _ _ _ _ => .imp_right (mt fun ⟨a, w, u, v, d⟩ => ⟨fun e => let ⟨g, x, y⟩ := d e; ⟨a, w, g, u, x, y⟩, a, w, u, v⟩)

/-- **Several safeguards on one commitment to weights.** -/
theorem soundForSafeguards (l) : RarelyFooledRepeatedly (fun (x : Commitment × (Fin l → Commitment)) (m : Sent c) => m.accepted x.1)
    (fun x Q m y => y = true ∧ ¬ m.Holds x.1 (.range x.2) Q) (errorForManyCommitments l) :=
  fooled Prod.fst id (fun h x m => by simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, id]) (fun _ _ _ _ => .imp_right (mt And.left)) (soundBesideBitsCheck kin l)

theorem scoresAreSoundAlone : RarelyFooledRepeatedly (fun C (m : Sent c) => m.accepted C) (fun C Q m y => y = true ∧ ¬ m.MeetsScore C Q) errorForAnyProtocol := by
  have e : errorForManyCommitments 0 = errorForAnyProtocol := by funext n k; simp [errorForManyCommitments]
  exact fooled Prod.fst (fun C => (C, finZeroElim)) (fun h x m => by simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]) (fun _ _ _ _ => .imp_right (mt And.right))
    (e ▸ soundBesideBitsCheck kin 0)

open KL in
/-- With one extractor for the weights, at any protocol of the model class that the committer names. -/
theorem acceptedOutputIsOneOfFew {E} (one : ∀ i, (c i).tensors false = E) (Λ : Set Eval.Run) (L s n n' k : ℕ)
    (committer : Bounded n (Commitment × Statements.Spec × List ℕ × ((seed : ℕ) → {a : AdaptiveAdversary (Sent c) Bool // a.Bound n' k}))) :
    Prob (do
        let ((C, spec, prompt, adversary), Q) ← committer.val.withTrace
        let seed ← RandomizedAlgorithm.sample (2 ^ 256 - 1) fun draw => .done draw.val
        let run ← (adversary seed).val.run (·.accepted C)
        let S := spec.onTensors tensorReaders
        pure (∃ π, (π, true) ∈ run ∧ ((c π.1).spec = spec ∧ ∀ w, let W := (c π.1).separated.weights w; W ∈ E C Q → S.run W ∈ Λ) ∧
          ∃ r, π.2.1.Carries r ∧ (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧ r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧ ¬ ∃ W ∈ E C Q, S.IsModel W ∧ let m := r.reply.length
            let close := closeReplies (S.run W) (Eval.noiseNumber seed) prompt m a
            r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      {won | won} ≤ errorForAnyProtocol (n + n') k + permissiveShare Λ L s Eval.noiseNumber := by
  have d := Proofs.Extra.FewReplies.drawn
  generalize 2 ^ 256 - 1 = top at d ⊢
  refine le_trans ?_ (add_le_add (scoresAreSoundAlone kin n n' k ⟨committer.1 >>= fun x => pure (x.1, ⟨.sample top fun y => (x.2.2.2 y).1, fun y => (x.2.2.2 y).2⟩),
    bound_map _ committer.2⟩) le_rfl)
  generalize hδ : permissiveShare .. = δ
  have u : δ = ∫⁻ _, δ ∂Measure.infinitePi fun _ : BitString => (PMF.uniformOfFintype Digest).toMeasure := by simp
  rw [Prob, Prob, u, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun h => ?_
  simp only [Proofs.Extra.FewReplies.log_map, bind_assoc, pure_bind, RandomizedAlgorithm.run_bind]
  refine (KL.Ends.bind_le (δ := fun _ => δ) ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; rfl)
  rintro ⟨⟨C, spec, text, adversary⟩, Q⟩
  let S := spec.onTensors tensorReaders
  let Poor (seed : ℕ) := ∃ R ∈ (E C Q).map S.run, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab) ∧ ∃ a ∈ [4, 8, 16, 32, 64], ∃ m,
    text.length + m ≤ L ∧ 2 ^ s * replyBound m a ≤ (closeReplies R (Eval.noiseNumber seed) text m a).ncard
  have split : (AdaptiveAdversary.sample top fun y => (adversary y).1).run (fun π : Sent c => π.accepted C) =
      (RandomizedAlgorithm.sample top fun d => .done d.val) >>= fun seed => (adversary seed).1.run (fun π => π.accepted C) := rfl
  dsimp only
  rw [split, RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine (Proofs.Extra.FewReplies.bind_le {seed | Poor seed} fun seed good => outer_bind_le _ fun run => ?_).trans (add_le_add le_rfl ?_)
  · simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split; swap; · exact bot_le
    rename_i k
    obtain ⟨π, m, ⟨rfl, among⟩, r, carries, ⟨rfl, rfl, warm, short⟩, a, level, listed, wrong⟩ := k
    refine le_of_eq (if_pos ⟨_, m, rfl, ?_⟩).symm
    rintro ⟨-, w, e, -, x, y, well, met, none⟩
    obtain rfl := Further.Few.carried_eq y carries
    obtain ⟨-, -, member, standard⟩ := tells (c π.1)
    obtain ⟨D, rule⟩ : ∃ D, (c π.1).onTensors.IsRule D := by_contra fun no => by rw [none no] at level; cases level
    rw [one] at e
    exact wrong ⟨_, e, member w, close_of_meets (standard D rule) ⟨well.1, well.2.1, well.2.2.1, nofun, well.2.2.2.2⟩ (met D rule) warm level, not_le.1 fun many =>
      good ⟨_, Option.mem_map_of_mem _ e, among w e, ⟨well.1, fun u m => well.2.2.1 u (List.mem_append_left _ m)⟩, a, listed, _, List.length_append ▸ short, many⟩⟩
  rw [d, ← hδ]
  by_cases some : ∃ R ∈ (E C Q).map S.run, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab)
  · obtain ⟨R, a, mem, ok⟩ := some
    refine le_iSup₂_of_le R mem (le_iSup₂_of_le text ok (ENNReal.div_le_div_right (Nat.cast_le.2 (Set.ncard_le_ncard (fun seed p => ?_) (Set.toFinite _))) _))
    obtain ⟨R', a', -, -, k⟩ := p
    rw [Option.mem_unique a' a] at k; exact k
  · rw [show {seed : Fin (2 ^ 256) | Poor seed} = ∅ from Set.eq_empty_of_forall_notMem fun seed ⟨R, a, b, c, _⟩ => some ⟨R, a, b, c⟩]
    simp

end Proofs.Closed
