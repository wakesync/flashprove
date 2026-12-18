-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Extract
import Proofs.Core.Opened
import Proofs.Core.OwnSlots
import Proofs.Core.Slot
import Proofs.Extra.Transport

open scoped Proofs.Conditions

/-! Soundness for many proofs, from the implementation's game for any files. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Core
open Statements Proofs.Picked
open KL.Final.Once (tie)

abbrev Sent (l : ℕ) : Type := List Token × List Token × (ownBitCheck (Fin l → Commitment)).ClientFiles × (ownBitCheck (Fin l → Commitment)).Evidence
abbrev Seen (l : ℕ) : Type := List (List Token × Bool) × (ℕ → Option (ownBitCheck (Fin l → Commitment)).Reading)

variable {l : ℕ}

theorem answer_eq {files V} (c : Chosen files V) (y) (apart) (π : (V.iopWith y).Proof) (a b e h C C') :
    let x := c.picked y π.1.1; let m := placesIn x (V.placeEquiv π.1.1 π.1.2); let B : KL.Final.Once.Brings := ⟨x, c.formed y π.1.1 apart⟩
    ((ownBitCheck (Fin l → Commitment)).answer ([·]) (C, C') (a, b, .inl ⟨B, (V.iopWith y).outerProof m π⟩, e)).evaluate h =
      ([(a, (tie x).evaluate h && ((V.iopWith y).verify C a b π).evaluate h)], fun slot => some ⟨B, π.2.2.safeguardCommitment, some (if (tie x).evaluate h then
        (((V.iopWith y).readOpenings (C, π.2.2.safeguardCommitment) π e false).evaluate h slot).map (m, ·) else none)⟩) := by
  intro x m B
  have k := c.outers y π.1
  simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, List.map_singleton]
  refine congrArg₂ Prod.mk (congrArg (fun u => [(a, u)]) ?_) (funext fun slot => ?_)
  · refine Eq.trans ?_ (congrArg (_ && ·) (k.verify_eq h C a b π.2.1 π.2.2).symm)
    exact (Src.evaluate_bind ..).trans (Src.evaluate_bind ..)
  · refine Eq.trans ?_ (congrArg (fun u : Option (x.files.Places × ℕ) => (some ⟨B, π.2.2.safeguardCommitment, some (if (tie x).evaluate h then u else none)⟩ : Option (ownBitCheck (Fin l → Commitment)).Reading))
      (congrFun (k.bitCheckSomeRead_eq h (C, π.2.2.safeguardCommitment) π.2.1 π.2.2 e []) slot))
    refine (congrFun (Src.evaluate_bind h (tie x) _) slot).trans ?_
    exact congrFun (Src.evaluate_bind h (x.files.onceBitCheckSome.read (C, π.2.2.safeguardCommitment) (x.files.onceBitCheck.shared ((V.iopWith y).outerProof m π)) e) _) slot

/-- What an accepted request has, for one digest of a safeguard. -/
def TrueAt (E E' : TensorExtractor) (s : SpecOnTensors) (I : KeyedIOP ProverDescription) (n : ℕ) (C C' : Commitment) (named : Fin l → Commitment) (Q : Trace) (r : ProofRequest) : Prop :=
  s.WellFormed r n ∧ ∃ w, I.weights w ∈ E C Q ∧ s.MeetsScore (I.weights w) r ∧ (C' ∈ Set.range named → ∃ g, I.safeguard g ∈ E' C' Q ∧ SpecOnTensors.Holds s (I.weights w) (I.safeguard g) r)

def Encoded (s : SpecOnTensors) (par : BatchShapes) (test : ℕ → DeterministicAlgorithm Bool) (I : KeyedIOP ProverDescription) (r : ProofRequest) (π : I.iop.Proof) (opening : Bytes) (o : Option (Sent l)) (d : Seen l → Bool × Bool) : Prop := ∀ h C C',
  let reply := ((test (I.iop.indexOf π.1)).evaluate h && (decides (I.iop.checkAll C π.2.2.safeguardCommitment r π opening)).evaluate h,
    (test (I.iop.indexOf π.1)).evaluate h && (decides (I.iop.checkWithoutMessages C π.2.2.safeguardCommitment ⟨slotNumber π.2.2.slotString, r.bits, opening⟩ π)).evaluate h)
  (o = none → reply = (false, false)) ∧ ∀ z ∈ o, let seen := ((ownBitCheck (Fin l → Commitment)).answer ([·]) (C, C') z).evaluate h
    reply = d seen ∧ ∀ Q, reply.1 = true → (∀ variant, (variant, true) ∈ seen.1 → ∀ u ∈ seen.2 ((ownBitCheck (Fin l → Commitment)).slot z.2.2.1), TrueUnder (·.weights C Q) (.ofFn C', (·.safeguard · Q)) variant z.2.1 u) →
      TrueAt modelExtractor safeguardExtractor s I (par.longest (I.iop.indexOf π.1)) C π.2.2.safeguardCommitment C' Q r

attribute [local irreducible] checkSeparators decides tie VerifiableInference.BitCheck.answer HolographicProtocol.verify HolographicProtocol.readOpenings in
theorem encodedAt {files V s par} (c : Chosen files V) (fits : Says s par V) (y r) (π : (V.iopWith y).Proof) (opening) : ∃ z d, Encoded (l := l) s par (checkSeparators files y) (interp files V y) r π opening z d := by
  by_cases apart : (V.iopWith y).IndicesApart; swap
  · refine ⟨none, fun _ => (false, false), fun h C C' => ⟨fun _ => ?_, fun _ e => (Option.some_ne_none _ e.symm).elim⟩⟩
    have no {b} : ((checkSeparators files y π.1.1.1).evaluate h && b) = false := Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun yes => apart (c.passes (i := π.1.1) yes).1))
    exact Prod.ext no no
  let bits (seen : Seen l) := ((seen.2 (slotNumber π.2.2.slotString)).bind fun u => u.2.2.join.map (·.2)) = some r.bits
  refine ⟨some (r.score :: r.prompt, r.output, .inl ⟨⟨_, c.formed y π.1.1 apart⟩, (V.iopWith y).outerProof (placesIn _ (V.placeEquiv π.1.1 π.1.2)) π⟩, [opening]),
    fun seen => ((V.iopWith y).Allows π.1 (r.score :: r.prompt) ∧ seen.1.all (·.2) ∧ bits seen, bits seen), fun h C C' => ⟨fun e => (Option.some_ne_none _ e).elim, fun z e => ?_⟩⟩
  rw [← Option.some.inj e]
  rw [answer_eq c y apart π]
  have test : (checkSeparators files y π.1.1.1).evaluate h = (tie (c.picked y π.1.1)).evaluate h := by
    rw [← DeterministicAlgorithm.evaluate_toSrc, c.checkLabels_src, if_pos apart]
  change (((checkSeparators files y π.1.1.1).evaluate h && (decides ((V.iopWith y).checkAll C π.2.2.safeguardCommitment r π opening)).evaluate h,
      (checkSeparators files y π.1.1.1).evaluate h && (decides ((V.iopWith y).checkWithoutMessages C π.2.2.safeguardCommitment ⟨slotNumber π.2.2.slotString, r.bits, opening⟩ π)).evaluate h) = _) ∧
    ∀ Q, ((checkSeparators files y π.1.1.1).evaluate h && (decides ((V.iopWith y).checkAll C π.2.2.safeguardCommitment r π opening)).evaluate h) = true → _
  rw [test, Prod.mk.injEq, Bool.eq_iff_iff, Bool.and_eq_true, checkAll_reads, Statements.checkWithoutTexts_eq]
  refine ⟨?_, fun Q ⟨tied, allowed, _, yes, seen⟩ right => ?_⟩
  · cases (tie (c.picked y π.1.1)).evaluate h <;> simp [bits]
  have listed := (fits.lists π.1 r).1 allowed
  obtain ⟨v, found, valid, rest⟩ := right _ (by rw [tied, yes]; exact .head _) _ rfl
  obtain ⟨b, w, a, d⟩ := meets_of fits rfl found listed valid
  refine ⟨b, w, a, d, fun same => ?_⟩
  obtain ⟨t, found', rest⟩ := rest _ rfl (List.mem_ofFn.2 same)
  obtain ⟨W', a', k⟩ := holds_of fits rfl found found' listed valid (rest (placesIn _ (V.placeEquiv π.1.1 π.1.2), r.bits) (by
    rw [if_pos tied]
    rw [slotNumber, number_eq_old] at seen
    exact Option.mem_map_of_mem _ seen))
  rw [Option.mem_unique a' a] at k
  exact k

theorem encoded (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∀ r π opening, ∃ z d, Encoded (l := l) pp.onTensors pp.shapes (checkSeparators pp.description pp.separators) pp.translated r π opening z d := by
  obtain ⟨V, c, fits⟩ := reads pp
  rw [show pp.translated = _ from c.interpret _]
  exact encodedAt c fits _

abbrev Message : Type := Σ pp : SeparatedParameters flashProveChecker flashProveTranslator, ProofRequest × pp.iop.Proof × Bytes

def replyTo (C : Commitment) : Message → DeterministicAlgorithm (Bool × Bool) := fun ⟨pp, r, proof, opening⟩ => do
  let C' := proof.2.2.safeguardCommitment
  let labelled ← checkSeparators pp.description pp.separators (pp.iop.indexOf proof.1)
  pure (labelled && (← decides (pp.iop.checkAll C C' r proof opening)), labelled && (← decides (pp.iop.checkWithoutMessages C C' ⟨slotNumber proof.2.2.slotString, r.bits, opening⟩ proof)))

abbrev TrueOf (E E' : TensorExtractor) (m : Message) (C : Commitment) (named : Fin l → Commitment) (Q : Trace) : Prop :=
  TrueAt E E' m.1.onTensors m.1.translated (m.1.shapes.longest (m.1.iop.indexOf m.2.2.1.1)) C m.2.2.1.2.2.safeguardCommitment named Q m.2.1

omit l in
theorem soundWithReply : SoundWithReply flashProveTranslator modelExtractor safeguardExtractor errorWithSafeguards := by
  intro n n' k l committer
  choose encode decode good using encoded (l := l)
  let enc (m : Message) := encode m.1 m.2.1 m.2.2.1 m.2.2.2
  let dec (m : Message) := decode m.1 m.2.1 m.2.2.1 m.2.2.2
  rw [errorWithSafeguards_eq]
  refine le_trans (prob_le_src fun h => ?_) (ownSlots (A := Fin l → Commitment) .ofFn (fun _ => List.length_ofFn.le) ([·]) (fun _ => by simp) n n' k _ committer.1.toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 committer.2)
    (fun a => party enc dec (false, false) a.1) fun a => party_bound _ _ _ _ a.2 le_rfl)
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc]
  refine bind_le _ fun ⟨⟨⟨C, C'⟩, a⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, bind_pure_measure]
  refine le_trans (MeasureTheory.measure_mono (t := {run : List (Message × Bool × Bool) | ∃ x ∈ run, x.2.1 = true ∧ ¬ TrueOf modelExtractor safeguardExtractor x.1 C C' Q})
    fun run bad => by_contra fun no => bad fun pp r proof opening _ sent => not_not.1 fun b => no ⟨_, sent, rfl, b⟩) ?_
  refine (party_le enc dec (false, false) h (replyTo C) ((ownBitCheck (Fin l → Commitment)).answer ([·]) (C, C'))
    (fun x => x.2.1 = true ∧ ¬ TrueOf modelExtractor safeguardExtractor x.1 C C' Q)
    (fun x => ¬ ∀ variant, (variant, true) ∈ x.2.1 → ∀ r ∈ x.2.2 ((ownBitCheck (Fin l → Commitment)).slot x.1.2.2.1), TrueUnder (·.weights C Q) (.ofFn C', (·.safeguard · Q)) variant x.1.2.1 r)
    ?_ ?_ a.1).trans (MeasureTheory.measure_mono ?_)
  · rintro ⟨pp, r, π, opening⟩ e
    simp only [replyTo, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
    exact ⟨(good pp r π opening h C C').1 e, nofun⟩
  · rintro ⟨pp, r, π, opening⟩ s e
    simp only [replyTo, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
    have k := (good pp r π opening h C C').2 s e
    exact ⟨k.1, fun ⟨yes, no⟩ => mt (k.2 Q yes) no⟩
  · rintro run ⟨⟨⟨prompt, output, files, evidence⟩, each, readings⟩, mem, bad⟩
    push Not at bad
    obtain ⟨variant, yes, r, read, bad⟩ := bad
    exact ⟨prompt, output, files, evidence, each, readings, variant, mem, yes, r, read, by rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; exact bad k⟩

theorem inTurns : RarelyFooledRepeatedly (fun (C, (_ : Fin l → Commitment)) => replyTo C) (fun x Q m a => a.1 = true ∧ ¬ TrueOf modelExtractor safeguardExtractor m x.1 x.2 Q) (errorWithSafeguards l) := fun n n' k A => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (soundWithReply n n' k l A)
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  refine bind_le _ fun ⟨⟨⟨C, C'⟩, a⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, bind_pure_measure]
  exact MeasureTheory.measure_mono fun run ⟨⟨⟨pp, r, π, o⟩, a, b⟩, m, yes, no⟩ all => no (all pp r π o b (by cases yes; exact m))

theorem right_of {m : Message} {C} {named : Fin l → Commitment} {Q} (k : TrueOf modelExtractor safeguardExtractor m C named Q) :
    AnyProof.RequestHolds SpecOnTensors.Holds modelExtractor safeguardExtractor C (.range named) Q m :=
  let ⟨a, w, b, _, d⟩ := k; fun e => let ⟨g, u, v⟩ := d e; ⟨a, w, g, b, u, v⟩

theorem accepted_eq (h C) (m : Message) : (AnyProof.accepted C m).evaluate h = ((replyTo C m).evaluate h).1 := by
  simp only [AnyProof.accepted, replyTo, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]

omit l in
theorem soundForAnyProofs : SoundForAnyProofs flashProveTranslator SpecOnTensors.Holds modelExtractor safeguardExtractor errorForManyCommitments := fun l =>
  Proofs.Extra.Transport.fooled Prod.fst id (fun h x m => accepted_eq h x.1 m) (fun _ _ _ _ b => ⟨b.1, mt right_of b.2⟩) (inTurns (l := l))

end Proofs.Core
