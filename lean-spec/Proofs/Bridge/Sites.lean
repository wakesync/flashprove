-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.SiteSlots
import Proofs.Family.PublishedBatches

/-! Many proofs at one closed protocol, each under one of several commitments to weights. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Closed
open Statements MeasureTheory Proofs.Front Proofs.Core Proofs.Picked Proofs.Extra.Sharp Proofs.Steps Proofs.Extra.Transport Proofs.Extra.FewReplies
open KL.Final.Once.Proof (Kin)
variable {j : ℕ}

attribute [local irreducible] decides HolographicProtocol.verify HolographicProtocol.readOpenings in
theorem siteTurns {V : ParsedVerifierDescription} (kin : Kin (setups fun _ : Unit => V)) {s : SpecOnTensors} {par : BatchShapes} (fits : Says s par V) {I : KeyedIOP ProverDescription}
    (is : ∃ a b c d, I = ⟨V.iop, a, b, c, weightsOf V, safeguardOf V, d⟩) :
    RarelyFooledRepeatedly (fun (x : (Fin j → Commitment) × Commitment) (m : Fin j × ProofRequest × I.iop.Proof × Bytes) => decides (I.iop.checkAll (x.1 m.1) x.2 m.2.1 m.2.2.1 m.2.2.2))
      (fun x Q m y => y = true ∧ ¬ (m.2.2.1.strings.safeguardCommitment = x.2 ∧ TrueAt (tensorsUnder V false) (tensorsUnder V true) s I (par.longest (I.iop.indexOf m.2.2.1.layout)) (x.1 m.1)
        x.2 (fun _ : Fin 1 => x.2) Q m.2.1)) (errorForManyCommitments (1 + j)) := by
  obtain ⟨a, b, c, d, rfl⟩ := is
  intro n n' k committer
  let W (_ : Unit) := V
  let B := (siteCheck (setups W) j Commitment).underRule FlashProve.Compiler.endRule
  let M := Fin j × ProofRequest × V.iop.Proof × Bytes
  let enc (m : M) : Option (List Token × List Token × B.ClientFiles × B.Evidence) := let π := m.2.2.1
    some (m.2.1.score :: m.2.1.prompt, m.2.1.output, .inl (m.1, ⟨⟨(), π.1.1⟩, V.iop.outerProof (V.placeEquiv π.1.1 π.1.2) π⟩), [m.2.2.2])
  let dec (D : Commitment) (m : M) (seen : List (List Token × Bool) × (ℕ → Option B.Reading)) : Bool :=
    V.iop.Allows m.2.2.1.1 (m.2.1.score :: m.2.1.prompt) ∧ m.2.2.1.2.2.safeguardCommitment = D ∧ seen.1.all (·.2) ∧ ((seen.2 (slotNumber m.2.2.1.2.2.slotString)).bind fun u => u.2.2.2.map (·.2)) = some m.2.1.bits
  rw [show errorForManyCommitments (1 + j) = _ from errorWithSafeguards_eq _]
  refine le_trans (prob_le_src fun h => ?_) (siteSlots kin (m := j) (A := Commitment) ([·]) (l := 1) (fun _ => le_rfl) n n' k _
    ((fun x => ((default, x.1), x)) <$> committer.1).toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 ((Games.queryBound_map ..).2 committer.2))
    (fun a => party enc (dec a.1.2) false a.2.1) fun a => party_bound _ _ _ _ a.2.2 le_rfl)
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc, Steps.logged_map, PMF.bind_map]
  refine bind_le _ fun ⟨⟨⟨C, C'⟩, a⟩, Q⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, bind_pure_measure]
  refine (party_le enc (dec C') false h _ (B.answer ([·]) (default, C, C')) _
    (fun x => ¬ ∀ variant, (variant, true) ∈ x.2.1 → ∀ r ∈ x.2.2 (B.slot x.1.2.2.1), TrueIn (f := setups W) (A := Commitment) (fun i => (setups W i).extractor (C r.1) Q) ([C'], fun i c => (setups W i).safeguardExtractor c Q) variant x.1.2.1 r.2)
    nofun ?_ a.1).trans (measure_mono ?_)
  · rintro ⟨i, r, π, opening⟩ _ ⟨⟩
    let m := V.placeEquiv π.1.1 π.1.2; let D := π.2.2.safeguardCommitment
    have k := V.outers_room π.1
    have e : (B.answer ([·]) (default, C, C') (r.score :: r.prompt, r.output, .inl (i, ⟨⟨(), π.1.1⟩, V.iop.outerProof m π⟩), [opening])).evaluate h =
        ([(r.score :: r.prompt, (V.iop.verify (C i) (r.score :: r.prompt) r.output π).evaluate h)], fun slot => some (i, ⟨⟨(), π.1.1⟩, D, ((V.iop.readOpenings (C i, D) π [opening] false).evaluate h slot).map (m, ·)⟩)) := by
      simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, List.map_singleton]
      refine congrArg₂ Prod.mk (congrArg (fun u => [(_, u)]) (k.verify_eq h (C i) _ _ π.2.1 π.2.2).symm) (funext fun slot => ?_)
      rw [← congrFun (k.bitCheckSomeRead_eq h (C i, D) π.2.1 π.2.2 [opening] π.2.2.slotString) slot]
      exact (congrFun ((Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)) slot).trans
        (congrArg (fun u => some ((i, ⟨⟨(), π.1.1⟩, D, u⟩) : B.Reading)) (congrFun (Src.evaluate_endRuled ..) slot).symm)
    erw [e]
    refine ⟨Bool.eq_iff_iff.2 (checkAll_reads.trans ?_), fun ⟨yes, no⟩ right => no ?_⟩
    · simp only [dec, D, decide_eq_true_eq]
      refine and_congr_right' (and_congr_right fun z => ?_); subst z
      refine and_congr (by simp) (iff_of_eq (congrArg (· = _) ?_))
      show _ = Option.map (·.2) (Option.map (m, ·) _); rw [Option.map_map]; exact Option.map_id'.symm
    obtain ⟨allowed, same, took, seen⟩ := checkAll_reads.1 yes
    obtain rfl : D = C' := same
    obtain ⟨v, found, valid, rest⟩ := right _ (List.mem_singleton.2 (congrArg (_, ·) took.symm)) _ rfl
    rw [slotNumber, number_eq_old] at seen
    exact ⟨rfl, true_of fits π.1 allowed found valid fun _ => rest (m, r.bits) (Option.mem_map_of_mem _ seen) (.head _)⟩
  · rintro run ⟨⟨⟨prompt, output, files, evidence⟩, each, readings⟩, mem, bad⟩
    push Not at bad
    obtain ⟨variant, yes, r, read, bad⟩ := bad
    exact ⟨prompt, output, files, evidence, each, readings, variant, mem, yes, r, read, by rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; exact bad k⟩

/-- Many proofs under several commitments to weights. -/
def _root_.Proofs.Family.AtSites {claim} (P : ExplicitProtocol claim) (E : Commitment → Trace → Option KL.Eval.LanguageModel) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop := ∀ j,
  RarelyFooledRepeatedly (fun (x : (Fin j → Commitment) × Commitment) (m : Fin j × ProofRequest × P.iop.Proof × Bytes) => decides (P.iop.checkAll (x.1 m.1) x.2 m.2.1 m.2.2.1 m.2.2.2))
    (fun x Q m y => y = true ∧ ¬ ∃ M ∈ E (x.1 m.1) Q, ∃ B ∈ E' x.2 Q, ∃ z, encode claim.spec z = m.2.1 ∧ classRelation.Holds claim.spec M B z) (errorForManyCommitments (1 + j))
theorem atSites (c : Closed) (u w) : Family.AtSites (c.explicit (c.claim u) w) c.model c.constraints := fun _ =>
  repeatedly_of (siteTurns (Kindred.one c) (tells c).1 (tells c).2.1) fun _ _ _ _ => .imp_right (mt fun ⟨_, _, w, a, _, d⟩ =>
    let ⟨_, b, z⟩ := d ⟨0, rfl⟩; ⟨_, c.model_mem a, _, Option.mem_map_of_mem _ b, c.holds z⟩)

end Proofs.Closed
