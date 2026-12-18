-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Catalog.Kits
import Proofs.Catalog.Members
import Proofs.Earlier.CatalogGames
import Proofs.Picked.Source

open scoped Proofs.Conditions

/-! The games for a whole catalog. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped ENNReal
namespace Proofs.Among
open Statements Proofs.Games Proofs.Picked Proofs.Formats
open KL.Final (Sets.extractor Sets.onceBitCheckOfKit Sets.ValidAs)
variable {K : Catalog}

theorem outputs_like (one : K.HasOneLabel) : Like (told (K.outputGame K.extractor)) ((Sets.onceBitCheckOfKit K.sets).answer anyPrompts)
    fun c log l => ∃ y ∈ l, KL.Visit.Readings (Sets.onceBitCheckOfKit K.sets) (Sets.extractor K.sets) (fun _ _ => some ()) (fun w _ x y kit => Sets.ValidAs K.sets kit w x y) c log y.1 y.2 := by
  have answer (h) (c : Commitment × Unit) (r : Submission) (π) : ((Sets.onceBitCheckOfKit K.sets).answer anyPrompts c (promptCode r, r.output, K.srcProof π, ())).evaluate h =
      (r.prompts.map fun x => (x, ((K.iop π.1).verify c.1 x r.output π.2).evaluate h), fun _ => some π.1) := by
    simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, anyPrompts_code, K.verify_eq]; rfl
  refine ⟨fun x => (promptCode x.1, x.1.output, K.srcProof x.2, ()), fun _ s => marked s.1, ?_, ?_⟩
  · rintro h c ⟨r, π⟩
    refine (evaluate_acceptedPrompts ..).trans ?_
    simp only [answer, marked_map, promptsAt]
  · rintro h c log l ⟨r, i, π, prompts, mem, x, j, no⟩
    obtain ⟨_, sent, ⟨⟩⟩ := List.mem_map.1 mem
    obtain ⟨j, yes⟩ := List.mem_filter.1 (show x ∈ promptsAt (K.iop i) h c.1 r π from evaluate_acceptedPrompts (K.iop i) h c.1 r π ▸ j)
    refine ⟨_, List.mem_map_of_mem sent, ?_⟩
    simp only [answer]
    exact ⟨x, List.mem_map.2 ⟨x, j, congrArg _ yes⟩, i, rfl, mt (K.lifts.of fun _ ⟨_, _, valid⟩ => one.validAs valid) no⟩

theorem read_sound (one : K.HasOneLabel) (read : K.IsRead) : (K.outputGame K.extractor).Hard soundnessErrorForMany :=
  Games.soundnessErrorForMany_eq ▸ told_hard ((outputs_like one).hard (rare_readings
    (KL.Final.Sets.Once.soundnessByKit read.toSource read.formed one.toSource anyPrompts anyPrompts_length).1))

theorem valid_among (one : K.HasOneLabel) {i C Q w x y} (found : w ∈ (K.member i).extractor C Q) (valid : (K.iop i).ValidOutput w x y) :
    ∃ v ∈ K.extractor C Q, v.1 i = w ∧ K.ValidOutput v x y {j | K.ending j = K.ending i} := by
  obtain ⟨v, m, rfl⟩ := Option.map_eq_some_iff.1 ((one.extractor_eq i C Q).trans found)
  have takes : (K.iop i).WellFormed x y := valid.1
  exact ⟨v, m, rfl, ⟨i, rfl, takes⟩, fun j same formed => ((same_outputs (one.reading j i) (Proofs.Surface.nameEnding_iff.1 same) ((v.2 j).trans (v.2 i).symm)).2 x _ formed takes).2 valid⟩

abbrev requests (K : Catalog) := K.requestGame K.extractor fun i => (K.member i).safeguardExtractor

theorem wins_at (one : K.HasOneLabel) (c Q l) : (requests K).Wins c Q l → ∃ j, (requestsAt K j).Wins (fun i => (c.1, c.2 i)) Q l := by
  obtain ⟨C, C'⟩ := c
  rintro ⟨r, i, π, b, prompts, mem, slot, x, yes, no⟩
  refine ⟨i, r, π, b, prompts, mem, slot, x, yes, fun ⟨w, found, g, found', valid, bits⟩ => no ?_⟩
  obtain ⟨v, m, rfl, all⟩ := valid_among one found valid
  exact ⟨v, m, g, found', all, bits⟩

open Classical in
theorem read_requests (one : K.HasOneLabel) (read : K.IsRead) : (requests K).Hard (KL.Final.errorForKits K.last) := by
  let f := KL.Final.Sets.Keyed.Proof.each K.sets
  let B := (plainTold f fun (a : Fin (K.last + 1) → Commitment) j => a j.1).underRule FlashProve.Compiler.endRule
  have src := src_verdictsAdaptive_iff_rare.1 (toldBoth (fun (a : Fin (K.last + 1) → Commitment) j => a j.1) (KL.Final.Sets.Once.Proof.kin read.toSource read.formed) anyPrompts_length
    (further := K.last) List.ofFn (fun _ => List.length_ofFn.le) fun _ _ => List.mem_ofFn.2 ⟨_, rfl⟩)
  refine hard_of_rare (G := requests K) (bad := fun h c log x => ∃ j, (requestsAt K j).Wins (fun i => (c.1, c.2 i)) log [(x, ((requests K).replyTo c x).evaluate h)]) (Judges.reduce src ?_) fun h c log l won => ?_
  swap
  · obtain ⟨j, r, π, b, prompts, mem, rest⟩ := wins_at one _ _ _ won
    obtain ⟨x, sent, e⟩ := List.mem_map.1 mem
    exact ⟨x, sent, j, r, π, b, prompts, List.mem_singleton.2 e.symm, rest⟩
  rintro ⟨C, C'⟩ ⟨r, ⟨i, p, key, s⟩, b⟩
  let V := K.member i
  let s' : ProofStrings := { s with safeguardCommitment := C' i }
  let π : KL.Final.Keyed.Proof.Brought f := ⟨⟨i, p.1⟩, V.iop.outerProof (V.placeEquiv p.1 p.2) (p, key, s')⟩
  have check h x : (B.check (C, C') x r.output (.inl π)).evaluate h = (V.iop.verify C x r.output (p, key, s')).evaluate h := ((V.outers_room p).verify_eq h C x r.output key s').symm
  have seen h slot : (B.read (C, C') (B.shared (.inl π)) [b.opening]).evaluate h slot = some (⟨i, p.1⟩, some ((V.iop.readOpenings (C, C' i) (p, key, s) [b.opening] false).evaluate h slot)) := by
    rw [show V.iop.readOpenings (C, C' i) (p, key, s) [b.opening] false = V.iop.readOpenings (C, C' i) (p, key, s') [b.opening] false from rfl, (V.outers_room p).evidence_eq h _ key s' _ s'.slotString]
    exact (congrFun ((Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)) slot).trans (congrArg (fun x => some (_, x)) (if_pos rfl))
  have reply h : ((requests K).replyTo (C, C') (r, ⟨i, p, key, s⟩, b)).evaluate h = bothAt V.iop h (C, C' i) r (p, key, s) b := bothChecks_eq ..
  refine .inr ⟨(promptCode r, r.output, .inl π, [b.opening]), fun y => (if s.safeguardCommitment = C' i then marked y.1 else [], decide ((y.2 b.slot).map (·.2) = some (some (some b.bits)))), fun h => ⟨?_, fun log => ?_⟩⟩
  · refine (reply h).trans (Prod.ext ?_ (decide_eq_decide.2 ?_))
    · refine if_ctx_congr .rfl (fun e => ?_) fun _ => rfl
      erw [anyPrompts_code, marked_map]
      exact List.filter_congr fun x _ => .symm ((check h x).trans (by simp only [s', ← e]))
    · exact .symm ((iff_of_eq (congrArg (fun x : Option B.Reading => x.map (·.2) = _) (seen h b.slot))).trans (Option.some_inj.trans Option.some_inj))
  rintro ⟨j, _, _, _, prompts, mem, slot, x, yes, no⟩
  obtain ⟨⟨⟩, e⟩ := Prod.mk.inj (List.mem_singleton.1 mem)
  obtain ⟨rfl, passes⟩ := Prod.mk.inj (e.trans (reply h))
  obtain ⟨named, yes⟩ := List.mem_ite_nil_right.1 yes
  obtain ⟨among, yes⟩ := List.mem_filter.1 yes
  refine ⟨x, by rwa [anyPrompts_code], (check h x).trans (by simp only [s', ← show s.safeguardCommitment = C' i from named]; exact yes), _, seen h _, ?_⟩
  rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩
  have bits := of_decide_eq_true passes.symm
  rw [slot, slotNumber, number_eq_old] at bits
  obtain ⟨w, a, g, a', valid, right⟩ := k b.bits (congrArg some bits)
  obtain ⟨w, found, g, found', both⟩ := KL.Final.OnRequests.Proof.found V.rooms C (C' i) log (V.placementEquiv p) x r.output b.bits w a g a' valid right
  obtain ⟨g, rfl⟩ := V.safeguardEquiv.surjective g
  exact no ⟨_, V.lifts _ _ _ found, g, pull_eq_some.2 found', (V.valid_of V.full_outputsAgree w x _).2 both.1, (V.isReading_of_accepted V.full_verdictsAgree _ _ _ ⟨_, _, _, yes⟩ _ g _).1 both.2⟩

theorem together (one : K.HasOneLabel) : (K.outputGame K.extractor).Hard (fun n k => (K.last + 1) * errorAmidOthers n k) ∧
    (requests K).Hard fun n k => (K.last + 1) * errorAmidOthers n k := by
  refine ⟨hard_union (fun j => hard_comap (hard_amid K j).1 fun c _ => (c, c)) ?_, hard_union (G := requests K)
    (W := fun j c => (requestsAt K j).Wins fun i => (c.1, c.2 i)) (fun j => byKernel% (hard_comap (C := Commitment × (Fin (K.last + 1) → Commitment)) (hard_amid K j).2 fun c i => (c.1, c.2 i))) (wins_at one)⟩
  rintro C Q l ⟨r, i, π, prompts, mem, x, yes, no⟩
  exact ⟨i, r, π, prompts, mem, x, yes, fun ⟨w, found, valid⟩ => no ((valid_among one found valid).imp fun _ k => ⟨k.1, k.2.2⟩)⟩

end Proofs.Among
