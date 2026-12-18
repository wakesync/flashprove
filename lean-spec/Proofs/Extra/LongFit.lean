-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalPaired
import KL.FinalSpecRows
import KL.SaysEveryFull
import Proofs.Core.Spec
import Proofs.Extra.LabelChecks
import Proofs.Extra.LongFiles
import Proofs.Goals.ExtraLong

/-! What the wider check ensures, and the two bf16 transformers on one commitment. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Long
open Statements Proofs.Front Proofs.Core

open KL.Final KL.Bridge KL.Ends Proofs.Formats Proofs.Outputs in
theorem far_of {V : ParsedVerifierDescription} {first x i} (quiet : Existence.Quiet V first x i) (is : first i) (j) : (V.contents j).layout.lineup matches .far .. := by
  have q := quiet is
  have core := (KL.Ends.Lineup.bytes_inj (V.alike i).function.1).trans (KL.Ends.Lineup.bytes_inj (V.alike j).function.1).symm
  unfold KL.Ends.Lineup.hushed at q
  rw [show (V.contents i).layout.lineup.core = (V.contents j).layout.lineup.core from core] at q
  revert q; cases (V.contents j).layout.lineup <;> first | exact fun _ => rfl | exact False.elim

theorem longest_same {V : ParsedVerifierDescription} (far : ∀ j, (V.contents j).layout.lineup matches .far ..) {i j} (e : (V.contents j).schedules.terms = (V.contents i).schedules.terms) :
    (parOf V).longest j = (parOf V).longest i := by
  have one j : (batchShapeOf (V.contents j).schedules (V.sharedSlots j)).track = 1 := by
    by_contra n
    refine ((Proved.fullBatchesAdmitted V j).2.2.2.1 n).1 ?_
    have := far j; revert this; cases (V.contents j).layout.lineup <;> first | exact fun _ => rfl | nofun
  simp only [BatchShapes.longest, shape_eq, BatchShape.reach, one, if_true]
  simp only [BatchShape.longestIn, batchShapeOf, e]

theorem _root_.Proved.extendedProversExist [KL.Final.Intake] : delta% Statements.Goal.extendedProversExist := by
  intro pp
  obtain ⟨V, h, k⟩ := reads pp.toSeparatedParameters
  obtain ⟨planned, ⟨n, usable, links⟩, laid, totals⟩ := gives h.is pp.proverPasses
  have := Formats.faithful_of_planned (.inr planned)
  have weights := k.committable
  obtain ⟨⟨x, quiet⟩, T, witnesses⟩ := Existence.partial_exist V.full_outputsAgree V.full_verdictsAgree weights planned
  have e : pp.toSeparatedParameters.translated = _ := h.interpret pp.separators
  have score : pp.onTensors.scores ≠ [] := by
    obtain ⟨_, _, _, _, -, -, tie⟩ := Tie.tie_at pp.passes h.is 0
    obtain ⟨c, bit⟩ : ∃ c, (V.contents 0).schedules.scores.testBit c := ⟨_, KL.Final.Proof.listed' tie⟩
    obtain ⟨p, -⟩ := served V 0
    exact List.ne_nil_of_mem (k.listed _ ((k.lists ⟨_, p⟩ ⟨[], [], c, 0⟩).1 ⟨nofun, bit, Nat.zero_le _⟩))
  have both : ∀ i < pp.shapes.variants, ∀ w g, ∀ c ∈ pp.onTensors.scores, let W := pp.translated.weights w; let G := pp.translated.safeguard g
      let Fits r := r.score = c ∧ pp.onTensors.Permits r ∧ pp.onTensors.WellFormed r (pp.shapes.longest i) ∧ r.bits = pp.onTensors.bits W G r
      (∃ r, Fits r ∧ pp.onTensors.IsValid W G r) ∧ (7 ∣ c → ∃ r, Fits r ∧ ¬ pp.onTensors.IsValid W G r) := by
    rw [e, k.variants]
    intro i lt w g c listed
    lift i to Fin (V.last + 1) using lt
    obtain ⟨⟨_, _, a⟩, -⟩ := usable.2.2.2 i w V.gives
    obtain ⟨x, y, y', cold, well, valid, wrong⟩ := cold_requests V i w (le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt a.1.2.2.2.1 a.1.2.2.2.2.1)) a.1.2.2.2.2.2.1)
    obtain ⟨p, -⟩ := served V i
    let r (y) : ProofRequest := ⟨x, y, c, V.iop.bits ⟨i, p⟩ w g (c :: x) y⟩
    have lists y : pp.onTensors.Permits (r y) := k.cold _ listed cold
    have bits y (m : y ∈ [y, y]) (u : (V.parameters i).WellFormed (0 :: x) y) : (r y).bits = pp.onTensors.bits (weightsOf V w) (safeguardOf V g) (r y) := k.bits _ w g (r y) (k.small c listed) ((V.wellFormed_iff_some ..).2 ⟨i, u⟩)
    have formed := (V.wellFormed_iff_some ..).2 ⟨i, well y' (by simp)⟩
    refine ⟨⟨r y, ⟨rfl, lists y, (k.takes i _).2 (well y (by simp)), bits y (.head _) (well y (by simp))⟩, ((k.valid ⟨i, p⟩ w g _).2 ⟨(k.lists ..).2 (lists y), valid c (k.small c listed), rfl⟩).1⟩,
      fun exact => ⟨r y', ⟨rfl, lists y', (k.takes i _).2 (well y' (by simp)), bits y' (.head _) (well y' (by simp))⟩, fun u => wrong ?_⟩⟩
    exact (V.validOutput_iff_drawn w (dvd_zero 7) ..).2 ⟨formed, ((V.validOutput_iff_drawn w exact ..).1 ((k.valid ⟨i, p⟩ w g _).1 ⟨u, formed⟩).2.1).2⟩
  refine ⟨⟨usable.1 ▸ (Proved.longBf16WitnessesExist V _ _ planned weights.symm).1.2.2, links ▸ le_min usable.2.1 (by norm_num)⟩, fun i lt is => ?_, ⟨?_, ?_⟩, ?_, score, both⟩
  · rw [k.variants] at lt ⊢
    lift i to Fin (V.last + 1) using lt
    have far := far_of (quiet i) is
    obtain ⟨j, same, total⟩ := totals i
    exact ⟨j, j.2, Bool.eq_false_iff.1 total, k.parameters ▸ longest_same far same⟩
  · unfold SeparatedParameters.iop; rw [e]; exact ⟨x.2⟩
  · obtain ⟨p, -⟩ := served V 0
    exact at_chosen h pp.proverDescription pp.isRestricted (φ := fun I X => ∃ Fits : I.iop.Provability, ((·.under pp.separators) '' X .univ Fits).Nonempty ∧ ∃ w, ∀ g p l, Fits (w, g) p l)
      ⟨fun y p _ => Existence.Quiet V (fun i => pp.isRestricted i) y p.1, ⟨_, _, ⟨T, fun _ => ⟨0, p⟩, fun _ => [], rfl, fun y _ s =>
        ⟨(witnesses y s).1, fun p l a => (witnesses y s).2 p l ⟨a.1, fun is => (a.2 is).choose_spec.1 is⟩⟩⟩, rfl⟩, x.1, fun g p _ => Long.quiet_any (quiet p.1) g⟩
  · unfold SeparatedParameters.iop; rw [e]; exact ⟨x⟩

end Proofs.Extra.Long
