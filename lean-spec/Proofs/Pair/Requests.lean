-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalSpecRows
import Proofs.Core.Spec
import Proofs.Goals.CoreRequests

open scoped Proofs.Conditions

/-! Requests at each length and score, and the one decoding rule. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Front

open KL.Eval KL.Dsl in
theorem one_rule [KL.Final.Intake] {s par files} (passes : checkVerifierDescription s par files) : ∃! D, Proofs.Tie.IsRule s.resolvedText D := by
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := Proofs.Tie.seat passes
  have some' : s.resolvedText.decoding.score.isSome := by
    obtain ⟨x, _, _, _, tie, -, e⟩ := Proofs.Tie.tie_of passes
    rw [← e, tie.seated.1.1]; exact tie.scores.1.1.2
  obtain ⟨_, m⟩ := Option.isSome_iff_exists.1 some'
  obtain ⟨y, m, -⟩ := Option.map_eq_some_iff.1 m
  obtain ⟨D, rule, -⟩ := Proofs.Tie.some_rule h (List.mem_of_mem_head? m)
  obtain ⟨-, ⟨-, -, -, one⟩, -⟩ := of_decide_eq_true h
  have at' {D} (k : Proofs.Tie.IsRule s.resolvedText D) : s.resolvedText.decoding.score = some D.written :=
    let ⟨t, u, n, k⟩ := k; one (n, D.written) (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, u, k⟩, rfl⟩)
  refine ⟨D, rule, fun D' rule' => ?_⟩
  have e := congrArg (s.resolvedText.shelf.item ⟨0, 0⟩ 0) (Option.some.inj ((at' rule').symm.trans (at' rule)))
  rw [Proofs.Tie.item_written, Proofs.Tie.item_written] at e
  exact Constraint.scored.inj e

theorem _root_.Proved.requestsExistAtEachLength [KL.Final.Intake] : delta% Statements.Goal.requestsExistAtEachLength := by
  intro pp
  refine ⟨?_, one_rule pp.passes⟩
  obtain ⟨V, h, k⟩ := reads pp.toSeparatedParameters
  obtain ⟨passes, unfixed, ⟨n, usable, -⟩, -⟩ := plans_give h.is pp.proverPasses
  have e : pp.toSeparatedParameters.translated = _ := h.interpret pp.separators
  have score : pp.onTensors.scores ≠ [] := by
    obtain ⟨_, _, _, _, -, -, tie⟩ := Tie.tie_at pp.passes h.is 0
    obtain ⟨c, bit⟩ : ∃ c, (V.contents 0).schedules.scores.testBit c := ⟨_, KL.Final.Proof.listed' tie⟩
    obtain ⟨p, -⟩ := Front.served V 0
    exact List.ne_nil_of_mem (k.listed _ ((k.lists ⟨_, p⟩ ⟨[], [], c, 0⟩).1 ⟨nofun, bit, Nat.zero_le _⟩))
  have both : ∀ i < pp.shapes.variants, ∀ w g, ∀ c ∈ pp.onTensors.scores, let W := pp.translated.weights w; let G := pp.translated.safeguard g
      let Fits r := r.score = c ∧ pp.onTensors.Permits r ∧ pp.onTensors.WellFormed r (pp.shapes.longest i) ∧ r.bits = pp.onTensors.bits W G r
      (∃ r, Fits r ∧ pp.onTensors.IsValid W G r) ∧ (7 ∣ c → ∃ r, Fits r ∧ ¬ pp.onTensors.IsValid W G r) := by
    rw [e, k.variants]
    intro i lt w g c listed
    lift i to Fin (V.last + 1) using lt
    obtain ⟨⟨_, _, a⟩, -⟩ := usable.2.2.2 i w V.gives
    obtain ⟨x, y, y', cold, well, valid, wrong⟩ := cold_requests V i w (le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt a.1.2.2.2.1 a.1.2.2.2.2.1)) a.1.2.2.2.2.2.1)
    obtain ⟨p, -⟩ := Front.served V i
    let r (y) : ProofRequest := ⟨x, y, c, V.iop.bits ⟨i, p⟩ w g (c :: x) y⟩
    have lists y : pp.onTensors.Permits (r y) := k.cold _ listed cold
    have bits y (m : y ∈ [y, y]) (u : (V.parameters i).WellFormed (0 :: x) y) : (r y).bits = pp.onTensors.bits (weightsOf V w) (safeguardOf V g) (r y) := k.bits _ w g (r y) (k.small c listed) ((V.wellFormed_iff_some ..).2 ⟨i, u⟩)
    have formed := (V.wellFormed_iff_some ..).2 ⟨i, well y' (by simp)⟩
    refine ⟨⟨r y, ⟨rfl, lists y, (k.takes i _).2 (well y (by simp)), bits y (.head _) (well y (by simp))⟩, ((k.valid ⟨i, p⟩ w g _).2 ⟨(k.lists ..).2 (lists y), valid c (k.small c listed), rfl⟩).1⟩,
      fun exact => ⟨r y', ⟨rfl, lists y', (k.takes i _).2 (well y' (by simp)), bits y' (.head _) (well y' (by simp))⟩, fun u => wrong ?_⟩⟩
    exact (V.validOutput_iff_drawn w (dvd_zero 7) ..).2 ⟨formed, ((V.validOutput_iff_drawn w exact ..).1 ((k.valid ⟨i, p⟩ w g _).1 ⟨u, formed⟩).2.1).2⟩
  refine ⟨?_, score, both⟩
  unfold SeparatedParameters.iop; rw [e]; exact hasSecrets _ _ passes unfixed

end Proofs.Pair
