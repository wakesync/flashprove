-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.SharpFixed
import Proofs.Goals.ExtraNames
import Proofs.Names.Files

/-! Two checks that share a name, at fixed parameters. -/

noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Extra.Names
open Statements Proofs.Games Proofs.Core Proofs.Front Proofs.Extra.Sharp

def asked {A : Type} (m : A × Bytes × (ProofRequest ⊕ SlotRequest)) : A × Bytes × (Submission ⊕ SlotRequest) :=
  (m.1, m.2.1, m.2.2.map (fun r => ⟨[r.score :: r.prompt], by simp, r.output⟩) id)
def heard (r : List (List Token) ⊕ Bool) : Bool := r.elim (!·.isEmpty) id

theorem one {P : HolographicProtocol} (h C x few y π) : (P.acceptedPrompts C ⟨[x], few, y⟩ π).evaluate h = if (P.verify C x y π).evaluate h then [x] else [] := by
  simp only [HolographicProtocol.acceptedPrompts, List.filterM, List.filterAuxM, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  cases (P.verify C x y π).evaluate h <;> rfl

attribute [local irreducible] HolographicProtocol.batchDigest HolographicProtocol.verify HolographicProtocol.acceptedPrompts decides in
theorem _root_.Proved.checksJoinedByBatchDigest [KL.Final.Intake] : delta% Statements.Goal.checksJoinedByBatchDigest := by
  intro pp
  obtain ⟨V, -, fits, a, b, c, d, e⟩ := stored_own pp
  dsimp only
  generalize pp.published.translated = J at e ⊢
  subst e
  obtain ⟨E, E', hard, -, opens, -, opens'⟩ := Proved.soundByName V
  refine ⟨E, E', opens, opens', fun n n' k A => le_trans (MeasureTheory.lintegral_mono fun h => ?_)
    (hard n n' k _ A.1 (fun x => translate asked (fun _ => heard) x.1) A.2 fun x => bound_translate _ _ x.2)⟩
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, PMF.bind_map]
  refine outer_bind_le _ fun ⟨⟨⟨C, C'⟩, x⟩, Q⟩ => ?_
  dsimp only
  let reply (m) := ((V.gameByName E E').replyTo (C, C') m).evaluate h
  have left π name r : reply (asked (π, name, .inl r)) = .inl (if (V.iop.batchDigest (C, π.2.2.safeguardCommitment) π).evaluate h = some name ∧
      (V.iop.verify C (r.score :: r.prompt) r.output π).evaluate h then [r.score :: r.prompt] else []) := by
    simp only [reply, asked, ParsedVerifierDescription.gameByName, Sum.map_inl, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, one, ite_and]
  have right π name y : reply (asked (π, name, .inr y)) = .inr (decide ((V.iop.batchDigest (C, C') π).evaluate h = some name) && (decides (V.iop.checkWithoutMessages C C' y π)).evaluate h) := by
    simp only [reply, asked, ParsedVerifierDescription.gameByName, Sum.map_inr, id, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  erw [play_translate h (f := asked) (g := fun _ => heard) (reply' := reply) ?same, PMF.bind_map]
  refine outer_bind_le _ fun l => ?_
  case same =>
    rintro ⟨π, name, r | y⟩
    · rw [left]; simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, heard, Sum.elim_inl]; split <;> simp_all
    · rw [right]; simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, heard, Sum.elim_inr, id]
  simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  obtain ⟨name, π, r, π', y, listed, m, m', slot, no⟩ := won
  obtain ⟨_, m, e⟩ := List.mem_map.1 m
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  obtain ⟨_, m', e'⟩ := List.mem_map.1 m'
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e'
  simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at e e'
  rw [if_pos]
  refine ⟨name, π, ⟨[r.score :: r.prompt], by simp, r.output⟩, [r.score :: r.prompt], π', y,
    List.mem_map.2 ⟨_, List.mem_map_of_mem m, Prod.ext rfl ((left ..).trans (by rw [if_pos (by simpa using e)]))⟩,
    List.mem_map.2 ⟨_, List.mem_map_of_mem m', Prod.ext rfl ((right ..).trans (congrArg _ e'))⟩, slot, _, List.mem_singleton_self _, fun ⟨f, w, u, g, v, k⟩ => no ?_⟩
  exact ⟨(fits.takes π'.1.1 r).2 ⟨Nat.succ_pos _, f.2⟩, w, u, g, v, (holds_spec fits π'.1 w g { r with bits := y.bits } ⟨(fits.lists _ r).2 listed, k⟩).1⟩

end Proofs.Extra.Names
