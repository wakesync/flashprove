-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Argument.System
import Proofs.Iop.Main

open scoped Proofs.Conditions Classical

/-! The first version's six theorems. -/

open Statements Proofs Proofs.Argument Proofs.Games Proofs.Prover Proofs.Keys

theorem Proved.soundAndBinding : delta% Statements.Goal.soundAndBinding := fun setup provider =>
  let files := setup.verifierDescription
  soundAndBinding_iff.2 ⟨files.extractor,
    (soundWith_iff_rare.1 (Iop.soundWith files files.outputsAgree)).mono (fun o => (setup.score :: o.1, o.2.1, o.2.2.1)) fun _ _ _ _ b =>
      ⟨(checkAll_iff.1 b.1).2.2.1, fun ⟨w, i, v⟩ => b.2 ⟨w, i, ((files.validOutput_iff_drawn w setup.exactMatch.2 ..).1 v).2⟩⟩,
    bindsWith_iff_rare.2 <| (bindsWith_iff_rare.1 (Iop.binds files).1).mono
      (fun o => (o.1, (provider.provers.modelCommitter o.1 o.2.1 none).randomness, o.2.2)) fun _ _ _ _ b => b⟩

theorem Proved.sound : delta% Statements.Goal.sound := fun setup provider => sound_of_soundAndBinding (Proved.soundAndBinding setup provider)

theorem Proofs.Argument.told_exact (setup : PublicSetup) (alone H w g x y) : toldBits alone (w, g) (setup.score :: x, y) =
    if setup.Serves alone x y ∧ (compile (oldFlashProve setup ⟨H, g⟩)).IsModelOutput w x y then some (setup.verifierDescription.iop.bits (alone (setup.score :: x, y)) w g (setup.score :: x) y) else none :=
  (told_eq ..).trans (if_congr ((and_congr_right' (setup.verifierDescription.validOutput_iff_drawn w setup.exactMatch.2 x y)).trans (and_left_comm.trans and_assoc.symm)) rfl rfl)

theorem Proved.complete : delta% Statements.Goal.complete := fun setup plans g w x y a b => by
  have := plans.faithful
  have t := (told_exact setup plans.alone plans.provers w g x y).trans (if_pos ⟨a, b⟩)
  have ok := (Option.ite_none_right_eq_some.1 t).1
  refine le_of_eq ((MeasureTheory.lintegral_congr fun h => (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun b m (no : b = false) => ?_)).trans MeasureTheory.lintegral_zero)
  simp only [RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨ρ, drawn, π, m, rfl⟩ := m
  replace drawn := run_drawn (H := plans.provers) h ▸ drawn
  replace m := run_prove (H := plans.provers) h (w, g) ρ (setup.score :: x, y) ▸ m
  erw [t] at m
  obtain ⟨_, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨o, u', rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  obtain ⟨e, yes⟩ := alone_passes (Serves.batchesPass setup.verifierDescription.outputsAgree setup.verifierDescription.verdictsAgree plans (w, g)) drawn (room plans ok) ok u'
  rw [← e, ← commit_eq] at yes
  exact absurd (yes.symm.trans no) nofun

theorem Proved.zeroKnowledge : delta% Statements.Goal.zeroKnowledge := fun setup contents alone => by
  obtain ⟨S, h⟩ := plans_hide (files := setup.verifierDescription) contents alone (setup.score :: ·)
  refine ⟨S, fun plans g a b => ?_⟩
  have z := h plans a b (·, g) setup.verifierDescription.iop.nextToken
  erw [funext₃ fun w x y => told_exact setup alone plans.provers w g x y] at z
  exact ZeroKnowledge.mono z (min_le_left ..) fun n k few => Steps.firstBound_le n (few.trans (min_le_right ..)) (by unfold most; split <;> norm_num)

theorem Proved.noProofIfMalformedOrWrong : delta% Statements.Goal.noProofIfMalformedOrWrong := fun setup => by
  refine ⟨fun plans g w ρ x h π no m => ?_, fun _ _ _ _ _ _ empty => Bool.eq_false_iff.2 fun yes =>
    Iop.setup_of_verify (checkAll_iff.1 yes).2.2.1 (congrArg (·.2.weights.commitString) empty.1)⟩
  replace m := run_prove (H := plans.provers) h (w, g) ρ (setup.score :: x.1, x.2) ▸ m
  erw [(told_exact setup plans.alone plans.provers w g x.1 x.2).trans (if_neg no), PMF.pure_map] at m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact ⟨rfl, rfl⟩

attribute [local irreducible] drawSalts withWorkFallback in
theorem Proofs.Argument.within {input : Compilable} {links} (c : Cheap input.provers links) : WithinQueryBound (compile input) (2 ^ 56) := by
  refine ⟨0, 2 ^ 50, 2 ^ 50 + (3 * 2 ^ 52 + 3 * (2 ^ 53 + 2)), by omega, ?_, fun w ⟨ρ, salts⟩ => c.commit _ _, fun w ⟨ρ, salts⟩ x y => ?_⟩ <;>
    dsimp only [compile, HonestProvers.system, HonestProvers.proveAlone]
  · exact bound_after c.tape fun _ => bound_after (bound_salts _) fun _ => bound_pure _ _
  split
  · exact bound_before (bound_after (c.batchTape _) fun _ => bound_after (bound_salts _) fun _ =>
      bound_bind (c.release _ _ none _ _ nofun) fun _ => bound_bind c.indexer.bound fun _ => bound_before (c.batch _ _ _ _ _ _ _ _ _) fun _ => bound_pure _ _) fun _ => bound_pure _ _
  · exact bound_pure _ _

theorem Proved.repliesFit : delta% Statements.Goal.repliesFit := fun setup plans g =>
  ⟨le_finalReplyCount plans, within (input := oldFlashProve setup ⟨plans.provers, g⟩) (cheap_plans plans)⟩
