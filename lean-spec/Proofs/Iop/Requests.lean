-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RequestCommitted
import Proofs.Goals.ManyProofs
import Proofs.Iop.Soundness
import Proofs.Keyed.Requests

/-! The checks of a request in parts, and at one slot. -/

attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer
noncomputable section
open Statements Proofs.Games

theorem Statements.ParsedVerifierDescription.checkAll_eq {scope} (V : ParsedVerifierDescription scope) (h C C' r) (π : V.iop.Proof) (opening) :
    (decides (V.iop.checkAll C C' r π opening)).evaluate h =
      (V.rooms.requestVerifier.verify (C, C') ⟨r.score :: r.prompt, r.output, r.bits⟩ (V.srcProof π, opening)).evaluate h :=
  (V.outers π.1).checkAll_eq h (V.allows_iff π.1) C C' r π.2.1 π.2.2 opening

theorem Proved.requestInTwoChecks : delta% Statements.Goal.requestInTwoChecks := fun P h C C' r p key strings opening other => checkAll_iff

theorem Proved.slotBinds : delta% Statements.Goal.slotBinds := by
  intro V n A few
  let src (r : ProofRequest) : KL.OnRequest.Request := ⟨r.score :: r.prompt, r.output, r.bits⟩
  let f (x : (Commitment × Commitment) × V.iop.Proof × (Bool → ProofRequest × Bytes × Bytes)) :=
    (x.1, (src (x.2.2 false).1, V.srcProof (x.2.1.1, x.2.1.2.1, { x.2.1.2.2 with slotString := (x.2.2 false).2.1 }), (x.2.2 false).2.2), src (x.2.2 true).1, (x.2.2 true).2)
  refine le_trans (prob_le_src fun h => ?_) (KL.Final.Rooms.OnRequests.slotBinds V.rooms V.roomsFormedOnce n (f <$> A).toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 ((queryBound_map ..).2 few)))
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_toSrc, RandomizedAlgorithm.run_map, PMF.bind_map]
  refine outer_bind_le _ fun ⟨⟨C, C'⟩, ⟨p, key, strings⟩, sent⟩ => ?_
  simp only [f, Function.comp, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, Src.run_bind, Src.run_step, Src.run_pure, V.checkAll_eq]
  classical
  simp only [PMF.toOuterMeasure_pure_apply]
  split
  · next won =>
    obtain ⟨a, b, s, d⟩ := won
    rw [slotNumber, slotNumber, number_eq_old] at s
    exact (if_pos ⟨⟨a, b, s⟩, fun ⟨u, v, w⟩ => d (by rw [ProofRequest.mk.injEq]; exact ⟨u, v, rfl, w⟩)⟩).ge
  · exact bot_le
