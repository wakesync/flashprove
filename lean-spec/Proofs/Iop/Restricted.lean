-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.ManyProofs
import Proofs.Iop.Accepted

/-! `files.iopFor sets` checks a proof of one of `sets` as `files.iop` does, and rejects any other. -/

noncomputable section
namespace Proofs.Iop
open Statements
variable (files : ParsedVerifierDescription) {sets : Finset (Fin (files.last + 1))} {p : files.iop.BatchLayout} (f : IndexKey × ProofStrings)

theorem checkBatch_inside (m : p.1 ∈ sets) (C) : (files.iopFor sets).checkBatch p f.1 C f.2 = files.iop.checkBatch p f.1 C f.2 := by
  have e : (files.iopFor sets).onlineBatch p = files.iop.onlineBatch p := if_pos m
  unfold HolographicProtocol.checkBatch HolographicProtocol.checkBatchString
  rw [e]; rfl

theorem verify_inside (m : p.1 ∈ sets) (C x y) : (files.iopFor sets).verify C x y (p, f) = files.iop.verify C x y (p, f) := by
  simp only [HolographicProtocol.verify, HolographicProtocol.check, HolographicProtocol.checkSlotString]
  rw [checkBatch_inside files f m]; rfl

theorem readEvidence_inside (m : p.1 ∈ sets) (C e) {all} : (files.iopFor sets).readOpenings C (p, f) e all = files.iop.readOpenings C (p, f) e all := by
  simp only [HolographicProtocol.readOpenings, HolographicProtocol.checkOpenings]
  rw [checkBatch_inside files f m]; rfl

theorem checkBatch_reject {P : HolographicProtocol} {p} (e : P.onlineBatch p = fun _ _ _ _ _ => .reject) (h C) :
    Check.at h (P.checkBatch p f.1 C f.2) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun r a => ?_
  obtain ⟨_, -, b⟩ := check_bind a
  obtain ⟨_, -, b⟩ := check_bind b
  obtain ⟨⟨_, _, _⟩, -, c⟩ := check_bind b
  obtain ⟨⟨_, _, _⟩, -, d⟩ := check_bind c
  obtain ⟨_, k⟩ := reading_whole d
  iterate 4 (replace k := reading_bind k; obtain ⟨_, -, k⟩ := k)
  obtain ⟨_, run, -⟩ := reading_bind k
  rw [e] at run
  cases run

theorem verify_outside (m : p.1 ∉ sets) (h C x y) : ((files.iopFor sets).verify C x y (p, f)).evaluate h = false :=
  Bool.eq_false_iff.2 fun yes => by
    obtain ⟨_, _, _, _, _, a, -⟩ := of_verify yes
    cases a.symm.trans (checkBatch_reject f (P := files.iopFor sets) (p := p) (if_neg m) _ _)

theorem readEvidence_reject {P : HolographicProtocol} {p} (e : P.onlineBatch p = fun _ _ _ _ _ => .reject) {all} (h C evidence slot) :
    (P.readOpenings C (p, f) evidence all).evaluate h slot = none := by
  simp only [HolographicProtocol.readOpenings, HolographicProtocol.checkOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  refine Option.bind_eq_none_iff.2 fun _ a => ?_
  obtain ⟨_, b, -⟩ := check_bind a
  cases b.symm.trans (checkBatch_reject f e _ _)

theorem readEvidence_outside (m : p.1 ∉ sets) {all} (h C e slot) : ((files.iopFor sets).readOpenings C (p, f) e all).evaluate h slot = none :=
  readEvidence_reject f (P := files.iopFor sets) (p := p) (if_neg m) h C e slot

end Proofs.Iop
